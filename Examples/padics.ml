(* ========================================================================= *)
(* Construction of p-adic numbers.                                           *)
(* ========================================================================= *)

needs "Library/prime.ml";;              (* For the "index" function only *)
needs "Multivariate/metric.ml";;        (* For metric spaces             *)

(* ------------------------------------------------------------------------- *)
(* p-adic norm on the rationals (call it "qnorm" then extend it to "pnorm"). *)
(* ------------------------------------------------------------------------- *)

let [qnorm_def; QNORM_EQ_0; QNORM_ABS] =
  let qnorm_exists = Miz3_inline.prove
   (`?qnorm.
          (!p m n. prime p /\ ~(m = 0) /\ ~(n = 0)
                   ==> qnorm p (&m / &n) =
                       &p pow (index p n) / &p pow (index p m)) /\
          (!p x. qnorm p x = &0 <=> ~prime p \/ ~rational x \/ x = &0) /\
          (!p x. qnorm p (abs x) = qnorm p x)`,
    ("@binding:Examples/padics.ml:13:21:__miz3_local_697:0", {miz|?qnorm.
    (!p m n.
         prime p /\ ~(m = 0) /\ ~(n = 0)
         ==> qnorm p (real_div (real_of_num m) (real_of_num n)) =
             real_div (real_pow (real_of_num p) (index p n))
             (real_pow (real_of_num p) (index p m))) /\
    (!p x.
         (qnorm p x = (real_of_num 0)) =
         (~prime p \/ ~rational x \/ x = (real_of_num 0))) /\
    (!p x. qnorm p (real_abs x) = qnorm p x) [1]
proof
  !p.
      ?padic.
          !m n.
              padic (real_div (real_of_num m) (real_of_num n)) =
              (if ~prime p \/ m = 0 \/ n = 0
               then (real_of_num 0)
               else real_div (real_pow (real_of_num p) (index p n))
                    (real_pow (real_of_num p) (index p m))) [2]
  proof
    let p be num;
    !b1 a1 b2 a2.
    real_div (real_of_num a1) (real_of_num b1) =
    real_div (real_of_num a2) (real_of_num b2)
    ==> (if ~prime p \/ a1 = 0 \/ b1 = 0
     then (real_of_num 0)
     else real_div (real_pow (real_of_num p) (index p b1))
        (real_pow (real_of_num p) (index p a1))) =
    (if ~prime p \/ a2 = 0 \/ b2 = 0
     then (real_of_num 0)
     else real_div (real_pow (real_of_num p) (index p b2))
        (real_pow (real_of_num p) (index p a2))) [3]
    proof
      let b1 a1 b2 a2 be num;
      prime p
      ==> real_div (real_of_num a1) (real_of_num b1) =
          real_div (real_of_num a2) (real_of_num b2)
      ==> (if ~prime p \/ a1 = 0 \/ b1 = 0
           then (real_of_num 0)
           else real_div (real_pow (real_of_num p) (index p b1))
                (real_pow (real_of_num p) (index p a1))) =
          (if ~prime p \/ a2 = 0 \/ b2 = 0
           then (real_of_num 0)
           else real_div (real_pow (real_of_num p) (index p b2))
                (real_pow (real_of_num p) (index p a2))) [4]
      proof
        assume prime p [5];
        ~(b2 = 0)
        ==> ~(b1 = 0)
        ==> ~(a2 = 0)
        ==> ~(a1 = 0)
        ==> real_mul (real_of_num a1) (real_inv (real_of_num b1)) =
            real_mul (real_of_num a2) (real_inv (real_of_num b2))
        ==> (if a1 = 0 \/ b1 = 0
             then (real_of_num 0)
             else real_mul (real_pow (real_of_num p) (index p b1))
                  (real_inv (real_pow (real_of_num p) (index p a1)))) =
            (if a2 = 0 \/ b2 = 0
             then (real_of_num 0)
             else real_mul (real_pow (real_of_num p) (index p b2))
                  (real_inv (real_pow (real_of_num p) (index p a2)))) [6]
        proof
          assume ~(b2 = 0) [7];
          assume ~(b1 = 0) [8];
          assume ~(a2 = 0) [9];
          assume ~(a1 = 0) [10];
          ~(p = 0)
          ==> real_mul (real_of_num a1) (real_inv (real_of_num b1)) =
              real_mul (real_of_num a2) (real_inv (real_of_num b2))
          ==> (if a1 = 0 \/ b1 = 0
               then (real_of_num 0)
               else real_mul (real_pow (real_of_num p) (index p b1))
                    (real_inv (real_pow (real_of_num p) (index p a1)))) =
              (if a2 = 0 \/ b2 = 0
               then (real_of_num 0)
               else real_mul (real_pow (real_of_num p) (index p b2))
                    (real_inv (real_pow (real_of_num p) (index p a2)))) [11]
          proof
            assume ~(p = 0) [12];
            index p (a1 * b2) = index p (a2 * b1)
            ==> p EXP (index p b1 + index p a2) =
                p EXP (index p b2 + index p a1) [13]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [ONCE_REWRITE_RULE [ADD_SYM] INDEX_MUL]),5,10,9,8,7,12;
            a1 * b2 = a2 * b1
            ==> p EXP (index p b1 + index p a2) =
                p EXP (index p b2 + index p a1) [14]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (AP_TERM (parse_term "index p")))),5,10,9,8,7,12,13;
            a1 * b2 = a2 * b1
            ==> p EXP index p b1 * p EXP index p a2 =
                p EXP index p b2 * p EXP index p a1 [15]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM EXP_ADD]),5,10,9,8,7,12,14;
            real_mul (real_of_num a1) (real_of_num b2) =
            real_mul (real_of_num a2) (real_of_num b1)
            ==> real_mul (real_pow (real_of_num p) (index p b1))
                (real_pow (real_of_num p) (index p a2)) =
                real_mul (real_pow (real_of_num p) (index p b2))
                (real_pow (real_of_num p) (index p a1)) [16]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_MUL; REAL_OF_NUM_POW; REAL_OF_NUM_EQ]),5,10,9,8,7,12,15;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [REAL_POW_EQ_0;
  REAL_OF_NUM_EQ;
  REAL_FIELD
    (parse_term
       "~(y1 = &0) /\\ ~(y2 = &0)\n        ==> (x1 * inv y1 = x2 * inv y2 <=> x1 * y2 = x2 * y1)")]),5,10,9,8,7,12,16;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP PRIME_IMP_NZ))),5,10,9,8,7,11;
        real_mul (real_of_num a1) (real_inv (real_of_num b1)) =
        real_mul (real_of_num a2) (real_inv (real_of_num b2))
        ==> (if a1 = 0 \/ b1 = 0
             then (real_of_num 0)
             else real_mul (real_pow (real_of_num p) (index p b1))
                  (real_inv (real_pow (real_of_num p) (index p a1)))) =
            (if a2 = 0 \/ b2 = 0
             then (real_of_num 0)
             else real_mul (real_pow (real_of_num p) (index p b2))
                  (real_inv (real_pow (real_of_num p) (index p a2)))) [17] by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY
  (fun t ->
     thenl_ (ASM_CASES_TAC t)
       [then_ (ASM_REWRITE_TAC [])
          (ASM_METIS_TAC [REAL_INV_EQ_0; REAL_ENTIRE; REAL_OF_NUM_EQ]);
       ALL_TAC])
  [parse_term "a1 = 0";
  parse_term "a2 = 0";
  parse_term "b1 = 0";
  parse_term "b2 = 0"]),5,6;
      qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [real_div]),5,17;
      ~prime p
      ==> real_div (real_of_num a1) (real_of_num b1) =
          real_div (real_of_num a2) (real_of_num b2)
      ==> (if ~prime p \/ a1 = 0 \/ b1 = 0
           then (real_of_num 0)
           else real_div (real_pow (real_of_num p) (index p b1))
                (real_pow (real_of_num p) (index p a1))) =
          (if ~prime p \/ a2 = 0 \/ b2 = 0
           then (real_of_num 0)
           else real_div (real_pow (real_of_num p) (index p b2))
                (real_pow (real_of_num p) (index p a2))) [18]
      proof
        assume ~prime p [19];
      qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [real_div]),19;
    qed
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "prime p")),4,18;
    !p1 p2 p1' p2'.
    real_div (real_of_num p1) (real_of_num p2) =
    real_div (real_of_num p1') (real_of_num p2')
    ==> (if ~prime p \/ p1 = 0 \/ p2 = 0
     then (real_of_num 0)
     else real_div (real_pow (real_of_num p) (index p p2))
        (real_pow (real_of_num p) (index p p1))) =
    (if ~prime p \/ p1' = 0 \/ p2' = 0
     then (real_of_num 0)
     else real_div (real_pow (real_of_num p) (index p p2'))
        (real_pow (real_of_num p) (index p p1'))) [20] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "a1:num";
  parse_term "b1:num";
  parse_term "a2:num";
  parse_term "b2:num"]),3;
    !x y.
    (\z. real_div (real_of_num (FST z)) (real_of_num (SND z))) x =
    (\z. real_div (real_of_num (FST z)) (real_of_num (SND z))) y
    ==> (\z.
       if ~prime p \/ FST z = 0 \/ SND z = 0
       then (real_of_num 0)
       else real_div (real_pow (real_of_num p) (index p (SND z)))
            (real_pow (real_of_num p) (index p (FST z))))
    x =
    (\z.
       if ~prime p \/ FST z = 0 \/ SND z = 0
       then (real_of_num 0)
       else real_div (real_pow (real_of_num p) (index p (SND z)))
            (real_pow (real_of_num p) (index p (FST z))))
    y [21]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_PAIR_THM])),20;
    ?padic.
    (\z.
    if ~prime p \/ FST z = 0 \/ SND z = 0
     then (real_of_num 0)
     else real_div (real_pow (real_of_num p) (index p (SND z)))
        (real_pow (real_of_num p) (index p (FST z)))) =
    padic o (\z. real_div (real_of_num (FST z)) (real_of_num (SND z))) [22]
      by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC I [GSYM FUNCTION_FACTORS_LEFT]),21;
    ?padic.
    padic o (\z. real_div (real_of_num (FST z)) (real_of_num (SND z))) =
    (\z.
    if ~prime p \/ FST z = 0 \/ SND z = 0
     then (real_of_num 0)
     else real_div (real_pow (real_of_num p) (index p (SND z)))
        (real_pow (real_of_num p) (index p (FST z)))) [23]
      by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (ONCE_DEPTH_CONV SYM_CONV)),22;
    ?padic.
    (\z. padic (real_div (real_of_num (FST z)) (real_of_num (SND z)))) =
    (\z.
    if ~prime p \/ FST z = 0 \/ SND z = 0
     then (real_of_num 0)
     else real_div (real_pow (real_of_num p) (index p (SND z)))
        (real_pow (real_of_num p) (index p (FST z)))) [24]
      by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) BINDER_CONV LAND_CONV) [GSYM o_DEF]),23;
    ?padic.
    !z.
    padic (real_div (real_of_num (FST z)) (real_of_num (SND z))) =
    (if ~prime p \/ FST z = 0 \/ SND z = 0
     then (real_of_num 0)
     else real_div (real_pow (real_of_num p) (index p (SND z)))
        (real_pow (real_of_num p) (index p (FST z)))) [25]
      by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC BINDER_CONV [GSYM FUN_EQ_THM]),24;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_UNPAIR_THM]),25;
  ?padic.
      !p m n.
          padic p (real_div (real_of_num m) (real_of_num n)) =
          (if ~prime p \/ m = 0 \/ n = 0
           then (real_of_num 0)
           else real_div (real_pow (real_of_num p) (index p n))
                (real_pow (real_of_num p) (index p m))) [26]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM SKOLEM_THM]),2;
  !padic.
      (!p m n.
           padic p (real_div (real_of_num m) (real_of_num n)) =
           (if ~prime p \/ m = 0 \/ n = 0
            then (real_of_num 0)
            else real_div (real_pow (real_of_num p) (index p n))
                 (real_pow (real_of_num p) (index p m))))
      ==> (?qnorm.
               (!p m n.
                    prime p /\ ~(m = 0) /\ ~(n = 0)
                    ==> qnorm p
                        (real_div (real_of_num m) (real_of_num n)) =
                        real_div (real_pow (real_of_num p) (index p n))
                        (real_pow (real_of_num p) (index p m))) /\
               (!p x.
                    (qnorm p x = (real_of_num 0)) =
                    (~prime p \/ ~rational x \/ x = (real_of_num 0))) /\
               (!p x. qnorm p (real_abs x) = qnorm p x)) [27]
  proof
    let padic be num->real->real;
    assume !p m n.
               padic p (real_div (real_of_num m) (real_of_num n)) =
               (if ~prime p \/ m = 0 \/ n = 0
                then (real_of_num 0)
                else real_div (real_pow (real_of_num p) (index p n))
                     (real_pow (real_of_num p) (index p m))) [28];
    !n m p x.
    ~(n = 0) /\ real_abs x = real_div (real_of_num m) (real_of_num n)
    ==> ((if ~prime p \/ m = 0
     then (real_of_num 0)
     else real_div (real_pow (real_of_num p) (index p n))
         (real_pow (real_of_num p) (index p m))) =
    (real_of_num 0)) =
    (~prime p \/ x = (real_of_num 0)) [29]
    proof
      let n m p be num;
      let x be real;
      prime p
      ==> ~(n = 0) /\
          real_abs x = real_div (real_of_num m) (real_of_num n)
      ==> ((if ~prime p \/ m = 0
            then (real_of_num 0)
            else real_div (real_pow (real_of_num p) (index p n))
                 (real_pow (real_of_num p) (index p m))) =
           (real_of_num 0)) =
          (~prime p \/ x = (real_of_num 0)) [30]
      proof
        assume prime p [31];
        n = 0
        ==> ~(n = 0) /\
            real_abs x = real_div (real_of_num m) (real_of_num n)
        ==> ((if m = 0
              then (real_of_num 0)
              else real_div (real_pow (real_of_num p) (index p n))
                   (real_pow (real_of_num p) (index p m))) =
             (real_of_num 0)) =
            x =
            (real_of_num 0) [32]
        proof
          assume n = 0 [33];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),28,31,33;
        ~(n = 0)
        ==> ~(n = 0) /\
            real_abs x = real_div (real_of_num m) (real_of_num n)
        ==> ((if m = 0
              then (real_of_num 0)
              else real_div (real_pow (real_of_num p) (index p n))
                   (real_pow (real_of_num p) (index p m))) =
             (real_of_num 0)) =
            x =
            (real_of_num 0) [34]
        proof
          assume ~(n = 0) [35];
          m = 0
          ==> real_abs x = real_div (real_of_num m) (real_of_num n)
          ==> ((real_of_num 0) = (real_of_num 0)) = x = (real_of_num 0) [36]
          proof
            assume m = 0 [37];
            real_abs x = real_div (real_of_num m) (real_of_num n)
            ==> x = (real_of_num 0) [38]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [REAL_ABS_ZERO; real_div; REAL_MUL_LZERO; INDEX_EQ_0]),28,31,35,37;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [REAL_DIV_EQ_0; REAL_POW_EQ_0]),28,31,35,37,38;
          ~(m = 0)
          ==> real_abs x = real_div (real_of_num m) (real_of_num n)
          ==> (real_div (real_pow (real_of_num p) (index p n))
               (real_pow (real_of_num p) (index p m)) =
               (real_of_num 0)) =
              x =
              (real_of_num 0) [39]
          proof
            assume ~(m = 0) [40];
            ~(p = 0)
            ==> real_abs x =
                real_mul (real_of_num m) (real_inv (real_of_num n))
            ==> ((real_of_num p) = (real_of_num 0) /\
                 ~(p = 1 \/ ~num_divides p n) \/
                 (real_of_num p) = (real_of_num 0) /\
                 ~(p = 1 \/ ~num_divides p m)) =
                x =
                (real_of_num 0) [41]
            proof
              assume ~(p = 0) [42];
              ~(real_mul (real_of_num m) (real_inv (real_of_num n)) =
                (real_of_num 0)) [43]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [REAL_ENTIRE; REAL_INV_EQ_0; REAL_OF_NUM_EQ]),28,31,35,40,42;
              real_abs x =
              real_mul (real_of_num m) (real_inv (real_of_num n))
              ==> ~(x = (real_of_num 0)) [44]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "~(a = &0) ==> abs x = a ==> ~(x = &0)"))),28,31,35,40,42,43;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_OF_NUM_EQ]),28,31,35,40,42,44;
            real_abs x =
            real_mul (real_of_num m) (real_inv (real_of_num n))
            ==> ((real_of_num p) = (real_of_num 0) /\
                 ~(p = 1 \/ ~num_divides p n) \/
                 (real_of_num p) = (real_of_num 0) /\
                 ~(p = 1 \/ ~num_divides p m)) =
                x =
                (real_of_num 0) [45]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP PRIME_IMP_NZ))),28,31,35,40,41;
            real_abs x = real_div (real_of_num m) (real_of_num n)
            ==> ((real_of_num p) = (real_of_num 0) /\ ~(index p n = 0) \/
                 (real_of_num p) = (real_of_num 0) /\ ~(index p m = 0)) =
                x =
                (real_of_num 0) [46]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_ABS_ZERO; real_div; REAL_MUL_LZERO; INDEX_EQ_0]),28,31,35,40,45;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [REAL_DIV_EQ_0; REAL_POW_EQ_0]),28,31,35,40,46;
          real_abs x = real_div (real_of_num m) (real_of_num n)
          ==> ((if m = 0
                then (real_of_num 0)
                else real_div (real_pow (real_of_num p) (index p n))
                     (real_pow (real_of_num p) (index p m))) =
               (real_of_num 0)) =
              x =
              (real_of_num 0) [47]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),28,31,35,36,39;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),28,31,35,47;
        ~(n = 0) /\
        real_abs x = real_div (real_of_num m) (real_of_num n)
        ==> ((if m = 0
              then (real_of_num 0)
              else real_div (real_pow (real_of_num p) (index p n))
                   (real_pow (real_of_num p) (index p m))) =
             (real_of_num 0)) =
            x =
            (real_of_num 0) [48]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "n = 0")),28,31,32,34;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),28,31,48;
      ~prime p
      ==> ~(n = 0) /\
          real_abs x = real_div (real_of_num m) (real_of_num n)
      ==> ((if ~prime p \/ m = 0
            then (real_of_num 0)
            else real_div (real_pow (real_of_num p) (index p n))
                 (real_pow (real_of_num p) (index p m))) =
           (real_of_num 0)) =
          (~prime p \/ x = (real_of_num 0)) [49]
      proof
        assume ~prime p [50];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),28,50;
    qed
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "prime p")),28,30,49;
    !p x p' q.
    ~(q = 0) /\ real_abs x = real_div (real_of_num p') (real_of_num q)
    ==> ((if ~prime p \/ p' = 0
     then (real_of_num 0)
     else real_div (real_pow (real_of_num p) (index p q))
         (real_pow (real_of_num p) (index p p'))) =
    (real_of_num 0)) =
    (~prime p \/ x = (real_of_num 0)) [51] by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "p:num";
  parse_term "x:real";
  parse_term "m:num";
  parse_term "n:num"]),28,29;
    (!p m n.
    prime p /\ ~(m = 0) /\ ~(n = 0)
    ==> padic p (real_abs (real_div (real_of_num m) (real_of_num n))) =
    real_div (real_pow (real_of_num p) (index p n))
    (real_pow (real_of_num p) (index p m))) /\
    (!p x p' q.
    ~(q = 0) /\ real_abs x = real_div (real_of_num p') (real_of_num q)
    ==> (padic p (real_abs x) = (real_of_num 0)) =
    (~prime p \/ x = (real_of_num 0))) [52]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [REAL_ABS_DIV; REAL_ABS_NUM]),28,51;
    (!p m n.
    prime p /\ ~(m = 0) /\ ~(n = 0)
    ==> padic p (real_abs (real_div (real_of_num m) (real_of_num n))) =
    real_div (real_pow (real_of_num p) (index p n))
    (real_pow (real_of_num p) (index p m))) /\
    (!p x.
    rational x
    ==> (padic p (real_abs x) = (real_of_num 0)) =
    (~prime p \/ x = (real_of_num 0))) [53]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [RATIONAL_ALT; LEFT_IMP_EXISTS_THM]),28,52;
    (!p m n.
    prime p /\ ~(m = 0) /\ ~(n = 0)
    ==> padic p (real_abs (real_div (real_of_num m) (real_of_num n))) =
    real_div (real_pow (real_of_num p) (index p n))
    (real_pow (real_of_num p) (index p m))) /\
    (!p x.
    ((if rational x then padic p (real_abs x) else (real_of_num 0)) =
    (real_of_num 0)) =
    (~prime p \/ ~rational x \/ x = (real_of_num 0))) [54]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [MESON []
     (parse_term
        "((if q then y else &0) = &0 <=> ~p \\/ ~q \\/ x = &0) <=>\n        (q ==> (y = &0 <=> ~p \\/ x = &0))")]),28,53;
    (!p m n.
    prime p /\ ~(m = 0) /\ ~(n = 0)
    ==> (\p x. if rational x then padic p (real_abs x) else (real_of_num 0))
    p
    (real_div (real_of_num m) (real_of_num n)) =
    real_div (real_pow (real_of_num p) (index p n))
    (real_pow (real_of_num p) (index p m))) /\
    (!p x.
    ((\p x. if rational x then padic p (real_abs x) else (real_of_num 0)) p
    x =
    (real_of_num 0)) =
    (~prime p \/ ~rational x \/ x = (real_of_num 0))) /\
    (!p x.
    (\p x. if rational x then padic p (real_abs x) else (real_of_num 0)) p
    (real_abs x) =
    (\p x. if rational x then padic p (real_abs x) else (real_of_num 0)) p x) [55]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [RATIONAL_ABS_EQ; REAL_ABS_ABS; RATIONAL_CLOSED])),28,54;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC
  (parse_term
     "\\p x. if rational x then (padic:num->real->real) p (abs x)\n                        else &0")),28,55;
qed by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN
  (parse_term
     "?padic. !p m n.\n          padic p (&m / &n) =\n          if ~prime p \\/ m = 0 \\/ n = 0 then &0\n          else &p pow (index p n) / &p pow (index p m)")
  STRIP_ASSUME_TAC),26,27;
|miz})) in
  CONJUNCTS(new_specification ["qnorm"] qnorm_exists);;

let qnorm = Miz3_inline.prove
 (`!p m n. qnorm p (&m / &n) =
           if ~prime p \/ m = 0 \/ n = 0 then &0
           else &p pow (index p n) / &p pow (index p m)`,
  ("@binding:Examples/padics.ml:66:4:qnorm:0", {miz|!p m n. (qnorm p (&m / &n) =
(if ~prime p \/ m = 0 \/ n = 0
 then &0
 else &p pow index p n / &p pow index p m))
proof
  let p m n be num;
  cases;
  suppose ~prime p \/ m = 0 \/ n = 0 [case_hyp];
  qed by ASM_SIMP_TAC [RATIONAL_CLOSED; QNORM_EQ_0; REAL_DIV_EQ_0; REAL_OF_NUM_EQ], case_hyp;
  suppose ~(~prime p \/ m = 0 \/ n = 0) [case_hyp2];
    now [sufficient]
      assume prime p /\ ~(m = 0) /\ ~(n = 0) [hyp];
      thus qnorm p (&m / &n) = &p pow index p n / &p pow index p m by ASM_SIMP_TAC [qnorm_def], hyp;
    end;
    qnorm p (&m / &n) = &p pow index p n / &p pow index p m [reduced] by RULE_ASSUM_TAC (REWRITE_RULE [DE_MORGAN_THM]), case_hyp2, sufficient;
  qed by REWRITE_TAC, case_hyp2, reduced;
end;
|miz}));;

let QNORM_NEG = Miz3_inline.prove
 (`!p x. qnorm p (--x) = qnorm p x`,
  ("@binding:Examples/padics.ml:74:4:QNORM_NEG:0", {miz|forall p x. qnorm p (--x) = qnorm p x by MESON_TAC [QNORM_ABS; REAL_ABS_NEG];
|miz}));;

let QNORM_0 = Miz3_inline.prove
 (`!p. qnorm p (&0) = &0`,
  ("@binding:Examples/padics.ml:78:4:QNORM_0:0", {miz|forall p. qnorm p (&0) = &0 by REWRITE_TAC [QNORM_EQ_0];
|miz}));;

let QNORM_MUL = Miz3_inline.prove
 (`!p x y. (rational (x * y) ==> rational x /\ rational y)
           ==> qnorm p (x * y) = qnorm p x * qnorm p y`,
  ("@binding:Examples/padics.ml:82:4:QNORM_MUL:0", {miz|forall p x y.
    (rational (x * y) ==> rational x /\ rational y)
    ==> qnorm p (x * y) = qnorm p x * qnorm p y
proof
  let p be num;
  let x y be real;
  now [sufficient]
    assume prime p [hyp];
    assume rational x [hyp2];
    assume rational y [hyp3];
    thus (rational (x * y) ==> rational x /\ rational y)
    ==> qnorm p (x * y) = qnorm p x * qnorm p y
    proof
      now [sufficient7]
        let a1 b1 be num;
        thus ~(b1 = 0) /\ abs x = &a1 / &b1
        ==> (forall p'' q'.
                 ~(q' = 0) /\ abs y = &p'' / &q'
                 ==> qnorm p (&a1 / &b1 * &p'' / &q') =
                     qnorm p (&a1 / &b1) * qnorm p (&p'' / &q'))
        proof
          assume ~(b1 = 0) /\ abs x = &a1 / &b1 [hyp4];
          now [sufficient8]
            let a2 b2 be num;
            thus ~(b2 = 0) /\ abs y = &a2 / &b2
            ==> qnorm p (&a1 / &b1 * &a2 / &b2) =
                qnorm p (&a1 / &b1) * qnorm p (&a2 / &b2)
            proof
              assume ~(b2 = 0) /\ abs y = &a2 / &b2 [hyp5];
              (if a1 = 0 \/ a2 = 0
               then &0
               else &p pow index p (b1 * b2) / &p pow index p (a1 * a2)) =
              (if a1 = 0 then &0 else &p pow index p b1 / &p pow index p a1) *
              (if a2 = 0 then &0 else &p pow index p b2 / &p pow index p a2) [sufficient11]
              proof
                cases;
                suppose a1 = 0 [case_hyp];
                qed by ASM_REWRITE_TAC [REAL_MUL_LZERO], hyp, hyp4, hyp5, case_hyp;
                suppose ~(a1 = 0) [case_hyp2];
                  (if a2 = 0
                   then &0
                   else &p pow index p (b1 * b2) / &p pow index p (a1 * a2)) =
                  &p pow index p b1 / &p pow index p a1 *
                  (if a2 = 0 then &0 else &p pow index p b2 / &p pow index p a2) [sufficient12]
                  proof
                    cases;
                    suppose a2 = 0 [case_hyp3];
                    qed by ASM_REWRITE_TAC [REAL_MUL_RZERO], hyp, hyp4, hyp5, case_hyp2, case_hyp3;
                    suppose ~(a2 = 0) [case_hyp4];
                      ~(p = 0) [fact] by MATCH_MP PRIME_IMP_NZ, hyp;
                      ~(p = 0)
                      ==> (&p pow index p b1 * &p pow index p b2) /
                          (&p pow index p a1 * &p pow index p a2) =
                          &p pow index p b1 / &p pow index p a1 *
                          &p pow index p b2 / &p pow index p a2 [sufficient15] by (REWRITE_TAC [GSYM REAL_OF_NUM_EQ] THEN CONV_TAC REAL_FIELD), hyp, hyp4, hyp5, case_hyp2, case_hyp4;
                      (&p pow index p b1 * &p pow index p b2) /
                      (&p pow index p a1 * &p pow index p a2) =
                      &p pow index p b1 / &p pow index p a1 *
                      &p pow index p b2 / &p pow index p a2 [sufficient14] by MATCH_MP_TAC, sufficient15, fact;
                      &p pow index p (b1 * b2) / &p pow index p (a1 * a2) =
                      &p pow index p b1 / &p pow index p a1 *
                      &p pow index p b2 / &p pow index p a2 [sufficient13] by ASM_SIMP_TAC [INDEX_MUL; REAL_POW_ADD], hyp, hyp4, hyp5, case_hyp2, case_hyp4, sufficient14;
                    qed by ASM_REWRITE_TAC [REAL_MUL_RZERO], hyp, hyp4, hyp5, case_hyp2, case_hyp4, sufficient13;
                  end;
                qed by ASM_REWRITE_TAC [REAL_MUL_LZERO], hyp, hyp4, hyp5, case_hyp2, sufficient12;
              end;
              qnorm p (&(a1 * a2) * inv (&(b1 * b2))) =
              qnorm p (&a1 / &b1) * qnorm p (&a2 / &b2) [sufficient10] by ASM_REWRITE_TAC [qnorm; GSYM real_div; MULT_EQ_0], hyp, hyp4, hyp5, sufficient11;
              qnorm p ((&a1 * &a2) * inv (&b1) * inv (&b2)) =
              qnorm p (&a1 / &b1) * qnorm p (&a2 / &b2) [sufficient9] by REWRITE_TAC [GSYM REAL_INV_MUL; REAL_OF_NUM_MUL], sufficient10;
            qed by REWRITE_TAC
              [REAL_ARITH
                 `a1 / b1 * a2 / b2:real = (a1 * a2) * inv b1 * inv b2`], sufficient9;
          end;
        qed by MAP_EVERY X_GEN_TAC [`a2:num`; `b2:num`], hyp, hyp4, sufficient8;
      end;
      forall p' q.
          ~(q = 0) /\ abs x = &p' / &q
          ==> (forall p'' q'.
                   ~(q' = 0) /\ abs y = &p'' / &q'
                   ==> qnorm p (&p' / &q * &p'' / &q') =
                       qnorm p (&p' / &q) * qnorm p (&p'' / &q')) [sufficient6] by MAP_EVERY X_GEN_TAC [`a1:num`; `b1:num`], hyp, sufficient7;
      rational x
      ==> rational y
      ==> qnorm p (abs x * abs y) = qnorm p (abs x) * qnorm p (abs y) [sufficient5] by SIMP_TAC [RATIONAL_ALT; LEFT_IMP_EXISTS_THM], hyp, sufficient6;
      qnorm p (abs x * abs y) = qnorm p (abs x) * qnorm p (abs y) [sufficient4] by MAP_EVERY UNDISCH_TAC [`rational y`; `rational x`], hyp, hyp2, hyp3, sufficient5;
      qnorm p (abs (x * y)) = qnorm p (abs x) * qnorm p (abs y) [sufficient3] by REWRITE_TAC [REAL_ABS_MUL], sufficient4;
      qnorm p (x * y) = qnorm p x * qnorm p y [sufficient2] by ONCE_REWRITE_TAC [GSYM QNORM_ABS], sufficient3;
    qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, sufficient2;
  end;
qed by MAP_EVERY
  (fun t ->
     thenl_ (ASM_CASES_TAC t)
       [ALL_TAC; ASM_METIS_TAC [QNORM_EQ_0; REAL_ENTIRE]])
  [`prime p`; `rational x`; `rational y`], sufficient;
|miz}));;

let QNORM_1 = Miz3_inline.prove
 (`!p. qnorm p (&1) = if prime p then &1 else &0`,
  ("@binding:Examples/padics.ml:105:4:QNORM_1:0", {miz|forall p. qnorm p (&1) = (if prime p then &1 else &0)
proof
  let p be num;
  cases;
  suppose prime p [case_hyp];
    ~(&1 = &0) /\ qnorm p (&1 * &1) = qnorm p (&1) [sufficient2] by (REWRITE_TAC [REAL_MUL_LID] THEN CONV_TAC REAL_RAT_REDUCE_CONV), case_hyp;
    ~(qnorm p (&1) = &0) /\ qnorm p (&1) * qnorm p (&1) = qnorm p (&1) [sufficient] by ASM_SIMP_TAC [QNORM_EQ_0; RATIONAL_CLOSED; GSYM QNORM_MUL], case_hyp, sufficient2;
    qnorm p (&1) = &1 [reduced] by MATCH_MP_TAC (REAL_RING `~(x = &0) /\ x * x = x ==> x = &1`), sufficient;
  qed by REWRITE_TAC, case_hyp, reduced;
  suppose ~prime p [case_hyp2];
  qed by ASM_REWRITE_TAC [QNORM_EQ_0], case_hyp2;
end;
|miz}));;

let QNORM_INV = Miz3_inline.prove
 (`!p x. rational x ==> qnorm p (inv x) = inv(qnorm p x)`,
  ("@binding:Examples/padics.ml:112:4:QNORM_INV:0", {miz|forall p x. rational x ==> qnorm p (inv x) = inv (qnorm p x)
proof
  let p be num;
  let x be real;
  assume rational x [hyp];
  cases;
  suppose x = &0 [case_hyp];
  qed by ASM_REWRITE_TAC [REAL_INV_0; QNORM_0], case_hyp;
  suppose ~(x = &0) [case_hyp2];
    cases;
    suppose prime p [case_hyp3];
      qnorm p (inv x) * qnorm p x = &1 [sufficient] by ASM_SIMP_TAC [GSYM QNORM_MUL; RATIONAL_CLOSED; REAL_MUL_LINV; QNORM_1], hyp, case_hyp2, case_hyp3;
    qed by MATCH_MP_TAC (REAL_FIELD `x * y = &1 ==> x = inv y`), sufficient;
    suppose ~prime p [case_hyp4];
    qed by ASM_METIS_TAC [QNORM_EQ_0; REAL_INV_0], hyp, case_hyp2, case_hyp4;
  end;
end;
|miz}));;

let QNORM_POS_LE = Miz3_inline.prove
 (`!p x. &0 <= qnorm p x`,
  ("@binding:Examples/padics.ml:121:4:QNORM_POS_LE:0", {miz|forall p x. &0 <= qnorm p x
proof
  let p be num;
  let x be real;
  prime p /\ rational x /\ ~(x = &0) ==> &0 <= qnorm p x [sufficient2]
  proof
    assume prime p /\ rational x /\ ~(x = &0) [hyp];
    prime p [part] by MESON_TAC, hyp;
    rational x [part2] by MESON_TAC, hyp;
    ~(x = &0) [part3] by MESON_TAC, hyp;
    forall p' q.
        ~(q = 0) /\ abs x = &p' / &q
        ==> ~(abs x = &0)
        ==> &0 <= qnorm p (&p' / &q) [sufficient6] by (SIMP_TAC [REAL_DIV_EQ_0; REAL_OF_NUM_EQ] THEN ASM_SIMP_TAC [qnorm_def; REAL_LE_DIV; REAL_POW_LE; REAL_POS]), part;
    forall p' q.
        ~(q = 0) /\ abs x = &p' / &q
        ==> ~(x = &0)
        ==> &0 <= qnorm p (&p' / &q) [sufficient5] by ONCE_REWRITE_TAC [GSYM REAL_ABS_ZERO], sufficient6;
    rational x ==> ~(x = &0) ==> &0 <= qnorm p (abs x) [sufficient4] by SIMP_TAC [RATIONAL_ALT; LEFT_IMP_EXISTS_THM], part, sufficient5;
    &0 <= qnorm p (abs x) [sufficient3] by MAP_EVERY UNDISCH_TAC [`~(x = &0)`; `rational x`], part, part2, part3, sufficient4;
  qed by ONCE_REWRITE_TAC [GSYM QNORM_ABS], sufficient3;
  ~(qnorm p x = &0) ==> &0 <= qnorm p x [sufficient] by REWRITE_TAC [QNORM_EQ_0; DE_MORGAN_THM], sufficient2;
qed by MATCH_MP_TAC (REAL_ARITH `(~(x = &0) ==> &0 <= x) ==> &0 <= x`), sufficient;
|miz}));;

let QNORM_POS_LT = Miz3_inline.prove
 (`!p x. &0 < qnorm p x <=> prime p /\ rational x /\ ~(x = &0)`,
  ("@binding:Examples/padics.ml:133:4:QNORM_POS_LT:0", {miz|forall p x. &0 < qnorm p x <=> prime p /\ rational x /\ ~(x = &0)
proof
  forall p x.
      &0 <= qnorm p x /\ ~(qnorm p x = &0) <=>
      prime p /\ rational x /\ ~(x = &0) [sufficient] by (REWRITE_TAC [QNORM_POS_LE; QNORM_EQ_0] THEN CONV_TAC TAUT);
qed by REWRITE_TAC [REAL_ARITH `&0 < x <=> &0 <= x /\ ~(x = &0)`], sufficient;
|miz}));;

let QNORM_ULTRA = Miz3_inline.prove
 (`!p x y. (rational(x + y) ==> rational x /\ rational y)
           ==> qnorm p (x + y) <= max (qnorm p x) (qnorm p y)`,
  ("@binding:Examples/padics.ml:138:4:QNORM_ULTRA:0", {miz|!(p:num) (x:real) (y:real).
    ((rational:real->bool)
     ((real_add:real->real->real) (x:real) (y:real))
     ==> (rational:real->bool) (x:real) /\
         (rational:real->bool) (y:real))
    ==> (real_le:real->real->bool)
        ((qnorm:num->real->real) (p:num)
        ((real_add:real->real->real) (x:real) (y:real)))
        ((real_max:real->real->real)
         ((qnorm:num->real->real) (p:num) (x:real))
        ((qnorm:num->real->real) (p:num) (y:real))) [1]
proof
  !(x:real) (y:real) (p:num).
      ((rational:real->bool)
       ((real_add:real->real->real) (x:real) (y:real))
       ==> (rational:real->bool) (x:real) /\
           (rational:real->bool) (y:real))
      ==> (real_le:real->real->bool)
          ((qnorm:num->real->real) (p:num)
          ((real_add:real->real->real) (x:real) (y:real)))
          ((real_max:real->real->real)
           ((qnorm:num->real->real) (p:num) (x:real))
          ((qnorm:num->real->real) (p:num) (y:real))) [2]
  proof
    let x y be real;
    let p be num;
    (x:real) = (real_of_num:num->real)0
    ==> ((rational:real->bool) ((real_add:real->real->real) (x:real) (y:real))
    ==> (rational:real->bool) (x:real) /\ (rational:real->bool) (y:real))
    ==> (real_le:real->real->bool)
    ((qnorm:num->real->real) (p:num)
    ((real_add:real->real->real) (x:real) (y:real)))
    ((real_max:real->real->real) ((qnorm:num->real->real) (p:num) (x:real))
    ((qnorm:num->real->real) (p:num) (y:real))) [3]
    proof
      assume (x:real) = (real_of_num:num->real)0 [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [REAL_ADD_LID; REAL_ARITH (parse_term "y <= max x y")]),4;
    ~((x:real) = (real_of_num:num->real)0)
    ==> ((rational:real->bool) ((real_add:real->real->real) (x:real) (y:real))
    ==> (rational:real->bool) (x:real) /\ (rational:real->bool) (y:real))
    ==> (real_le:real->real->bool)
    ((qnorm:num->real->real) (p:num)
    ((real_add:real->real->real) (x:real) (y:real)))
    ((real_max:real->real->real) ((qnorm:num->real->real) (p:num) (x:real))
    ((qnorm:num->real->real) (p:num) (y:real))) [5]
    proof
      assume ~((x:real) = (real_of_num:num->real)0) [6];
      (y:real) = (real_of_num:num->real)0
      ==> ((rational:real->bool)
           ((real_add:real->real->real) (x:real) (y:real))
           ==> (rational:real->bool) (x:real) /\
               (rational:real->bool) (y:real))
      ==> (real_le:real->real->bool)
          ((qnorm:num->real->real) (p:num)
          ((real_add:real->real->real) (x:real) (y:real)))
          ((real_max:real->real->real)
           ((qnorm:num->real->real) (p:num) (x:real))
          ((qnorm:num->real->real) (p:num) (y:real))) [7]
      proof
        assume (y:real) = (real_of_num:num->real)0 [8];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [REAL_ADD_RID; REAL_ARITH (parse_term "x <= max x y")]),6,8;
      ~((y:real) = (real_of_num:num->real)0)
      ==> ((rational:real->bool)
           ((real_add:real->real->real) (x:real) (y:real))
           ==> (rational:real->bool) (x:real) /\
               (rational:real->bool) (y:real))
      ==> (real_le:real->real->bool)
          ((qnorm:num->real->real) (p:num)
          ((real_add:real->real->real) (x:real) (y:real)))
          ((real_max:real->real->real)
           ((qnorm:num->real->real) (p:num) (x:real))
          ((qnorm:num->real->real) (p:num) (y:real))) [9]
      proof
        assume ~((y:real) = (real_of_num:num->real)0) [10];
        (prime:num->bool) (p:num)
        ==> ((rational:real->bool)
             ((real_add:real->real->real) (x:real) (y:real))
             ==> (rational:real->bool) (x:real) /\
                 (rational:real->bool) (y:real))
        ==> (real_le:real->real->bool)
            ((qnorm:num->real->real) (p:num)
            ((real_add:real->real->real) (x:real) (y:real)))
            ((real_max:real->real->real)
             ((qnorm:num->real->real) (p:num) (x:real))
            ((qnorm:num->real->real) (p:num) (y:real))) [11]
        proof
          assume (prime:num->bool) (p:num) [12];
          (rational:real->bool)
          ((real_add:real->real->real) (x:real) (y:real))
          ==> ((rational:real->bool)
               ((real_add:real->real->real) (x:real) (y:real))
               ==> (rational:real->bool) (x:real) /\
                   (rational:real->bool) (y:real))
          ==> (real_le:real->real->bool)
              ((qnorm:num->real->real) (p:num)
              ((real_add:real->real->real) (x:real) (y:real)))
              ((real_max:real->real->real)
               ((qnorm:num->real->real) (p:num) (x:real))
              ((qnorm:num->real->real) (p:num) (y:real))) [13]
          proof
            assume (rational:real->bool)
                   ((real_add:real->real->real) (x:real) (y:real)) [14];
            !(x:real) (y:real).
                (~((x:real) = (real_of_num:num->real)0)
                 ==> ~((y:real) = (real_of_num:num->real)0)
                 ==> (prime:num->bool) (p:num)
                 ==> (rational:real->bool)
                     ((real_add:real->real->real) (x:real) (y:real))
                 ==> (rational:real->bool) (x:real) /\
                     (rational:real->bool) (y:real)
                 ==> (real_le:real->real->bool)
                     ((qnorm:num->real->real) (p:num)
                     ((real_add:real->real->real) (x:real) (y:real)))
                     ((real_max:real->real->real)
                      ((qnorm:num->real->real) (p:num) (x:real))
                     ((qnorm:num->real->real) (p:num) (y:real))))
                ==> ~((y:real) = (real_of_num:num->real)0)
                ==> ~((x:real) = (real_of_num:num->real)0)
                ==> (prime:num->bool) (p:num)
                ==> (rational:real->bool)
                    ((real_add:real->real->real) (y:real) (x:real))
                ==> (rational:real->bool) (y:real) /\
                    (rational:real->bool) (x:real)
                ==> (real_le:real->real->bool)
                    ((qnorm:num->real->real) (p:num)
                    ((real_add:real->real->real) (y:real) (x:real)))
                    ((real_max:real->real->real)
                     ((qnorm:num->real->real) (p:num) (y:real))
                    ((qnorm:num->real->real) (p:num) (x:real))) [15]
              from MESON_TAC [REAL_ADD_SYM; REAL_ARITH (parse_term "max a b = max b a")];
            !(x:real) (y:real).
                (rational:real->bool) (y:real)
                ==> (rational:real->bool) (x:real)
                ==> (rational:real->bool)
                    ((real_add:real->real->real) (x:real) (y:real))
                ==> (prime:num->bool) (p:num)
                ==> ~((y:real) = (real_of_num:num->real)0)
                ==> ~((x:real) = (real_of_num:num->real)0)
                ==> (real_le:real->real->bool)
                    ((real_abs:real->real) (y:real))
                    ((real_abs:real->real) (x:real))
                ==> (real_le:real->real->bool)
                    ((qnorm:num->real->real) (p:num)
                    ((real_add:real->real->real) (x:real) (y:real)))
                    ((real_max:real->real->real)
                     ((qnorm:num->real->real) (p:num) (x:real))
                    ((qnorm:num->real->real) (p:num) (y:real))) [16]
            proof
              let x y be real;
              assume (rational:real->bool) (y:real) [17];
              assume (rational:real->bool) (x:real) [18];
              assume (rational:real->bool)
                     ((real_add:real->real->real) (x:real) (y:real)) [19];
              assume (prime:num->bool) (p:num) [20];
              assume ~((y:real) = (real_of_num:num->real)0) [21];
              assume ~((x:real) = (real_of_num:num->real)0) [22];
              assume (real_le:real->real->bool)
                     ((real_abs:real->real) (y:real))
                     ((real_abs:real->real) (x:real)) [23];
              !(a1:num) (b1:num).
                  ~((b1:num) = 0) /\
                  (real_abs:real->real) (x:real) =
                  (real_div:real->real->real)
                  ((real_of_num:num->real)(a1:num))
                  ((real_of_num:num->real)(b1:num))
                  ==> (!(p':num) (q:num).
                           ~((q:num) = 0) /\
                           (real_abs:real->real) (y:real) =
                           (real_div:real->real->real)
                           ((real_of_num:num->real)(p':num))
                           ((real_of_num:num->real)(q:num))
                           ==> ~((y:real) = (real_of_num:num->real)0)
                           ==> ~((x:real) = (real_of_num:num->real)0)
                           ==> (real_le:real->real->bool)
                               ((qnorm:num->real->real) (p:num)
                               ((real_add:real->real->real) (x:real)
                               (y:real)))
                               ((real_max:real->real->real)
                                ((qnorm:num->real->real) (p:num)
                                (x:real))
                               ((qnorm:num->real->real) (p:num)
                               (y:real)))) [24]
              proof
                let a1 b1 be num;
                (real_abs:real->real) (x:real) =
                (real_div:real->real->real)
                ((real_of_num:num->real)(a1:num))
                ((real_of_num:num->real)(b1:num))
                ==> ~((b1:num) = 0)
                ==> (!(p':num) (q:num).
                         ~((q:num) = 0) /\
                         (real_abs:real->real) (y:real) =
                         (real_div:real->real->real)
                         ((real_of_num:num->real)(p':num))
                         ((real_of_num:num->real)(q:num))
                         ==> ~((y:real) = (real_of_num:num->real)0)
                         ==> ~((x:real) = (real_of_num:num->real)0)
                         ==> (real_le:real->real->bool)
                             ((qnorm:num->real->real) (p:num)
                             ((real_add:real->real->real) (x:real)
                             (y:real)))
                             ((real_max:real->real->real)
                              ((qnorm:num->real->real) (p:num)
                              (x:real))
                             ((qnorm:num->real->real) (p:num) (y:real)))) [25]
                proof
                  assume (real_abs:real->real) (x:real) =
                         (real_div:real->real->real)
                         ((real_of_num:num->real)(a1:num))
                         ((real_of_num:num->real)(b1:num)) [26];
                  assume ~((b1:num) = 0) [27];
                  !(a2:num) (b2:num).
                      ~((b2:num) = 0) /\
                      (real_abs:real->real) (y:real) =
                      (real_div:real->real->real)
                      ((real_of_num:num->real)(a2:num))
                      ((real_of_num:num->real)(b2:num))
                      ==> ~((y:real) = (real_of_num:num->real)0)
                      ==> ~((x:real) = (real_of_num:num->real)0)
                      ==> (real_le:real->real->bool)
                          ((qnorm:num->real->real) (p:num)
                          ((real_add:real->real->real) (x:real)
                          (y:real)))
                          ((real_max:real->real->real)
                           ((qnorm:num->real->real) (p:num) (x:real))
                          ((qnorm:num->real->real) (p:num) (y:real))) [28]
                  proof
                    let a2 b2 be num;
                    (real_abs:real->real) (y:real) =
                    (real_div:real->real->real)
                    ((real_of_num:num->real)(a2:num))
                    ((real_of_num:num->real)(b2:num))
                    ==> ~((b2:num) = 0)
                    ==> ~((y:real) = (real_of_num:num->real)0)
                    ==> ~((x:real) = (real_of_num:num->real)0)
                    ==> (real_le:real->real->bool)
                        ((qnorm:num->real->real) (p:num)
                        ((real_add:real->real->real) (x:real) (y:real)))
                        ((real_max:real->real->real)
                         ((qnorm:num->real->real) (p:num) (x:real))
                        ((qnorm:num->real->real) (p:num) (y:real))) [29]
                    proof
                      assume (real_abs:real->real) (y:real) =
                             (real_div:real->real->real)
                             ((real_of_num:num->real)(a2:num))
                             ((real_of_num:num->real)(b2:num)) [30];
                      assume ~((b2:num) = 0) [31];
                      ~((a1:num) = 0)
                      ==> ~((a2:num) = 0)
                      ==> (real_le:real->real->bool)
                          ((qnorm:num->real->real) (p:num)
                          ((real_add:real->real->real) (x:real)
                          (y:real)))
                          ((real_max:real->real->real)
                           ((qnorm:num->real->real) (p:num) (x:real))
                          ((qnorm:num->real->real) (p:num) (y:real))) [32]
                      proof
                        assume ~((a1:num) = 0) [33];
                        assume ~((a2:num) = 0) [34];
                        (a2:num) * (b1:num) <= (a1:num) * (b2:num)
                        ==> (real_le:real->real->bool)
                            ((qnorm:num->real->real) (p:num)
                            ((real_div:real->real->real)
                             ((real_of_num:num->real)((a1:num) *
                                                      (b2:num) +
                                                      (a2:num) *
                                                      (b1:num)))
                            ((real_of_num:num->real)((b1:num) *
                                                     (b2:num)))))
                            ((real_max:real->real->real)
                             ((qnorm:num->real->real) (p:num)
                             ((real_div:real->real->real)
                              ((real_of_num:num->real)(a1:num))
                             ((real_of_num:num->real)(b1:num))))
                            ((qnorm:num->real->real) (p:num)
                            ((real_div:real->real->real)
                             ((real_of_num:num->real)(a2:num))
                            ((real_of_num:num->real)(b2:num))))) [35]
                        proof
                          assume (a2:num) * (b1:num) <=
                                 (a1:num) * (b2:num) [36];
                          ~((p:num) = 0)
                          ==> (real_le:real->real->bool)
                              ((real_div:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_of_num:num->real)(p:num))
                               ((index:num->num->num) (p:num)
                               ((b1:num) * (b2:num))))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num)
                              ((a1:num) * (b2:num) +
                               (a2:num) * (b1:num)))))
                              ((real_div:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_of_num:num->real)(p:num))
                               ((index:num->num->num) (p:num) (b1:num)))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num) (a1:num)))) \/
                              (real_le:real->real->bool)
                              ((real_div:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_of_num:num->real)(p:num))
                               ((index:num->num->num) (p:num)
                               ((b1:num) * (b2:num))))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num)
                              ((a1:num) * (b2:num) +
                               (a2:num) * (b1:num)))))
                              ((real_div:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_of_num:num->real)(p:num))
                               ((index:num->num->num) (p:num) (b2:num)))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num) (a2:num)))) [37]
                          proof
                            assume ~((p:num) = 0) [38];
                            (MIN:num->num->num)
                            ((index:num->num->num) (p:num)
                            ((a1:num) * (b2:num)))
                            ((index:num->num->num) (p:num)
                            ((a2:num) * (b1:num))) <=
                            (index:num->num->num) (p:num)
                            ((a1:num) * (b2:num) + (a2:num) * (b1:num)) [39]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [INDEX_ADD_MIN]),20,19,27,26,31,30,34,33,36,38;
                            (MIN:num->num->num)
                            ((index:num->num->num) (p:num)
                            ((b2:num) * (a1:num)))
                            ((index:num->num->num) (p:num)
                            ((b1:num) * (a2:num))) <=
                            (index:num->num->num) (p:num)
                            ((a1:num) * (b2:num) + (a2:num) * (b1:num)) [40]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [MULT_SYM]),20,19,27,26,31,30,34,33,36,38,39;
                            (index:num->num->num) (p:num)
                            ((b2:num) * (a1:num)) <=
                            (index:num->num->num) (p:num)
                            ((a1:num) * (b2:num) + (a2:num) * (b1:num)) \/
                            (index:num->num->num) (p:num)
                            ((b1:num) * (a2:num)) <=
                            (index:num->num->num) (p:num)
                            ((a1:num) * (b2:num) + (a2:num) * (b1:num)) [41]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "x <= z \\/ y <= z <=> MIN x y <= z")]),20,19,27,26,31,30,34,33,36,38,40;
                            (index:num->num->num) (p:num) (b2:num) +
                            (index:num->num->num) (p:num) (a1:num) <=
                            (index:num->num->num) (p:num)
                            ((a1:num) * (b2:num) + (a2:num) * (b1:num)) \/
                            (index:num->num->num) (p:num) (b1:num) +
                            (index:num->num->num) (p:num) (a2:num) <=
                            (index:num->num->num) (p:num)
                            ((a1:num) * (b2:num) + (a2:num) * (b1:num)) [42]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM INDEX_MUL]),20,19,27,26,31,30,34,33,36,38,41;
                            (index:num->num->num) (p:num) (b2:num) +
                            (index:num->num->num) (p:num) (a1:num) <=
                            (index:num->num->num) (p:num)
                            ((a1:num) * (b2:num) + (a2:num) * (b1:num)) \/
                            ((index:num->num->num) (p:num) (b1:num) +
                             (index:num->num->num) (p:num) (b2:num)) +
                            (index:num->num->num) (p:num) (a2:num) <=
                            (index:num->num->num) (p:num) (b2:num) +
                            (index:num->num->num) (p:num)
                            ((a1:num) * (b2:num) + (a2:num) * (b1:num)) [43]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [ARITH_RULE (parse_term "(b1 + b2) + a1:num <= b2 + c <=> b1 + a1 <= c")]),20,19,27,26,31,30,34,33,36,38,42;
                            ((index:num->num->num) (p:num) (b1:num) +
                             (index:num->num->num) (p:num) (b2:num)) +
                            (index:num->num->num) (p:num) (a1:num) <=
                            (index:num->num->num) (p:num) (b1:num) +
                            (index:num->num->num) (p:num)
                            ((a1:num) * (b2:num) + (a2:num) * (b1:num)) \/
                            ((index:num->num->num) (p:num) (b1:num) +
                             (index:num->num->num) (p:num) (b2:num)) +
                            (index:num->num->num) (p:num) (a2:num) <=
                            (index:num->num->num) (p:num) (b2:num) +
                            (index:num->num->num) (p:num)
                            ((a1:num) * (b2:num) + (a2:num) * (b1:num)) [44]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [ARITH_RULE (parse_term "(b1 + b2) + a1:num <= b1 + c <=> b2 + a1 <= c")]),20,19,27,26,31,30,34,33,36,38,43;
                            (real_le:real->real->bool)
                            ((real_of_num:num->real)1)
                            ((real_of_num:num->real)(p:num)) /\
                            ((index:num->num->num) (p:num)
                             ((b1:num) * (b2:num)) +
                             (index:num->num->num) (p:num) (a1:num) <=
                             (index:num->num->num) (p:num) (b1:num) +
                             (index:num->num->num) (p:num)
                             ((a1:num) * (b2:num) +
                              (a2:num) * (b1:num)) \/
                             (index:num->num->num) (p:num)
                             ((b1:num) * (b2:num)) +
                             (index:num->num->num) (p:num) (a2:num) <=
                             (index:num->num->num) (p:num) (b2:num) +
                             (index:num->num->num) (p:num)
                             ((a1:num) * (b2:num) +
                              (a2:num) * (b1:num))) [45]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_OF_NUM_LE; PRIME_IMP_NZ; LE_1; INDEX_MUL]),20,19,27,26,31,30,34,33,36,38,44;
                            (real_le:real->real->bool)
                            ((real_pow:real->num->real)
                             ((real_of_num:num->real)(p:num))
                            ((index:num->num->num) (p:num)
                             ((b1:num) * (b2:num)) +
                             (index:num->num->num) (p:num) (a1:num)))
                            ((real_pow:real->num->real)
                             ((real_of_num:num->real)(p:num))
                            ((index:num->num->num) (p:num) (b1:num) +
                             (index:num->num->num) (p:num)
                             ((a1:num) * (b2:num) +
                              (a2:num) * (b1:num)))) \/
                            (real_le:real->real->bool)
                            ((real_pow:real->num->real)
                             ((real_of_num:num->real)(p:num))
                            ((index:num->num->num) (p:num)
                             ((b1:num) * (b2:num)) +
                             (index:num->num->num) (p:num) (a2:num)))
                            ((real_pow:real->num->real)
                             ((real_of_num:num->real)(p:num))
                            ((index:num->num->num) (p:num) (b2:num) +
                             (index:num->num->num) (p:num)
                             ((a1:num) * (b2:num) +
                              (a2:num) * (b1:num)))) [46]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (MESON [REAL_POW_MONO]
     (parse_term
        "&1 <= p /\\ (u <= v \\/ x <= y)\n    ==> p pow u <= p pow v \\/ p pow x <= p pow y"))),20,19,27,26,31,30,34,33,36,38,45;
                            (real_le:real->real->bool)
                            ((real_mul:real->real->real)
                             ((real_pow:real->num->real)
                              ((real_of_num:num->real)(p:num))
                             ((index:num->num->num) (p:num)
                             ((b1:num) * (b2:num))))
                            ((real_pow:real->num->real)
                             ((real_of_num:num->real)(p:num))
                            ((index:num->num->num) (p:num) (a1:num))))
                            ((real_mul:real->real->real)
                             ((real_pow:real->num->real)
                              ((real_of_num:num->real)(p:num))
                             ((index:num->num->num) (p:num) (b1:num)))
                            ((real_pow:real->num->real)
                             ((real_of_num:num->real)(p:num))
                            ((index:num->num->num) (p:num)
                            ((a1:num) * (b2:num) + (a2:num) * (b1:num))))) \/
                            (real_le:real->real->bool)
                            ((real_mul:real->real->real)
                             ((real_pow:real->num->real)
                              ((real_of_num:num->real)(p:num))
                             ((index:num->num->num) (p:num)
                             ((b1:num) * (b2:num))))
                            ((real_pow:real->num->real)
                             ((real_of_num:num->real)(p:num))
                            ((index:num->num->num) (p:num) (a2:num))))
                            ((real_mul:real->real->real)
                             ((real_pow:real->num->real)
                              ((real_of_num:num->real)(p:num))
                             ((index:num->num->num) (p:num) (b2:num)))
                            ((real_pow:real->num->real)
                             ((real_of_num:num->real)(p:num))
                            ((index:num->num->num) (p:num)
                            ((a1:num) * (b2:num) + (a2:num) * (b1:num))))) [47]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_POW_ADD]),20,19,27,26,31,30,34,33,36,38,46;
                            (real_le:real->real->bool)
                            ((real_div:real->real->real)
                             ((real_mul:real->real->real)
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num)
                              ((b1:num) * (b2:num))))
                             ((real_pow:real->num->real)
                              ((real_of_num:num->real)(p:num))
                             ((index:num->num->num) (p:num) (a1:num))))
                            ((real_pow:real->num->real)
                             ((real_of_num:num->real)(p:num))
                            ((index:num->num->num) (p:num)
                            ((a1:num) * (b2:num) + (a2:num) * (b1:num)))))
                            ((real_pow:real->num->real)
                             ((real_of_num:num->real)(p:num))
                            ((index:num->num->num) (p:num) (b1:num))) \/
                            (real_le:real->real->bool)
                            ((real_div:real->real->real)
                             ((real_mul:real->real->real)
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num)
                              ((b1:num) * (b2:num))))
                             ((real_pow:real->num->real)
                              ((real_of_num:num->real)(p:num))
                             ((index:num->num->num) (p:num) (a2:num))))
                            ((real_pow:real->num->real)
                             ((real_of_num:num->real)(p:num))
                            ((index:num->num->num) (p:num)
                            ((a1:num) * (b2:num) + (a2:num) * (b1:num)))))
                            ((real_pow:real->num->real)
                             ((real_of_num:num->real)(p:num))
                            ((index:num->num->num) (p:num) (b2:num))) [48]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LE_LDIV_EQ; REAL_OF_NUM_LT; LE_1; REAL_POW_LT]),20,19,27,26,31,30,34,33,36,38,47;
                            (real_le:real->real->bool)
                            ((real_mul:real->real->real)
                             ((real_div:real->real->real)
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num)
                              ((b1:num) * (b2:num))))
                             ((real_pow:real->num->real)
                              ((real_of_num:num->real)(p:num))
                             ((index:num->num->num) (p:num)
                             ((a1:num) * (b2:num) +
                              (a2:num) * (b1:num)))))
                            ((real_pow:real->num->real)
                             ((real_of_num:num->real)(p:num))
                            ((index:num->num->num) (p:num) (a1:num))))
                            ((real_pow:real->num->real)
                             ((real_of_num:num->real)(p:num))
                            ((index:num->num->num) (p:num) (b1:num))) \/
                            (real_le:real->real->bool)
                            ((real_mul:real->real->real)
                             ((real_div:real->real->real)
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num)
                              ((b1:num) * (b2:num))))
                             ((real_pow:real->num->real)
                              ((real_of_num:num->real)(p:num))
                             ((index:num->num->num) (p:num)
                             ((a1:num) * (b2:num) +
                              (a2:num) * (b1:num)))))
                            ((real_pow:real->num->real)
                             ((real_of_num:num->real)(p:num))
                            ((index:num->num->num) (p:num) (a2:num))))
                            ((real_pow:real->num->real)
                             ((real_of_num:num->real)(p:num))
                            ((index:num->num->num) (p:num) (b2:num))) [49]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_ARITH (parse_term "a / b * c:real = (a * c) / b")]),20,19,27,26,31,30,34,33,36,38,48;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LE_RDIV_EQ; REAL_OF_NUM_LT; LE_1; REAL_POW_LT]),20,19,27,26,31,30,34,33,36,38,49;
                          (real_le:real->real->bool)
                          ((real_div:real->real->real)
                           ((real_pow:real->num->real)
                            ((real_of_num:num->real)(p:num))
                           ((index:num->num->num) (p:num)
                           ((b1:num) * (b2:num))))
                          ((real_pow:real->num->real)
                           ((real_of_num:num->real)(p:num))
                          ((index:num->num->num) (p:num)
                          ((a1:num) * (b2:num) + (a2:num) * (b1:num)))))
                          ((real_div:real->real->real)
                           ((real_pow:real->num->real)
                            ((real_of_num:num->real)(p:num))
                           ((index:num->num->num) (p:num) (b1:num)))
                          ((real_pow:real->num->real)
                           ((real_of_num:num->real)(p:num))
                          ((index:num->num->num) (p:num) (a1:num)))) \/
                          (real_le:real->real->bool)
                          ((real_div:real->real->real)
                           ((real_pow:real->num->real)
                            ((real_of_num:num->real)(p:num))
                           ((index:num->num->num) (p:num)
                           ((b1:num) * (b2:num))))
                          ((real_pow:real->num->real)
                           ((real_of_num:num->real)(p:num))
                          ((index:num->num->num) (p:num)
                          ((a1:num) * (b2:num) + (a2:num) * (b1:num)))))
                          ((real_div:real->real->real)
                           ((real_pow:real->num->real)
                            ((real_of_num:num->real)(p:num))
                           ((index:num->num->num) (p:num) (b2:num)))
                          ((real_pow:real->num->real)
                           ((real_of_num:num->real)(p:num))
                          ((index:num->num->num) (p:num) (a2:num)))) [50]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP PRIME_IMP_NZ))),20,19,27,26,31,30,34,33,36,37;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [qnorm; MULT_EQ_0; REAL_LE_MAX; ADD_EQ_0]),20,19,27,26,31,30,34,33,36,50;
                        (real_le:real->real->bool)
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real)(a2:num))
                        ((real_of_num:num->real)(b1:num)))
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real)(a1:num))
                        ((real_of_num:num->real)(b2:num)))
                        ==> (real_le:real->real->bool)
                            ((qnorm:num->real->real) (p:num)
                            ((real_div:real->real->real)
                             ((real_add:real->real->real)
                              ((real_mul:real->real->real)
                               ((real_of_num:num->real)(a1:num))
                              ((real_of_num:num->real)(b2:num)))
                             ((real_mul:real->real->real)
                              ((real_of_num:num->real)(a2:num))
                             ((real_of_num:num->real)(b1:num))))
                            ((real_mul:real->real->real)
                             ((real_of_num:num->real)(b1:num))
                            ((real_of_num:num->real)(b2:num)))))
                            ((real_max:real->real->real)
                             ((qnorm:num->real->real) (p:num)
                             ((real_div:real->real->real)
                              ((real_of_num:num->real)(a1:num))
                             ((real_of_num:num->real)(b1:num))))
                            ((qnorm:num->real->real) (p:num)
                            ((real_div:real->real->real)
                             ((real_of_num:num->real)(a2:num))
                            ((real_of_num:num->real)(b2:num))))) [51]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_MUL; REAL_OF_NUM_ADD; REAL_OF_NUM_LE]),20,19,27,26,31,30,34,33,35;
                        (real_le:real->real->bool)
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real)(a2:num))
                        ((real_of_num:num->real)(b1:num)))
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real)(a1:num))
                        ((real_of_num:num->real)(b2:num)))
                        ==> (real_le:real->real->bool)
                            ((qnorm:num->real->real) (p:num)
                            ((real_add:real->real->real)
                             ((real_div:real->real->real)
                              ((real_of_num:num->real)(a1:num))
                             ((real_of_num:num->real)(b1:num)))
                            ((real_div:real->real->real)
                             ((real_of_num:num->real)(a2:num))
                            ((real_of_num:num->real)(b2:num)))))
                            ((real_max:real->real->real)
                             ((qnorm:num->real->real) (p:num)
                             ((real_div:real->real->real)
                              ((real_of_num:num->real)(a1:num))
                             ((real_of_num:num->real)(b1:num))))
                            ((qnorm:num->real->real) (p:num)
                            ((real_div:real->real->real)
                             ((real_of_num:num->real)(a2:num))
                            ((real_of_num:num->real)(b2:num))))) [52]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [REAL_OF_NUM_EQ;
  REAL_FIELD
    (parse_term
       "~(b1 = &0) /\\ ~(b2 = &0)\n    ==> a1 / b1 + a2 / b2 = (a1 * b2 + a2 * b1) / (b1 * b2) /\\\n        a1 / b1 - a2 / b2 = (a1 * b2 - a2 * b1) / (b1 * b2)")]),20,19,27,26,31,30,34,33,51;
                        (real_le:real->real->bool)
                        ((real_div:real->real->real)
                         ((real_mul:real->real->real)
                          ((real_of_num:num->real)(a2:num))
                         ((real_of_num:num->real)(b1:num)))
                        ((real_of_num:num->real)(b2:num)))
                        ((real_of_num:num->real)(a1:num))
                        ==> (real_le:real->real->bool)
                            ((qnorm:num->real->real) (p:num)
                            ((real_add:real->real->real)
                             ((real_div:real->real->real)
                              ((real_of_num:num->real)(a1:num))
                             ((real_of_num:num->real)(b1:num)))
                            ((real_div:real->real->real)
                             ((real_of_num:num->real)(a2:num))
                            ((real_of_num:num->real)(b2:num)))))
                            ((real_max:real->real->real)
                             ((qnorm:num->real->real) (p:num)
                             ((real_div:real->real->real)
                              ((real_of_num:num->real)(a1:num))
                             ((real_of_num:num->real)(b1:num))))
                            ((qnorm:num->real->real) (p:num)
                            ((real_div:real->real->real)
                             ((real_of_num:num->real)(a2:num))
                            ((real_of_num:num->real)(b2:num))))) [53]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LE_LDIV_EQ; REAL_OF_NUM_LT; LE_1]),20,19,27,26,31,30,34,33,52;
                        (real_le:real->real->bool)
                        ((real_mul:real->real->real)
                         ((real_div:real->real->real)
                          ((real_of_num:num->real)(a2:num))
                         ((real_of_num:num->real)(b2:num)))
                        ((real_of_num:num->real)(b1:num)))
                        ((real_of_num:num->real)(a1:num))
                        ==> (real_le:real->real->bool)
                            ((qnorm:num->real->real) (p:num)
                            ((real_add:real->real->real)
                             ((real_div:real->real->real)
                              ((real_of_num:num->real)(a1:num))
                             ((real_of_num:num->real)(b1:num)))
                            ((real_div:real->real->real)
                             ((real_of_num:num->real)(a2:num))
                            ((real_of_num:num->real)(b2:num)))))
                            ((real_max:real->real->real)
                             ((qnorm:num->real->real) (p:num)
                             ((real_div:real->real->real)
                              ((real_of_num:num->real)(a1:num))
                             ((real_of_num:num->real)(b1:num))))
                            ((qnorm:num->real->real) (p:num)
                            ((real_div:real->real->real)
                             ((real_of_num:num->real)(a2:num))
                            ((real_of_num:num->real)(b2:num))))) [54]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_ARITH (parse_term "a / b * c:real = (a * c) / b")]),20,19,27,26,31,30,34,33,53;
                        (real_le:real->real->bool)
                        ((real_abs:real->real) (y:real))
                        ((real_abs:real->real) (x:real))
                        ==> (real_le:real->real->bool)
                            ((qnorm:num->real->real) (p:num)
                            ((real_add:real->real->real)
                             ((real_abs:real->real) (x:real))
                            ((real_abs:real->real) (y:real))))
                            ((real_max:real->real->real)
                             ((qnorm:num->real->real) (p:num)
                             ((real_abs:real->real) (x:real)))
                            ((qnorm:num->real->real) (p:num)
                            ((real_abs:real->real) (y:real)))) [55]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LE_RDIV_EQ; REAL_OF_NUM_LT; LE_1]),20,19,27,26,31,30,34,33,54;
                        (real_le:real->real->bool)
                        ((qnorm:num->real->real) (p:num)
                        ((real_add:real->real->real)
                         ((real_abs:real->real) (x:real))
                        ((real_abs:real->real) (y:real))))
                        ((real_max:real->real->real)
                         ((qnorm:num->real->real) (p:num)
                         ((real_abs:real->real) (x:real)))
                        ((qnorm:num->real->real) (p:num)
                        ((real_abs:real->real) (y:real)))) [56]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "abs y <= abs x")),23,20,19,27,26,31,30,34,33,55;
                        (a2:num) * (b1:num) <= (a1:num) * (b2:num)
                        ==> (real_le:real->real->bool)
                            ((qnorm:num->real->real) (p:num)
                            ((real_div:real->real->real)
                             ((real_of_num:num->real)((a1:num) *
                                                      (b2:num) -
                                                      (a2:num) *
                                                      (b1:num)))
                            ((real_of_num:num->real)((b1:num) *
                                                     (b2:num)))))
                            ((real_max:real->real->real)
                             ((qnorm:num->real->real) (p:num)
                             ((real_div:real->real->real)
                              ((real_of_num:num->real)(a1:num))
                             ((real_of_num:num->real)(b1:num))))
                            ((qnorm:num->real->real) (p:num)
                            ((real_div:real->real->real)
                             ((real_of_num:num->real)(a2:num))
                            ((real_of_num:num->real)(b2:num))))) [57]
                        proof
                          assume (a2:num) * (b1:num) <=
                                 (a1:num) * (b2:num) [58];
                          (a1:num) * (b2:num) - (a2:num) * (b1:num) = 0
                          ==> (real_le:real->real->bool)
                              ((real_of_num:num->real)0)
                              ((real_div:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_of_num:num->real)(p:num))
                               ((index:num->num->num) (p:num) (b1:num)))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num) (a1:num)))) \/
                              (real_le:real->real->bool)
                              ((real_of_num:num->real)0)
                              ((real_div:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_of_num:num->real)(p:num))
                               ((index:num->num->num) (p:num) (b2:num)))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num) (a2:num)))) [59]
                          proof
                            assume (a1:num) * (b2:num) -
                                   (a2:num) * (b1:num) =
                                   0 [60];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [REAL_LE_DIV; REAL_POW_LE; REAL_POS]),20,19,27,26,31,30,34,33,58,60;
                          ~((a1:num) * (b2:num) - (a2:num) * (b1:num) =
                            0)
                          ==> (real_le:real->real->bool)
                              ((real_div:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_of_num:num->real)(p:num))
                               ((index:num->num->num) (p:num)
                               ((b1:num) * (b2:num))))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num)
                              ((a1:num) * (b2:num) -
                               (a2:num) * (b1:num)))))
                              ((real_div:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_of_num:num->real)(p:num))
                               ((index:num->num->num) (p:num) (b1:num)))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num) (a1:num)))) \/
                              (real_le:real->real->bool)
                              ((real_div:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_of_num:num->real)(p:num))
                               ((index:num->num->num) (p:num)
                               ((b1:num) * (b2:num))))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num)
                              ((a1:num) * (b2:num) -
                               (a2:num) * (b1:num)))))
                              ((real_div:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_of_num:num->real)(p:num))
                               ((index:num->num->num) (p:num) (b2:num)))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num) (a2:num)))) [61]
                          proof
                            assume ~((a1:num) * (b2:num) -
                                     (a2:num) * (b1:num) =
                                     0) [62];
                            ~((p:num) = 0)
                            ==> (real_le:real->real->bool)
                                ((real_div:real->real->real)
                                 ((real_pow:real->num->real)
                                  ((real_of_num:num->real)(p:num))
                                 ((index:num->num->num) (p:num)
                                 ((b1:num) * (b2:num))))
                                ((real_pow:real->num->real)
                                 ((real_of_num:num->real)(p:num))
                                ((index:num->num->num) (p:num)
                                ((a1:num) * (b2:num) -
                                 (a2:num) * (b1:num)))))
                                ((real_div:real->real->real)
                                 ((real_pow:real->num->real)
                                  ((real_of_num:num->real)(p:num))
                                 ((index:num->num->num) (p:num)
                                 (b1:num)))
                                ((real_pow:real->num->real)
                                 ((real_of_num:num->real)(p:num))
                                ((index:num->num->num) (p:num)
                                (a1:num)))) \/
                                (real_le:real->real->bool)
                                ((real_div:real->real->real)
                                 ((real_pow:real->num->real)
                                  ((real_of_num:num->real)(p:num))
                                 ((index:num->num->num) (p:num)
                                 ((b1:num) * (b2:num))))
                                ((real_pow:real->num->real)
                                 ((real_of_num:num->real)(p:num))
                                ((index:num->num->num) (p:num)
                                ((a1:num) * (b2:num) -
                                 (a2:num) * (b1:num)))))
                                ((real_div:real->real->real)
                                 ((real_pow:real->num->real)
                                  ((real_of_num:num->real)(p:num))
                                 ((index:num->num->num) (p:num)
                                 (b2:num)))
                                ((real_pow:real->num->real)
                                 ((real_of_num:num->real)(p:num))
                                ((index:num->num->num) (p:num)
                                (a2:num)))) [63]
                            proof
                              assume ~((p:num) = 0) [64];
                              (a2:num) * (b1:num) < (a1:num) * (b2:num) [65]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),20,19,27,26,31,30,34,33,58,62,64;
                              (MIN:num->num->num)
                              ((index:num->num->num) (p:num)
                              ((a1:num) * (b2:num)))
                              ((index:num->num->num) (p:num)
                              ((a2:num) * (b1:num))) <=
                              (index:num->num->num) (p:num)
                              ((a1:num) * (b2:num) -
                               (a2:num) * (b1:num)) [66]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC INDEX_SUB_MIN),20,19,27,26,31,30,34,33,58,62,64,65;
                              (MIN:num->num->num)
                              ((index:num->num->num) (p:num)
                              ((b2:num) * (a1:num)))
                              ((index:num->num->num) (p:num)
                              ((b1:num) * (a2:num))) <=
                              (index:num->num->num) (p:num)
                              ((a1:num) * (b2:num) -
                               (a2:num) * (b1:num)) [67]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [MULT_SYM]),20,19,27,26,31,30,34,33,58,62,64,66;
                              (index:num->num->num) (p:num)
                              ((b2:num) * (a1:num)) <=
                              (index:num->num->num) (p:num)
                              ((a1:num) * (b2:num) -
                               (a2:num) * (b1:num)) \/
                              (index:num->num->num) (p:num)
                              ((b1:num) * (a2:num)) <=
                              (index:num->num->num) (p:num)
                              ((a1:num) * (b2:num) -
                               (a2:num) * (b1:num)) [68]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "x <= z \\/ y <= z <=> MIN x y <= z")]),20,19,27,26,31,30,34,33,58,62,64,67;
                              (index:num->num->num) (p:num) (b2:num) +
                              (index:num->num->num) (p:num) (a1:num) <=
                              (index:num->num->num) (p:num)
                              ((a1:num) * (b2:num) -
                               (a2:num) * (b1:num)) \/
                              (index:num->num->num) (p:num) (b1:num) +
                              (index:num->num->num) (p:num) (a2:num) <=
                              (index:num->num->num) (p:num)
                              ((a1:num) * (b2:num) -
                               (a2:num) * (b1:num)) [69]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM INDEX_MUL]),20,19,27,26,31,30,34,33,58,62,64,68;
                              (index:num->num->num) (p:num) (b2:num) +
                              (index:num->num->num) (p:num) (a1:num) <=
                              (index:num->num->num) (p:num)
                              ((a1:num) * (b2:num) -
                               (a2:num) * (b1:num)) \/
                              ((index:num->num->num) (p:num) (b1:num) +
                               (index:num->num->num) (p:num) (b2:num)) +
                              (index:num->num->num) (p:num) (a2:num) <=
                              (index:num->num->num) (p:num) (b2:num) +
                              (index:num->num->num) (p:num)
                              ((a1:num) * (b2:num) -
                               (a2:num) * (b1:num)) [70]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [ARITH_RULE (parse_term "(b1 + b2) + a1:num <= b2 + c <=> b1 + a1 <= c")]),20,19,27,26,31,30,34,33,58,62,64,69;
                              ((index:num->num->num) (p:num) (b1:num) +
                               (index:num->num->num) (p:num) (b2:num)) +
                              (index:num->num->num) (p:num) (a1:num) <=
                              (index:num->num->num) (p:num) (b1:num) +
                              (index:num->num->num) (p:num)
                              ((a1:num) * (b2:num) -
                               (a2:num) * (b1:num)) \/
                              ((index:num->num->num) (p:num) (b1:num) +
                               (index:num->num->num) (p:num) (b2:num)) +
                              (index:num->num->num) (p:num) (a2:num) <=
                              (index:num->num->num) (p:num) (b2:num) +
                              (index:num->num->num) (p:num)
                              ((a1:num) * (b2:num) -
                               (a2:num) * (b1:num)) [71]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [ARITH_RULE (parse_term "(b1 + b2) + a1:num <= b1 + c <=> b2 + a1 <= c")]),20,19,27,26,31,30,34,33,58,62,64,70;
                              (real_le:real->real->bool)
                              ((real_of_num:num->real)1)
                              ((real_of_num:num->real)(p:num)) /\
                              ((index:num->num->num) (p:num)
                               ((b1:num) * (b2:num)) +
                               (index:num->num->num) (p:num) (a1:num) <=
                               (index:num->num->num) (p:num) (b1:num) +
                               (index:num->num->num) (p:num)
                               ((a1:num) * (b2:num) -
                                (a2:num) * (b1:num)) \/
                               (index:num->num->num) (p:num)
                               ((b1:num) * (b2:num)) +
                               (index:num->num->num) (p:num) (a2:num) <=
                               (index:num->num->num) (p:num) (b2:num) +
                               (index:num->num->num) (p:num)
                               ((a1:num) * (b2:num) -
                                (a2:num) * (b1:num))) [72]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_OF_NUM_LE; PRIME_IMP_NZ; LE_1; INDEX_MUL]),20,19,27,26,31,30,34,33,58,62,64,71;
                              (real_le:real->real->bool)
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num)
                               ((b1:num) * (b2:num)) +
                               (index:num->num->num) (p:num) (a1:num)))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num) (b1:num) +
                               (index:num->num->num) (p:num)
                               ((a1:num) * (b2:num) -
                                (a2:num) * (b1:num)))) \/
                              (real_le:real->real->bool)
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num)
                               ((b1:num) * (b2:num)) +
                               (index:num->num->num) (p:num) (a2:num)))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num) (b2:num) +
                               (index:num->num->num) (p:num)
                               ((a1:num) * (b2:num) -
                                (a2:num) * (b1:num)))) [73]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (MESON [REAL_POW_MONO]
     (parse_term
        "&1 <= p /\\ (u <= v \\/ x <= y)\n    ==> p pow u <= p pow v \\/ p pow x <= p pow y"))),20,19,27,26,31,30,34,33,58,62,64,72;
                              (real_le:real->real->bool)
                              ((real_mul:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_of_num:num->real)(p:num))
                               ((index:num->num->num) (p:num)
                               ((b1:num) * (b2:num))))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num) (a1:num))))
                              ((real_mul:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_of_num:num->real)(p:num))
                               ((index:num->num->num) (p:num) (b1:num)))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num)
                              ((a1:num) * (b2:num) -
                               (a2:num) * (b1:num))))) \/
                              (real_le:real->real->bool)
                              ((real_mul:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_of_num:num->real)(p:num))
                               ((index:num->num->num) (p:num)
                               ((b1:num) * (b2:num))))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num) (a2:num))))
                              ((real_mul:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_of_num:num->real)(p:num))
                               ((index:num->num->num) (p:num) (b2:num)))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num)
                              ((a1:num) * (b2:num) -
                               (a2:num) * (b1:num))))) [74]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_POW_ADD]),20,19,27,26,31,30,34,33,58,62,64,73;
                              (real_le:real->real->bool)
                              ((real_div:real->real->real)
                               ((real_mul:real->real->real)
                                ((real_pow:real->num->real)
                                 ((real_of_num:num->real)(p:num))
                                ((index:num->num->num) (p:num)
                                ((b1:num) * (b2:num))))
                               ((real_pow:real->num->real)
                                ((real_of_num:num->real)(p:num))
                               ((index:num->num->num) (p:num) (a1:num))))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num)
                              ((a1:num) * (b2:num) -
                               (a2:num) * (b1:num)))))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num) (b1:num))) \/
                              (real_le:real->real->bool)
                              ((real_div:real->real->real)
                               ((real_mul:real->real->real)
                                ((real_pow:real->num->real)
                                 ((real_of_num:num->real)(p:num))
                                ((index:num->num->num) (p:num)
                                ((b1:num) * (b2:num))))
                               ((real_pow:real->num->real)
                                ((real_of_num:num->real)(p:num))
                               ((index:num->num->num) (p:num) (a2:num))))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num)
                              ((a1:num) * (b2:num) -
                               (a2:num) * (b1:num)))))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num) (b2:num))) [75]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LE_LDIV_EQ; REAL_OF_NUM_LT; LE_1; REAL_POW_LT]),20,19,27,26,31,30,34,33,58,62,64,74;
                              (real_le:real->real->bool)
                              ((real_mul:real->real->real)
                               ((real_div:real->real->real)
                                ((real_pow:real->num->real)
                                 ((real_of_num:num->real)(p:num))
                                ((index:num->num->num) (p:num)
                                ((b1:num) * (b2:num))))
                               ((real_pow:real->num->real)
                                ((real_of_num:num->real)(p:num))
                               ((index:num->num->num) (p:num)
                               ((a1:num) * (b2:num) -
                                (a2:num) * (b1:num)))))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num) (a1:num))))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num) (b1:num))) \/
                              (real_le:real->real->bool)
                              ((real_mul:real->real->real)
                               ((real_div:real->real->real)
                                ((real_pow:real->num->real)
                                 ((real_of_num:num->real)(p:num))
                                ((index:num->num->num) (p:num)
                                ((b1:num) * (b2:num))))
                               ((real_pow:real->num->real)
                                ((real_of_num:num->real)(p:num))
                               ((index:num->num->num) (p:num)
                               ((a1:num) * (b2:num) -
                                (a2:num) * (b1:num)))))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num) (a2:num))))
                              ((real_pow:real->num->real)
                               ((real_of_num:num->real)(p:num))
                              ((index:num->num->num) (p:num) (b2:num))) [76]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_ARITH (parse_term "a / b * c:real = (a * c) / b")]),20,19,27,26,31,30,34,33,58,62,64,75;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LE_RDIV_EQ; REAL_OF_NUM_LT; LE_1; REAL_POW_LT]),20,19,27,26,31,30,34,33,58,62,64,76;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP PRIME_IMP_NZ))),20,19,27,26,31,30,34,33,58,62,63;
                          (real_le:real->real->bool)
                          (if (a1:num) * (b2:num) - (a2:num) * (b1:num) =
                              0
                           then (real_of_num:num->real)0
                           else (real_div:real->real->real)
                                ((real_pow:real->num->real)
                                 ((real_of_num:num->real)(p:num))
                                ((index:num->num->num) (p:num)
                                ((b1:num) * (b2:num))))
                                ((real_pow:real->num->real)
                                 ((real_of_num:num->real)(p:num))
                                ((index:num->num->num) (p:num)
                                ((a1:num) * (b2:num) -
                                 (a2:num) * (b1:num)))))
                          ((real_div:real->real->real)
                           ((real_pow:real->num->real)
                            ((real_of_num:num->real)(p:num))
                           ((index:num->num->num) (p:num) (b1:num)))
                          ((real_pow:real->num->real)
                           ((real_of_num:num->real)(p:num))
                          ((index:num->num->num) (p:num) (a1:num)))) \/
                          (real_le:real->real->bool)
                          (if (a1:num) * (b2:num) - (a2:num) * (b1:num) =
                              0
                           then (real_of_num:num->real)0
                           else (real_div:real->real->real)
                                ((real_pow:real->num->real)
                                 ((real_of_num:num->real)(p:num))
                                ((index:num->num->num) (p:num)
                                ((b1:num) * (b2:num))))
                                ((real_pow:real->num->real)
                                 ((real_of_num:num->real)(p:num))
                                ((index:num->num->num) (p:num)
                                ((a1:num) * (b2:num) -
                                 (a2:num) * (b1:num)))))
                          ((real_div:real->real->real)
                           ((real_pow:real->num->real)
                            ((real_of_num:num->real)(p:num))
                           ((index:num->num->num) (p:num) (b2:num)))
                          ((real_pow:real->num->real)
                           ((real_of_num:num->real)(p:num))
                          ((index:num->num->num) (p:num) (a2:num)))) [77]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (TRY COND_CASES_TAC),20,19,27,26,31,30,34,33,58,59,61;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [qnorm; MULT_EQ_0; REAL_LE_MAX; ADD_EQ_0]),20,19,27,26,31,30,34,33,58,77;
                        (a2:num) * (b1:num) <= (a1:num) * (b2:num)
                        ==> (real_le:real->real->bool)
                            ((qnorm:num->real->real) (p:num)
                            ((real_div:real->real->real)
                             ((real_sub:real->real->real)
                              ((real_of_num:num->real)((a1:num) *
                                                       (b2:num)))
                             ((real_of_num:num->real)((a2:num) *
                                                      (b1:num))))
                            ((real_of_num:num->real)((b1:num) *
                                                     (b2:num)))))
                            ((real_max:real->real->real)
                             ((qnorm:num->real->real) (p:num)
                             ((real_div:real->real->real)
                              ((real_of_num:num->real)(a1:num))
                             ((real_of_num:num->real)(b1:num))))
                            ((qnorm:num->real->real) (p:num)
                            ((real_div:real->real->real)
                             ((real_of_num:num->real)(a2:num))
                            ((real_of_num:num->real)(b2:num))))) [78]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [REAL_OF_NUM_SUB]),20,19,27,26,31,30,34,33,57;
                        (real_le:real->real->bool)
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real)(a2:num))
                        ((real_of_num:num->real)(b1:num)))
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real)(a1:num))
                        ((real_of_num:num->real)(b2:num)))
                        ==> (real_le:real->real->bool)
                            ((qnorm:num->real->real) (p:num)
                            ((real_div:real->real->real)
                             ((real_sub:real->real->real)
                              ((real_mul:real->real->real)
                               ((real_of_num:num->real)(a1:num))
                              ((real_of_num:num->real)(b2:num)))
                             ((real_mul:real->real->real)
                              ((real_of_num:num->real)(a2:num))
                             ((real_of_num:num->real)(b1:num))))
                            ((real_mul:real->real->real)
                             ((real_of_num:num->real)(b1:num))
                            ((real_of_num:num->real)(b2:num)))))
                            ((real_max:real->real->real)
                             ((qnorm:num->real->real) (p:num)
                             ((real_div:real->real->real)
                              ((real_of_num:num->real)(a1:num))
                             ((real_of_num:num->real)(b1:num))))
                            ((qnorm:num->real->real) (p:num)
                            ((real_div:real->real->real)
                             ((real_of_num:num->real)(a2:num))
                            ((real_of_num:num->real)(b2:num))))) [79]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_MUL; REAL_OF_NUM_ADD; REAL_OF_NUM_LE]),20,19,27,26,31,30,34,33,78;
                        (real_le:real->real->bool)
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real)(a2:num))
                        ((real_of_num:num->real)(b1:num)))
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real)(a1:num))
                        ((real_of_num:num->real)(b2:num)))
                        ==> (real_le:real->real->bool)
                            ((qnorm:num->real->real) (p:num)
                            ((real_sub:real->real->real)
                             ((real_div:real->real->real)
                              ((real_of_num:num->real)(a1:num))
                             ((real_of_num:num->real)(b1:num)))
                            ((real_div:real->real->real)
                             ((real_of_num:num->real)(a2:num))
                            ((real_of_num:num->real)(b2:num)))))
                            ((real_max:real->real->real)
                             ((qnorm:num->real->real) (p:num)
                             ((real_div:real->real->real)
                              ((real_of_num:num->real)(a1:num))
                             ((real_of_num:num->real)(b1:num))))
                            ((qnorm:num->real->real) (p:num)
                            ((real_div:real->real->real)
                             ((real_of_num:num->real)(a2:num))
                            ((real_of_num:num->real)(b2:num))))) [80]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [REAL_OF_NUM_EQ;
  REAL_FIELD
    (parse_term
       "~(b1 = &0) /\\ ~(b2 = &0)\n    ==> a1 / b1 + a2 / b2 = (a1 * b2 + a2 * b1) / (b1 * b2) /\\\n        a1 / b1 - a2 / b2 = (a1 * b2 - a2 * b1) / (b1 * b2)")]),20,19,27,26,31,30,34,33,79;
                        (real_le:real->real->bool)
                        ((real_div:real->real->real)
                         ((real_mul:real->real->real)
                          ((real_of_num:num->real)(a2:num))
                         ((real_of_num:num->real)(b1:num)))
                        ((real_of_num:num->real)(b2:num)))
                        ((real_of_num:num->real)(a1:num))
                        ==> (real_le:real->real->bool)
                            ((qnorm:num->real->real) (p:num)
                            ((real_sub:real->real->real)
                             ((real_div:real->real->real)
                              ((real_of_num:num->real)(a1:num))
                             ((real_of_num:num->real)(b1:num)))
                            ((real_div:real->real->real)
                             ((real_of_num:num->real)(a2:num))
                            ((real_of_num:num->real)(b2:num)))))
                            ((real_max:real->real->real)
                             ((qnorm:num->real->real) (p:num)
                             ((real_div:real->real->real)
                              ((real_of_num:num->real)(a1:num))
                             ((real_of_num:num->real)(b1:num))))
                            ((qnorm:num->real->real) (p:num)
                            ((real_div:real->real->real)
                             ((real_of_num:num->real)(a2:num))
                            ((real_of_num:num->real)(b2:num))))) [81]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LE_LDIV_EQ; REAL_OF_NUM_LT; LE_1]),20,19,27,26,31,30,34,33,80;
                        (real_le:real->real->bool)
                        ((real_mul:real->real->real)
                         ((real_div:real->real->real)
                          ((real_of_num:num->real)(a2:num))
                         ((real_of_num:num->real)(b2:num)))
                        ((real_of_num:num->real)(b1:num)))
                        ((real_of_num:num->real)(a1:num))
                        ==> (real_le:real->real->bool)
                            ((qnorm:num->real->real) (p:num)
                            ((real_sub:real->real->real)
                             ((real_div:real->real->real)
                              ((real_of_num:num->real)(a1:num))
                             ((real_of_num:num->real)(b1:num)))
                            ((real_div:real->real->real)
                             ((real_of_num:num->real)(a2:num))
                            ((real_of_num:num->real)(b2:num)))))
                            ((real_max:real->real->real)
                             ((qnorm:num->real->real) (p:num)
                             ((real_div:real->real->real)
                              ((real_of_num:num->real)(a1:num))
                             ((real_of_num:num->real)(b1:num))))
                            ((qnorm:num->real->real) (p:num)
                            ((real_div:real->real->real)
                             ((real_of_num:num->real)(a2:num))
                            ((real_of_num:num->real)(b2:num))))) [82]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_ARITH (parse_term "a / b * c:real = (a * c) / b")]),20,19,27,26,31,30,34,33,81;
                        (real_le:real->real->bool)
                        ((real_abs:real->real) (y:real))
                        ((real_abs:real->real) (x:real))
                        ==> (real_le:real->real->bool)
                            ((qnorm:num->real->real) (p:num)
                            ((real_sub:real->real->real)
                             ((real_abs:real->real) (x:real))
                            ((real_abs:real->real) (y:real))))
                            ((real_max:real->real->real)
                             ((qnorm:num->real->real) (p:num)
                             ((real_abs:real->real) (x:real)))
                            ((qnorm:num->real->real) (p:num)
                            ((real_abs:real->real) (y:real)))) [83]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LE_RDIV_EQ; REAL_OF_NUM_LT; LE_1]),20,19,27,26,31,30,34,33,82;
                        (real_le:real->real->bool)
                        ((qnorm:num->real->real) (p:num)
                        ((real_sub:real->real->real)
                         ((real_abs:real->real) (x:real))
                        ((real_abs:real->real) (y:real))))
                        ((real_max:real->real->real)
                         ((qnorm:num->real->real) (p:num)
                         ((real_abs:real->real) (x:real)))
                        ((qnorm:num->real->real) (p:num)
                        ((real_abs:real->real) (y:real)))) [84]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "abs y <= abs x")),23,20,19,27,26,31,30,34,33,83;
                        (real_le:real->real->bool)
                        ((qnorm:num->real->real) (p:num)
                        ((real_abs:real->real)
                        ((real_add:real->real->real) (x:real) (y:real))))
                        ((real_max:real->real->real)
                         ((qnorm:num->real->real) (p:num)
                         ((real_abs:real->real) (x:real)))
                        ((qnorm:num->real->real) (p:num)
                        ((real_abs:real->real) (y:real)))) [85]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (FIRST_ASSUM
  ((o) (DISJ_CASES_THEN SUBST1_TAC)
     (MATCH_MP
        (REAL_ARITH
           (parse_term
              "abs y <= abs x ==> abs(x + y) = abs x + abs y \\/\n                                   abs(x + y) = abs x - abs y"))))),23,20,19,27,26,31,30,34,33,56,84;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM QNORM_ABS]),23,20,19,27,26,31,30,34,33,85;
                      ~((a2:num) = 0)
                      ==> ~((a1:num) = 0)
                      ==> (real_le:real->real->bool)
                          ((qnorm:num->real->real) (p:num)
                          ((real_add:real->real->real) (x:real)
                          (y:real)))
                          ((real_max:real->real->real)
                           ((qnorm:num->real->real) (p:num) (x:real))
                          ((qnorm:num->real->real) (p:num) (y:real))) [86]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPEAT DISCH_TAC),23,20,19,27,26,31,30,32;
                      ~((real_of_num:num->real)(a2:num) =
                        (real_of_num:num->real)0 \/
                        (real_of_num:num->real)(b2:num) =
                        (real_of_num:num->real)0)
                      ==> ~((real_of_num:num->real)(a1:num) =
                            (real_of_num:num->real)0 \/
                            (real_of_num:num->real)(b1:num) =
                            (real_of_num:num->real)0)
                      ==> (real_le:real->real->bool)
                          ((qnorm:num->real->real) (p:num)
                          ((real_add:real->real->real) (x:real)
                          (y:real)))
                          ((real_max:real->real->real)
                           ((qnorm:num->real->real) (p:num) (x:real))
                          ((qnorm:num->real->real) (p:num) (y:real))) [87]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_OF_NUM_EQ]),23,20,19,27,26,31,30,86;
                      ~((real_abs:real->real) (y:real) =
                        (real_of_num:num->real)0)
                      ==> ~((real_abs:real->real) (x:real) =
                            (real_of_num:num->real)0)
                      ==> (real_le:real->real->bool)
                          ((qnorm:num->real->real) (p:num)
                          ((real_add:real->real->real) (x:real)
                          (y:real)))
                          ((real_max:real->real->real)
                           ((qnorm:num->real->real) (p:num) (x:real))
                          ((qnorm:num->real->real) (p:num) (y:real))) [88]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_DIV_EQ_0]),23,20,19,27,26,31,30,87;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM REAL_ABS_ZERO]),23,20,19,27,26,31,30,88;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),23,20,19,27,26,29;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "a2:num"; parse_term "b2:num"]),23,20,19,27,26,28;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),23,20,19,25;
              !(p':num) (q:num).
                  ~((q:num) = 0) /\
                  (real_abs:real->real) (x:real) =
                  (real_div:real->real->real)
                  ((real_of_num:num->real)(p':num))
                  ((real_of_num:num->real)(q:num))
                  ==> (!(p':num) (q:num).
                           ~((q:num) = 0) /\
                           (real_abs:real->real) (y:real) =
                           (real_div:real->real->real)
                           ((real_of_num:num->real)(p':num))
                           ((real_of_num:num->real)(q:num))
                           ==> ~((y:real) = (real_of_num:num->real)0)
                           ==> ~((x:real) = (real_of_num:num->real)0)
                           ==> (real_le:real->real->bool)
                               ((qnorm:num->real->real) (p:num)
                               ((real_add:real->real->real) (x:real)
                               (y:real)))
                               ((real_max:real->real->real)
                                ((qnorm:num->real->real) (p:num)
                                (x:real))
                               ((qnorm:num->real->real) (p:num)
                               (y:real)))) [89]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "a1:num"; parse_term "b1:num"]),23,20,19,24;
              (rational:real->bool) (x:real)
              ==> (rational:real->bool) (y:real)
              ==> ~((y:real) = (real_of_num:num->real)0)
              ==> ~((x:real) = (real_of_num:num->real)0)
              ==> (real_le:real->real->bool)
                  ((qnorm:num->real->real) (p:num)
                  ((real_add:real->real->real) (x:real) (y:real)))
                  ((real_max:real->real->real)
                   ((qnorm:num->real->real) (p:num) (x:real))
                  ((qnorm:num->real->real) (p:num) (y:real))) [90]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [RATIONAL_ALT; LEFT_IMP_EXISTS_THM]),23,20,19,89;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "~(x = &0)";
  parse_term "~(y = &0)";
  parse_term "rational y";
  parse_term "rational x"]),23,22,21,20,19,18,17,90;
            !(x:real) (y:real).
                (real_le:real->real->bool)
                ((real_abs:real->real) (y:real))
                ((real_abs:real->real) (x:real))
                ==> ~((x:real) = (real_of_num:num->real)0)
                ==> ~((y:real) = (real_of_num:num->real)0)
                ==> (prime:num->bool) (p:num)
                ==> (rational:real->bool)
                    ((real_add:real->real->real) (x:real) (y:real))
                ==> (rational:real->bool) (x:real) /\
                    (rational:real->bool) (y:real)
                ==> (real_le:real->real->bool)
                    ((qnorm:num->real->real) (p:num)
                    ((real_add:real->real->real) (x:real) (y:real)))
                    ((real_max:real->real->real)
                     ((qnorm:num->real->real) (p:num) (x:real))
                    ((qnorm:num->real->real) (p:num) (y:real))) [91]
              by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),16;
            (!(x:real) (y:real).
                 (~((x:real) = (real_of_num:num->real)0)
                  ==> ~((y:real) = (real_of_num:num->real)0)
                  ==> (prime:num->bool) (p:num)
                  ==> (rational:real->bool)
                      ((real_add:real->real->real) (x:real) (y:real))
                  ==> (rational:real->bool) (x:real) /\
                      (rational:real->bool) (y:real)
                  ==> (real_le:real->real->bool)
                      ((qnorm:num->real->real) (p:num)
                      ((real_add:real->real->real) (x:real) (y:real)))
                      ((real_max:real->real->real)
                       ((qnorm:num->real->real) (p:num) (x:real))
                      ((qnorm:num->real->real) (p:num) (y:real))))
                 ==> ~((y:real) = (real_of_num:num->real)0)
                 ==> ~((x:real) = (real_of_num:num->real)0)
                 ==> (prime:num->bool) (p:num)
                 ==> (rational:real->bool)
                     ((real_add:real->real->real) (y:real) (x:real))
                 ==> (rational:real->bool) (y:real) /\
                     (rational:real->bool) (x:real)
                 ==> (real_le:real->real->bool)
                     ((qnorm:num->real->real) (p:num)
                     ((real_add:real->real->real) (y:real) (x:real)))
                     ((real_max:real->real->real)
                      ((qnorm:num->real->real) (p:num) (y:real))
                     ((qnorm:num->real->real) (p:num) (x:real)))) /\
            (!(x:real) (y:real).
                 (real_le:real->real->bool)
                 ((real_abs:real->real) (y:real))
                 ((real_abs:real->real) (x:real))
                 ==> ~((x:real) = (real_of_num:num->real)0)
                 ==> ~((y:real) = (real_of_num:num->real)0)
                 ==> (prime:num->bool) (p:num)
                 ==> (rational:real->bool)
                     ((real_add:real->real->real) (x:real) (y:real))
                 ==> (rational:real->bool) (x:real) /\
                     (rational:real->bool) (y:real)
                 ==> (real_le:real->real->bool)
                     ((qnorm:num->real->real) (p:num)
                     ((real_add:real->real->real) (x:real) (y:real)))
                     ((real_max:real->real->real)
                      ((qnorm:num->real->real) (p:num) (x:real))
                     ((qnorm:num->real->real) (p:num) (y:real)))) [92]
              by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),15,91;
            !(x:real) (y:real).
                ~((x:real) = (real_of_num:num->real)0)
                ==> ~((y:real) = (real_of_num:num->real)0)
                ==> (prime:num->bool) (p:num)
                ==> (rational:real->bool)
                    ((real_add:real->real->real) (x:real) (y:real))
                ==> (rational:real->bool) (x:real) /\
                    (rational:real->bool) (y:real)
                ==> (real_le:real->real->bool)
                    ((qnorm:num->real->real) (p:num)
                    ((real_add:real->real->real) (x:real) (y:real)))
                    ((real_max:real->real->real)
                     ((qnorm:num->real->real) (p:num) (x:real))
                    ((qnorm:num->real->real) (p:num) (y:real))) [93]
              by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (MESON [REAL_LE_TOTAL]
     (parse_term
        "(!x y. P x y ==> P y x) /\\ (!x y. abs y <= abs x ==> P x y)\n    ==> (!x y. P x y)"))),92;
            ~((x:real) = (real_of_num:num->real)0)
            ==> ~((y:real) = (real_of_num:num->real)0)
            ==> (prime:num->bool) (p:num)
            ==> (rational:real->bool)
                ((real_add:real->real->real) (x:real) (y:real))
            ==> (rational:real->bool) (x:real) /\
                (rational:real->bool) (y:real)
            ==> (real_le:real->real->bool)
                ((qnorm:num->real->real) (p:num)
                ((real_add:real->real->real) (x:real) (y:real)))
                ((real_max:real->real->real)
                 ((qnorm:num->real->real) (p:num) (x:real))
                ((qnorm:num->real->real) (p:num) (y:real))) [94] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY (fun t -> SPEC_TAC (t, t))
  [parse_term "y:real"; parse_term "x:real"]),93;
            (rational:real->bool) (x:real) /\
            (rational:real->bool) (y:real)
            ==> (real_le:real->real->bool)
                ((qnorm:num->real->real) (p:num)
                ((real_add:real->real->real) (x:real) (y:real)))
                ((real_max:real->real->real)
                 ((qnorm:num->real->real) (p:num) (x:real))
                ((qnorm:num->real->real) (p:num) (y:real))) [95]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),6,10,12,14,94;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,10,12,14,95;
          ~(rational:real->bool)
           ((real_add:real->real->real) (x:real) (y:real))
          ==> ((rational:real->bool)
               ((real_add:real->real->real) (x:real) (y:real))
               ==> (rational:real->bool) (x:real) /\
                   (rational:real->bool) (y:real))
          ==> (real_le:real->real->bool)
              ((qnorm:num->real->real) (p:num)
              ((real_add:real->real->real) (x:real) (y:real)))
              ((real_max:real->real->real)
               ((qnorm:num->real->real) (p:num) (x:real))
              ((qnorm:num->real->real) (p:num) (y:real))) [96]
          proof
            assume ~(rational:real->bool)
                    ((real_add:real->real->real) (x:real) (y:real)) [97];
            (qnorm:num->real->real) (p:num)
            ((real_add:real->real->real) (x:real) (y:real)) =
            (real_of_num:num->real)0 /\
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            ((qnorm:num->real->real) (p:num) (x:real)) [98]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [QNORM_POS_LE; QNORM_EQ_0]),6,10,12,97;
            (real_le:real->real->bool)
            ((qnorm:num->real->real) (p:num)
            ((real_add:real->real->real) (x:real) (y:real)))
            ((real_max:real->real->real)
             ((qnorm:num->real->real) (p:num) (x:real))
            ((qnorm:num->real->real) (p:num) (y:real))) [99]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "x = &0 /\\ &0 <= y ==> x <= max y z"))),6,10,12,97,98;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,10,12,97,99;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "rational(x + y)")),6,10,12,13,96;
        ~(prime:num->bool) (p:num)
        ==> ((rational:real->bool)
             ((real_add:real->real->real) (x:real) (y:real))
             ==> (rational:real->bool) (x:real) /\
                 (rational:real->bool) (y:real))
        ==> (real_le:real->real->bool)
            ((qnorm:num->real->real) (p:num)
            ((real_add:real->real->real) (x:real) (y:real)))
            ((real_max:real->real->real)
             ((qnorm:num->real->real) (p:num) (x:real))
            ((qnorm:num->real->real) (p:num) (y:real))) [100]
        proof
          assume ~(prime:num->bool) (p:num) [101];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_METIS_TAC [QNORM_EQ_0; REAL_ARITH (parse_term "x <= max x x")]),6,10,101;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "prime p")),6,10,11,100;
    qed
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "y = &0")),6,7,9;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "x = &0")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let QNORM_TRIANGLE = Miz3_inline.prove
 (`!p x y. (rational(x + y) ==> rational x /\ rational y)
           ==> qnorm p (x + y) <= qnorm p x + qnorm p y`,
  ("@binding:Examples/padics.ml:199:4:QNORM_TRIANGLE:0", {miz|forall p x y.
    (rational (x + y) ==> rational x /\ rational y)
    ==> qnorm p (x + y) <= qnorm p x + qnorm p y
proof
  let p be num;
  let x y be real;
  &0 <= qnorm p x /\ &0 <= qnorm p y [sufficient3] by REWRITE_TAC [QNORM_POS_LE];
  max (qnorm p x) (qnorm p y) <= qnorm p x + qnorm p y [sufficient2] by MATCH_MP_TAC
    (REAL_ARITH `&0 <= x /\ &0 <= y ==> max x y <= x + y`), sufficient3;
  qnorm p (x + y) <= max (qnorm p x) (qnorm p y)
  ==> qnorm p (x + y) <= qnorm p x + qnorm p y [sufficient] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] REAL_LE_TRANS), sufficient2;
qed by DISCH_THEN
  ((o) ((o) MP_TAC (SPEC `p:num`)) (MATCH_MP QNORM_ULTRA)), sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* p-adic metric on the rationals. To keep theorems cleaner, we default to   *)
(* p = 2 in the case where p is non-prime.                                   *)
(* ------------------------------------------------------------------------- *)

let qadic_metric = new_definition
  `qadic_metric p =
        metric(rational,(\(x,y). qnorm (if prime p then p else 2) (x - y)))`;;

let QADIC_METRIC = Miz3_inline.prove
 (`(!p. mspace(qadic_metric p) = rational) /\
   (!p x y. mdist(qadic_metric p) (x,y) =
                if prime p then qnorm p (x - y)
                else qnorm 2 (x - y))`,
  ("@binding:Examples/padics.ml:217:4:QADIC_METRIC:0", {miz|(forall p. mspace (qadic_metric p) = rational) /\
(forall p x y.
     mdist (qadic_metric p) (x,y) =
     (if prime p then qnorm p (x - y) else qnorm 2 (x - y)))
proof
  forall p.
      mspace (qadic_metric p) = rational /\
      (forall x y.
           mdist (qadic_metric p) (x,y) =
           (if prime p then qnorm p (x - y) else qnorm 2 (x - y))) [sufficient]
  proof
    let p be num;
    (is_metric_space
     (rational,(\(x,y). qnorm (if prime p then p else 2) (x - y)))
     ==> mspace
         (metric
         (rational,(\(x,y). qnorm (if prime p then p else 2) (x - y)))) =
         rational /\
         mdist
         (metric
         (rational,(\(x,y). qnorm (if prime p then p else 2) (x - y)))) =
         (\(x,y). qnorm (if prime p then p else 2) (x - y)))
    ==> mspace (qadic_metric p) = rational /\
        (forall x y.
             mdist (qadic_metric p) (x,y) =
             (if prime p then qnorm p (x - y) else qnorm 2 (x - y))) [sufficient2]
    proof
      cases;
      suppose prime p [case_hyp];
        forall x y z.
            rational x /\ rational y /\ rational z
            ==> qnorm p (x - z) <= qnorm p (x - y) + qnorm p (y - z) [sufficient8]
        proof
          let x y z be real;
          assume rational x /\ rational y /\ rational z [hyp];
        qed by (SUBST1_TAC (REAL_ARITH `x - z:real = (x - y) + (y - z)`) THEN ASM_SIMP_TAC [QNORM_TRIANGLE; RATIONAL_CLOSED]), case_hyp, hyp;
        (forall x y.
             rational x /\ rational y ==> qnorm p (x - y) = qnorm p (y - x)) /\
        (forall x y z.
             rational x /\ rational y /\ rational z
             ==> qnorm p (x - z) <= qnorm p (x - y) + qnorm p (y - z)) [sufficient7] by thenl_ CONJ_TAC [MESON_TAC [QNORM_ABS; REAL_ABS_SUB]; ALL_TAC], case_hyp, sufficient8;
        (forall x y. x IN rational /\ y IN rational ==> &0 <= qnorm p (x - y)) /\
        (forall x y.
             x IN rational /\ y IN rational
             ==> (qnorm p (x - y) = &0 <=> x = y)) /\
        (forall x y.
             x IN rational /\ y IN rational
             ==> qnorm p (x - y) = qnorm p (y - x)) /\
        (forall x y z.
             x IN rational /\ y IN rational /\ z IN rational
             ==> qnorm p (x - z) <= qnorm p (x - y) + qnorm p (y - z)) [sufficient6] by ASM_SIMP_TAC
          [QNORM_POS_LE; QNORM_EQ_0; RATIONAL_CLOSED; REAL_SUB_0; PRIME_2; IN], case_hyp, sufficient7;
        is_metric_space (rational,(\(x,y). qnorm p (x - y))) [sufficient5] by REWRITE_TAC [is_metric_space], sufficient6;
        (is_metric_space (rational,(\(x,y). qnorm p (x - y)))
         ==> (forall x.
                  mspace (metric (rational,(\(x,y). qnorm p (x - y)))) x <=>
                  rational x) /\
             (forall p1 p2.
                  mdist (metric (rational,(\(x,y). qnorm p (x - y)))) (p1,p2) =
                  qnorm p (p1 - p2)))
        ==> (forall x.
                 mspace (metric (rational,(\(x,y). qnorm p (x - y)))) x <=>
                 rational x) /\
            (forall x y.
                 mdist (metric (rational,(\(x,y). qnorm p (x - y)))) (x,y) =
                 qnorm p (x - y)) [sufficient4] by DISCH_THEN MATCH_MP_TAC, case_hyp, sufficient5;
        (is_metric_space (rational,(\(x,y). qnorm p (x - y)))
         ==> mspace (metric (rational,(\(x,y). qnorm p (x - y)))) = rational /\
             mdist (metric (rational,(\(x,y). qnorm p (x - y)))) =
             (\(x,y). qnorm p (x - y)))
        ==> mspace (metric (rational,(\(x,y). qnorm p (x - y)))) = rational /\
            (forall x y.
                 mdist (metric (rational,(\(x,y). qnorm p (x - y)))) (x,y) =
                 qnorm p (x - y)) [sufficient3] by REWRITE_TAC [FUN_EQ_THM; FORALL_PAIR_THM], sufficient4;
      qed by ASM_REWRITE_TAC [qadic_metric], case_hyp, sufficient3;
      suppose ~prime p [case_hyp2];
        forall x y z.
            rational x /\ rational y /\ rational z
            ==> qnorm 2 (x - z) <= qnorm 2 (x - y) + qnorm 2 (y - z) [sufficient14]
        proof
          let x y z be real;
          assume rational x /\ rational y /\ rational z [hyp2];
        qed by (SUBST1_TAC (REAL_ARITH `x - z:real = (x - y) + (y - z)`) THEN ASM_SIMP_TAC [QNORM_TRIANGLE; RATIONAL_CLOSED]), case_hyp2, hyp2;
        (forall x y.
             rational x /\ rational y ==> qnorm 2 (x - y) = qnorm 2 (y - x)) /\
        (forall x y z.
             rational x /\ rational y /\ rational z
             ==> qnorm 2 (x - z) <= qnorm 2 (x - y) + qnorm 2 (y - z)) [sufficient13] by thenl_ CONJ_TAC [MESON_TAC [QNORM_ABS; REAL_ABS_SUB]; ALL_TAC], case_hyp2, sufficient14;
        (forall x y. x IN rational /\ y IN rational ==> &0 <= qnorm 2 (x - y)) /\
        (forall x y.
             x IN rational /\ y IN rational
             ==> (qnorm 2 (x - y) = &0 <=> x = y)) /\
        (forall x y.
             x IN rational /\ y IN rational
             ==> qnorm 2 (x - y) = qnorm 2 (y - x)) /\
        (forall x y z.
             x IN rational /\ y IN rational /\ z IN rational
             ==> qnorm 2 (x - z) <= qnorm 2 (x - y) + qnorm 2 (y - z)) [sufficient12] by ASM_SIMP_TAC
          [QNORM_POS_LE; QNORM_EQ_0; RATIONAL_CLOSED; REAL_SUB_0; PRIME_2; IN], case_hyp2, sufficient13;
        is_metric_space (rational,(\(x,y). qnorm 2 (x - y))) [sufficient11] by REWRITE_TAC [is_metric_space], sufficient12;
        (is_metric_space (rational,(\(x,y). qnorm 2 (x - y)))
         ==> (forall x.
                  mspace (metric (rational,(\(x,y). qnorm 2 (x - y)))) x <=>
                  rational x) /\
             (forall p1 p2.
                  mdist (metric (rational,(\(x,y). qnorm 2 (x - y)))) (p1,p2) =
                  qnorm 2 (p1 - p2)))
        ==> (forall x.
                 mspace (metric (rational,(\(x,y). qnorm 2 (x - y)))) x <=>
                 rational x) /\
            (forall x y.
                 mdist (metric (rational,(\(x,y). qnorm 2 (x - y)))) (x,y) =
                 qnorm 2 (x - y)) [sufficient10] by DISCH_THEN MATCH_MP_TAC, case_hyp2, sufficient11;
        (is_metric_space (rational,(\(x,y). qnorm 2 (x - y)))
         ==> mspace (metric (rational,(\(x,y). qnorm 2 (x - y)))) = rational /\
             mdist (metric (rational,(\(x,y). qnorm 2 (x - y)))) =
             (\(x,y). qnorm 2 (x - y)))
        ==> mspace (metric (rational,(\(x,y). qnorm 2 (x - y)))) = rational /\
            (forall x y.
                 mdist (metric (rational,(\(x,y). qnorm 2 (x - y)))) (x,y) =
                 qnorm 2 (x - y)) [sufficient9] by REWRITE_TAC [FUN_EQ_THM; FORALL_PAIR_THM], sufficient10;
      qed by ASM_REWRITE_TAC [qadic_metric], case_hyp2, sufficient9;
    end;
  qed by MP_TAC
    (ISPECL
       [`rational`;
       `\(x,y). qnorm (if prime p then p else 2) (x - y)`] METRIC), sufficient2;
qed by REWRITE_TAC [AND_FORALL_THM], sufficient;
|miz}));;

let QADIC_ULTRAMETRIC = Miz3_inline.prove
 (`!p x y z.
        x IN mspace(qadic_metric p) /\
        y IN mspace(qadic_metric p) /\
        z IN mspace(qadic_metric p)
        ==> mdist(qadic_metric p) (x,z) <=
            max (mdist(qadic_metric p) (x,y)) (mdist(qadic_metric p) (y,z))`,
  ("@binding:Examples/padics.ml:235:4:QADIC_ULTRAMETRIC:0", {miz|!p x y z. (x IN mspace (qadic_metric p) /\
y IN mspace (qadic_metric p) /\
z IN mspace (qadic_metric p)
==> mdist (qadic_metric p) (x,z) <=
    max (mdist (qadic_metric p) (x,y)) (mdist (qadic_metric p) (y,z)))
proof
  let p be num;
  cases;
  suppose prime p [case_hyp];
    forall x y z.
        rational x /\ rational y /\ rational z
        ==> qnorm p (x - z) <= max (qnorm p (x - y)) (qnorm p (y - z)) [sufficient2]
    proof
      let x y z be real;
      assume rational x /\ rational y /\ rational z [hyp];
    qed by (SUBST1_TAC (REAL_ARITH `x - z:real = (x - y) + (y - z)`) THEN ASM_SIMP_TAC [QNORM_ULTRA; RATIONAL_CLOSED]), case_hyp, hyp;
    forall x y z.
        x IN rational /\ y IN rational /\ z IN rational
        ==> qnorm p (x - z) <= max (qnorm p (x - y)) (qnorm p (y - z)) [sufficient] by REWRITE_TAC [IN], sufficient2;
  qed by ASM_REWRITE_TAC [QADIC_METRIC], case_hyp, sufficient;
  suppose ~prime p [case_hyp2];
    forall x y z.
        rational x /\ rational y /\ rational z
        ==> qnorm 2 (x - z) <= max (qnorm 2 (x - y)) (qnorm 2 (y - z)) [sufficient4]
    proof
      let x y z be real;
      assume rational x /\ rational y /\ rational z [hyp2];
    qed by (SUBST1_TAC (REAL_ARITH `x - z:real = (x - y) + (y - z)`) THEN ASM_SIMP_TAC [QNORM_ULTRA; RATIONAL_CLOSED]), case_hyp2, hyp2;
    forall x y z.
        x IN rational /\ y IN rational /\ z IN rational
        ==> qnorm 2 (x - z) <= max (qnorm 2 (x - y)) (qnorm 2 (y - z)) [sufficient3] by REWRITE_TAC [IN], sufficient4;
  qed by ASM_REWRITE_TAC [QADIC_METRIC], case_hyp2, sufficient3;
end;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Actual padics; make them a whole type ":padic", overlaying the versions   *)
(* for different p's with the same embedding of the rationals (using some    *)
(* arbitrary countably infinite subset that's the same for each value of p). *)
(* ------------------------------------------------------------------------- *)

let padic_tybij =
  let th = Miz3_inline.prove(`?x:real. T`,("@binding:Examples/padics.ml:255:11:__miz3_local_12528:0", {miz|exists (x :real). true by REWRITE_TAC [];
|miz})) in
  REWRITE_RULE[] (new_type_definition "padic" ("mk_padic","dest_padic") th);;

let CARD_EQ_PADIC = Miz3_inline.prove
 (`(:padic) =_c (:real)`,
  ("@binding:Examples/padics.ml:258:4:CARD_EQ_PADIC:0", {miz|(:padic) =_c (:real)
proof
  (((?) :((padic->real)->bool)->bool)
   (\(f :padic->real).
    (((?) :((real->padic)->bool)->bool)
     (\(g :real->padic).
      ((((/\) :bool->bool->bool)
        (((!) :(padic->bool)->bool)
         (\(x :padic).
          ((((=) :padic->padic->bool)
            ((g :real->padic) ((f :padic->real) (x :padic)))) (x :padic)))))
       (((!) :(real->bool)->bool)
        (\(y :real).
         ((((=) :real->real->bool)
           ((f :padic->real) ((g :real->padic) (y :real)))) (y :real))))))))) [sufficient] by (MAP_EVERY EXISTS_TAC [`dest_padic`; `mk_padic`] THEN MESON_TAC [padic_tybij]);
qed by REWRITE_TAC [EQ_C_BIJECTIONS; IN_UNIV], sufficient;
|miz}));;

let prational =
  let th = Miz3_inline.prove
   (`?s:padic->bool. s =_c (:num)`,
    ("@binding:Examples/padics.ml:265:11:__miz3_local_12852:0", {miz|exists (s :padic->bool). (s :padic->bool) =_c (:num)
proof
  (:real) =_c (:padic) [sufficient4] by (ONCE_REWRITE_TAC [CARD_EQ_SYM] THEN MATCH_ACCEPT_TAC CARD_EQ_PADIC);
  (:real) <=_c (:padic) [sufficient3] by MATCH_MP_TAC CARD_EQ_IMP_LE, sufficient4;
  (:num) <=_c (:real) /\ (:real) <=_c (:padic) [sufficient2] by SIMP_TAC [CARD_LT_NUM_REAL; CARD_LT_IMP_LE], sufficient3;
  (:num) <=_c (:padic) [sufficient] by TRANS_TAC CARD_LE_TRANS `(:real)`, sufficient2;
qed by REWRITE_TAC [CARD_LE_EQ_SUBSET_UNIV], sufficient;
|miz})) in
  new_specification ["prational"] th;;

let padic_of_rational,rational_of_padic =
  let th = Miz3_inline.prove
   (`prational =_c rational`,
    ("@binding:Examples/padics.ml:276:11:__miz3_local_13242:0", {miz|prational =_c rational by (TRANS_TAC CARD_EQ_TRANS `(:num)` THEN MESON_TAC [CARD_EQ_RATIONAL; CARD_EQ_SYM; prational]);
|miz})) in
  CONJ_PAIR(new_specification ["rational_of_padic"; "padic_of_rational"]
   (REWRITE_RULE[EQ_C_BIJECTIONS; IN_UNIV] th));;

let IMAGE_PADIC_OF_RATIONAL_RATIONAL = Miz3_inline.prove
 (`IMAGE padic_of_rational rational = prational`,
  ("@binding:Examples/padics.ml:283:4:IMAGE_PADIC_OF_RATIONAL_RATIONAL:0", {miz|IMAGE padic_of_rational rational = prational
proof
  (forall x.
       x IN prational
       ==> rational_of_padic x IN rational /\
           padic_of_rational (rational_of_padic x) = x)
  ==> IMAGE padic_of_rational rational = prational [sufficient] by (MP_TAC rational_of_padic THEN SET_TAC []);
qed by MP_TAC padic_of_rational, sufficient;
|miz}));;

let padic_metric =
  let PADICS_EXIST = Miz3_inline.prove
   (`!p. ?(m:padic metric).
          mcomplete m /\
          mspace m = (:padic) /\
          mtopology m closure_of prational = (:padic) /\
          mtopology m derived_set_of prational = (:padic) /\
          !x y. rational x /\ rational y
                ==> mdist m (padic_of_rational x,padic_of_rational y) =
                    qnorm (if prime p then p else 2) (x - y)`,
    ("@binding:Examples/padics.ml:288:21:__miz3_local_13715:0", {miz|!p.
    ?m.
        mcomplete m /\
        mspace m = (:padic) /\
        mtopology m closure_of prational = (:padic) /\
        mtopology m derived_set_of prational = (:padic) /\
        (!x y.
             rational x /\ rational y
             ==> mdist m (padic_of_rational x,padic_of_rational y) =
                 qnorm (if prime p then p else 2) (real_sub x y)) [1]
proof
  let p be num;
  !s f.
      s SUBSET mspace (funspace rational real_euclidean_metric) /\
      mcomplete (submetric (funspace rational real_euclidean_metric) s) /\
      IMAGE f rational SUBSET s /\
      mtopology (funspace rational real_euclidean_metric) closure_of
      IMAGE f rational =
      s /\
      (!x y.
           x IN rational /\ y IN rational
           ==> mdist (funspace rational real_euclidean_metric)
               (f x,f y) =
               (if prime p
                then qnorm p (real_sub x y)
                else qnorm 2 (real_sub x y)))
      ==> (?m.
               mcomplete m /\
               mspace m = (:padic) /\
               mtopology m closure_of prational = (:padic) /\
               mtopology m derived_set_of prational = (:padic) /\
               (!x y.
                    rational x /\ rational y
                    ==> mdist m
                        (padic_of_rational x,padic_of_rational y) =
                        qnorm (if prime p then p else 2) (real_sub x y))) [2]
  proof
    let s be (real->real)->bool;
    let f be real->real->real;
    !m.
    funspace rational real_euclidean_metric = m
    ==> s SUBSET mspace m /\
    mcomplete (submetric m s) /\
    IMAGE f rational SUBSET s /\
    mtopology m closure_of IMAGE f rational = s /\
    (!x y.
       x IN rational /\ y IN rational
       ==> mdist m (f x,f y) =
           (if prime p
            then qnorm p (real_sub x y)
            else qnorm 2 (real_sub x y)))
    ==> (?m.
       mcomplete m /\
       mspace m = (:padic) /\
       mtopology m closure_of prational = (:padic) /\
       mtopology m derived_set_of prational = (:padic) /\
       (!x y.
            rational x /\ rational y
            ==> mdist m (padic_of_rational x,padic_of_rational y) =
                qnorm (if prime p then p else 2) (real_sub x y))) [3]
    proof
      let m be (real->real)metric;
      assume funspace rational real_euclidean_metric = m [4];
      (!x y.
           x IN rational /\ y IN rational
           ==> mdist m (f x,f y) =
               (if prime p
                then qnorm p (real_sub x y)
                else qnorm 2 (real_sub x y)))
      ==> mtopology m closure_of IMAGE f rational = s
      ==> IMAGE f rational SUBSET s
      ==> mcomplete (submetric m s)
      ==> s SUBSET mspace m
      ==> (?m.
               mcomplete m /\
               mspace m = (:padic) /\
               mtopology m closure_of prational = (:padic) /\
               mtopology m derived_set_of prational = (:padic) /\
               (!x y.
                    rational x /\ rational y
                    ==> mdist m
                        (padic_of_rational x,padic_of_rational y) =
                        qnorm (if prime p then p else 2) (real_sub x y))) [5]
      proof
        assume !x y.
                   x IN rational /\ y IN rational
                   ==> mdist m (f x,f y) =
                       (if prime p
                        then qnorm p (real_sub x y)
                        else qnorm 2 (real_sub x y)) [6];
        assume mtopology m closure_of IMAGE f rational = s [7];
        assume IMAGE f rational SUBSET s [8];
        assume mcomplete (submetric m s) [9];
        assume s SUBSET mspace m [10];
        mcomplete (submetric m (s INTER (s INTER mspace m) INTER s)) [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [SET_RULE (parse_term "s SUBSET m ==> s INTER (s INTER m) INTER s = s")]),4,10,9,8,7,6;
        mcomplete
        (submetric (submetric m s) (mspace (submetric m s) INTER s)) /\
        mspace (submetric m s) INTER s SUBSET mspace (submetric m s) [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INTER_SUBSET; SUBMETRIC; SUBMETRIC_SUBMETRIC]),4,10,9,8,7,6,11;
        closed_in (mtopology (submetric m s))
        (mspace (submetric m s) INTER s) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MCOMPLETE_IMP_CLOSED_IN),4,10,9,8,7,6,12;
        mtopology (submetric m s) derived_set_of s SUBSET s [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [DERIVED_SET_SUBSET_GEN; TOPSPACE_MTOPOLOGY]),4,10,9,8,7,6,13;
        mtopology (submetric m s) derived_set_of IMAGE f rational SUBSET
        mtopology (submetric m s) derived_set_of s /\
        mtopology (submetric m s) derived_set_of s SUBSET s [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [DERIVED_SET_OF_MONO]),4,10,9,8,7,6,14;
        mtopology (submetric m s) derived_set_of IMAGE f rational SUBSET
        s [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (TRANS_TAC SUBSET_TRANS
  (parse_term "mtopology (submetric m s) derived_set_of s:(real->real)->bool")),4,10,9,8,7,6,15;
        s SUBSET
        s INTER mtopology m closure_of (s INTER IMAGE f rational) [17]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [SET_RULE (parse_term "t SUBSET s ==> s INTER t = t"); SUBSET_REFL]),4,10,9,8,7,6;
        s SUBSET mtopology (submetric m s) closure_of IMAGE f rational [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MTOPOLOGY_SUBMETRIC; CLOSURE_OF_SUBTOPOLOGY]),4,10,9,8,7,6,17;
        !x.
            x IN rational
            ==> f x IN s INTER mspace m /\
                (!r.
                     real_lt (real_of_num 0) r
                     ==> (?x'.
                              x' IN rational /\
                              ~(f x' = f x) /\
                              f x IN s INTER mspace m /\
                              f x' IN s INTER mspace m /\
                              real_lt (mdist m (f x,f x')) r)) [19]
        proof
          let x be real;
          x IN rational
          ==> f x IN s INTER mspace m /\
              (!r.
                   real_lt (real_of_num 0) r
                   ==> (?x'.
                            x' IN rational /\
                            ~(f x' = f x) /\
                            f x IN s INTER mspace m /\
                            f x' IN s INTER mspace m /\
                            real_lt (mdist m (f x,f x')) r)) [20]
          proof
            assume x IN rational [21];
            f x IN s INTER mspace m [22]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,10,9,8,7,6,21;
            !r.
                real_lt (real_of_num 0) r
                ==> (?x'.
                         x' IN rational /\
                         ~(f x' = f x) /\
                         f x IN s INTER mspace m /\
                         f x' IN s INTER mspace m /\
                         real_lt (mdist m (f x,f x')) r) [23]
            proof
              let r be real;
              real_lt (real_of_num 0) r
              ==> (?x'.
                       x' IN rational /\
                       ~(f x' = f x) /\
                       f x IN s INTER mspace m /\
                       f x' IN s INTER mspace m /\
                       real_lt (mdist m (f x,f x')) r) [24]
              proof
                assume real_lt (real_of_num 0) r [25];
                real_lt (real_of_num 0) r
                ==> rational x
                ==> (!x y.
                         rational x /\ rational y
                         ==> mdist m (f x,f y) =
                             (if prime p
                              then qnorm p (real_sub x y)
                              else qnorm 2 (real_sub x y)))
                ==> (?x'.
                         x' IN rational /\
                         ~(f x' = f x) /\
                         f x IN s INTER mspace m /\
                         f x' IN s INTER mspace m /\
                         real_lt (mdist m (f x,f x')) r) [26]
                proof
                  assume real_lt (real_of_num 0) r [27];
                  assume rational x [28];
                  assume !x y.
                             rational x /\ rational y
                             ==> mdist m (f x,f y) =
                                 (if prime p
                                  then qnorm p (real_sub x y)
                                  else qnorm 2 (real_sub x y)) [29];
                  real_lt (real_of_num 0) r
                  ==> rational x
                  ==> (!x y.
                           rational x /\ rational y
                           ==> mdist m (f x,f y) =
                               qnorm (if prime p then p else 2)
                               (real_sub x y))
                  ==> (?x'.
                           rational x' /\
                           ~(f x' = f x) /\
                           (s INTER mspace m) (f x) /\
                           (s INTER mspace m) (f x') /\
                           real_lt (mdist m (f x,f x')) r) [30]
                  proof
                    assume real_lt (real_of_num 0) r [31];
                    assume rational x [32];
                    assume !x y.
                               rational x /\ rational y
                               ==> mdist m (f x,f y) =
                                   qnorm (if prime p then p else 2)
                                   (real_sub x y) [33];
                    !p'.
                        (if prime p then p else 2) = p'
                        ==> real_lt (real_of_num 0) r
                        ==> rational x
                        ==> (!x y.
                                 rational x /\ rational y
                                 ==> mdist m (f x,f y) =
                                     qnorm p' (real_sub x y))
                        ==> (?x'.
                                 rational x' /\
                                 ~(f x' = f x) /\
                                 (s INTER mspace m) (f x) /\
                                 (s INTER mspace m) (f x') /\
                                 real_lt (mdist m (f x,f x')) r) [34]
                    proof
                      let p' be num;
                      assume (if prime p then p else 2) = p' [35];
                      assume real_lt (real_of_num 0) r [36];
                      assume rational x [37];
                      assume !x y.
                                 rational x /\ rational y
                                 ==> mdist m (f x,f y) =
                                     qnorm p' (real_sub x y) [38];
                      prime p' /\ 2 <= p' [39]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_2; PRIME_GE_2]),4,10,9,8,7,38,37,36,35;
                      2 <= p'
                      ==> prime p'
                      ==> (?x'.
                               rational x' /\
                               ~(f x' = f x) /\
                               (s INTER mspace m) (f x) /\
                               (s INTER mspace m) (f x') /\
                               real_lt (mdist m (f x,f x')) r) [40]
                      proof
                        assume 2 <= p' [41];
                        assume prime p' [42];
                        1 < p' [43]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),4,10,9,8,7,38,37,36,35,42,41;
                        real_lt (real_of_num 1) (real_of_num p') [44]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_LT]),4,10,9,8,7,38,37,36,35,42,41,43;
                        real_lt (real_inv (real_of_num p'))
                        (real_of_num 1) [45]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_INV_LT_1),4,10,9,8,7,38,37,36,35,42,41,44;
                        !n.
                            real_lt
                            (real_pow (real_inv (real_of_num p')) n)
                            r
                            ==> (?x'.
                                     rational x' /\
                                     ~(f x' = f x) /\
                                     (s INTER mspace m) (f x) /\
                                     (s INTER mspace m) (f x') /\
                                     real_lt (mdist m (f x,f x')) r) [46]
                        proof
                          let n be num;
                          assume real_lt
                                 (real_pow (real_inv (real_of_num p'))
                                 n)
                                 r [47];
                          !y.
                              real_add x (real_pow (real_of_num p') n) =
                              y
                              ==> (?x'.
                                       rational x' /\
                                       ~(f x' = f x) /\
                                       (s INTER mspace m) (f x) /\
                                       (s INTER mspace m) (f x') /\
                                       real_lt (mdist m (f x,f x')) r) [48]
                          proof
                            let y be real;
                            assume real_add x
                                   (real_pow (real_of_num p') n) =
                                   y [49];
                            rational y [50]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RATIONAL_CLOSED]),4,10,9,8,7,38,37,36,35,42,41,47,49;
                            rational y
                            ==> ~(f y = f x) /\
                                (s INTER mspace m) (f x) /\
                                (s INTER mspace m) (f y) /\
                                real_lt (mdist m (f x,f y)) r [51]
                            proof
                              assume rational y [52];
                              (f x IN s /\ f x IN mspace m) /\
                              f y IN s /\
                              f y IN mspace m [53]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,10,9,8,7,38,37,36,35,42,41,47,49,52;
                              f y IN mspace m
                              ==> f y IN s
                              ==> f x IN mspace m
                              ==> f x IN s
                              ==> ~(f y = f x) /\
                                  real_lt (mdist m (f x,f y)) r [54]
                              proof
                                assume f y IN mspace m [55];
                                assume f y IN s [56];
                                assume f x IN mspace m [57];
                                assume f x IN s [58];
                                ~(p' = 0 /\ ~(n = 0)) [59]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [PRIME_IMP_NZ]),4,10,9,8,7,38,37,36,35,42,41,47,49,52,58,57,56,55;
                                ~(real_pow (real_inv (real_of_num p'))
                                  n =
                                  (real_of_num 0)) [60]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_POW_EQ_0; REAL_INV_EQ_0; REAL_OF_NUM_EQ]),4,10,9,8,7,38,37,36,35,42,41,47,49,52,58,57,56,55,59;
                                ~(real_inv (real_of_num (p' EXP n)) =
                                  (real_of_num 0)) /\
                                real_lt
                                (real_inv (real_of_num (p' EXP n)))
                                r [61]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM REAL_OF_NUM_POW; REAL_INV_POW]),4,10,9,8,7,38,37,36,35,42,41,47,49,52,58,57,56,55,60;
                                ~(real_div (real_of_num 1)
                                  (real_of_num (p' EXP (n * 1))) =
                                  (real_of_num 0)) /\
                                real_lt
                                (real_div (real_of_num 1)
                                (real_of_num (p' EXP (n * 1))))
                                r [62]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_div; MULT_CLAUSES; REAL_MUL_LID]),4,10,9,8,7,38,37,36,35,42,41,47,49,52,58,57,56,55,61;
                                ~(real_div (real_of_num 1)
                                  (real_of_num (p' EXP
                                                (n *
                                                 (if p' <= 1
                                                  then 0
                                                  else 1)))) =
                                  (real_of_num 0)) /\
                                real_lt
                                (real_div (real_of_num 1)
                                (real_of_num (p' EXP
                                              (n *
                                               (if p' <= 1
                                                then 0
                                                else 1)))))
                                r [63]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ARITH_RULE (parse_term "p <= 1 <=> ~(2 <= p)")]),4,10,9,8,7,38,37,36,35,42,41,47,49,52,58,57,56,55,62;
                                ~(real_div
                                  (real_of_num (p' EXP index p' 1))
                                  (real_of_num (p' EXP
                                                index p' (p' EXP n))) =
                                  (real_of_num 0)) /\
                                real_lt
                                (real_div
                                 (real_of_num (p' EXP index p' 1))
                                (real_of_num (p' EXP
                                              index p' (p' EXP n))))
                                r [64]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [INDEX_1; INDEX_EXP; INDEX_REFL; EXP]),4,10,9,8,7,38,37,36,35,42,41,47,49,52,58,57,56,55,63;
                                ~((if p' EXP n = 0
                                   then (real_of_num 0)
                                   else real_div
                                        (real_of_num (p' EXP index p' 1))
                                        (real_of_num (p' EXP
                                                      index p'
                                                      (p' EXP n)))) =
                                  (real_of_num 0)) /\
                                real_lt
                                (if p' EXP n = 0
                                 then (real_of_num 0)
                                 else real_div
                                      (real_of_num (p' EXP index p' 1))
                                      (real_of_num (p' EXP
                                                    index p' (p' EXP n))))
                                r [65]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [EXP_EQ_0; PRIME_IMP_NZ]),4,10,9,8,7,38,37,36,35,42,41,47,49,52,58,57,56,55,64;
                                ~((if p' EXP n = 0 \/ 1 = 0
                                   then (real_of_num 0)
                                   else real_div
                                        (real_of_num (p' EXP index p' 1))
                                        (real_of_num (p' EXP
                                                      index p'
                                                      (p' EXP n)))) =
                                  (real_of_num 0)) /\
                                real_lt
                                (if p' EXP n = 0 \/ 1 = 0
                                 then (real_of_num 0)
                                 else real_div
                                      (real_of_num (p' EXP index p' 1))
                                      (real_of_num (p' EXP
                                                    index p' (p' EXP n))))
                                r [66]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC NUM_REDUCE_CONV),4,10,9,8,7,38,37,36,35,42,41,47,49,52,58,57,56,55,65;
                                ~(qnorm p'
                                  (real_abs
                                  (real_div
                                   (real_pow (real_of_num p') n)
                                  (real_of_num 1))) =
                                  (real_of_num 0)) /\
                                real_lt
                                (qnorm p'
                                (real_abs
                                (real_div (real_pow (real_of_num p') n)
                                (real_of_num 1))))
                                r [67]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [QNORM_ABS; qnorm; REAL_OF_NUM_POW]),4,10,9,8,7,38,37,36,35,42,41,47,49,52,58,57,56,55,66;
                                ~(qnorm p'
                                  (real_abs
                                  (real_pow (real_of_num p') n)) =
                                  (real_of_num 0)) /\
                                real_lt
                                (qnorm p'
                                (real_abs
                                (real_pow (real_of_num p') n)))
                                r [68]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_ARITH (parse_term "abs x = abs(x / &1)")]),4,10,9,8,7,38,37,36,35,42,41,47,49,52,58,57,56,55,67;
                                ~(qnorm p'
                                  (real_abs
                                  (real_pow (real_of_num p') n)) =
                                  (real_of_num 0)) /\
                                real_lt
                                (qnorm p'
                                (real_abs
                                (real_sub x
                                (real_add x
                                (real_pow (real_of_num p') n)))))
                                r [69]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "abs(x - (x + y)) = abs y")]),4,10,9,8,7,38,37,36,35,42,41,47,49,52,58,57,56,55,68;
                                ~(qnorm p'
                                  (real_pow (real_of_num p') n) =
                                  (real_of_num 0)) /\
                                real_lt
                                (qnorm p'
                                (real_sub x
                                (real_add x
                                (real_pow (real_of_num p') n))))
                                r [70]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM QNORM_ABS]),4,10,9,8,7,38,37,36,35,42,41,47,49,52,58,57,56,55,69;
                                ~(qnorm p'
                                  (real_sub
                                   (real_add x
                                   (real_pow (real_of_num p') n))
                                  x) =
                                  (real_of_num 0)) /\
                                real_lt
                                (qnorm p'
                                (real_sub x
                                (real_add x
                                (real_pow (real_of_num p') n))))
                                r [71]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ADD_SUB]),4,10,9,8,7,38,37,36,35,42,41,47,49,52,58,57,56,55,70;
                                ~(qnorm p' (real_sub y x) =
                                  (real_of_num 0)) /\
                                real_lt (qnorm p' (real_sub x y)) r [72]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "y"),4,10,9,8,7,38,37,36,35,42,41,47,49,52,58,57,56,55,71;
                                (!x y.
                                     x IN mspace m /\ y IN mspace m
                                     ==> (x = y) =
                                         mdist m (x,y) =
                                         (real_of_num 0))
                                ==> ~(qnorm p' (real_sub y x) =
                                      (real_of_num 0)) /\
                                    real_lt (qnorm p' (real_sub x y)) r [73]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),4,10,9,8,7,38,37,36,35,42,41,47,49,52,58,57,56,55,72;
                                (!x y.
                                     x IN mspace m /\ y IN mspace m
                                     ==> (x = y) =
                                         mdist m (x,y) =
                                         (real_of_num 0))
                                ==> ~(f y = f x) /\
                                    real_lt (mdist m (f x,f y)) r [74]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),4,10,9,8,7,38,37,36,35,42,41,47,49,52,58,57,56,55,73;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (ISPEC (parse_term "m:(real->real)metric") (GSYM MDIST_0))),4,10,9,8,7,38,37,36,35,42,41,47,49,52,58,57,56,55,74;
                              (f x IN s /\ f x IN mspace m) /\
                              f y IN s /\
                              f y IN mspace m
                              ==> ~(f y = f x) /\
                                  real_lt (mdist m (f x,f y)) r [75]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,10,9,8,7,38,37,36,35,42,41,47,49,52,54;
                              ((f x IN s /\ f x IN mspace m) /\
                               f y IN s /\
                               f y IN mspace m) /\
                              ((f x IN s /\ f x IN mspace m) /\
                               f y IN s /\
                               f y IN mspace m
                               ==> ~(f y = f x) /\
                                   real_lt (mdist m (f x,f y)) r) [76]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,10,9,8,7,38,37,36,35,42,41,47,49,52,53,75;
                              ~(f y = f x) /\
                              (f x IN s /\ f x IN mspace m) /\
                              (f y IN s /\ f y IN mspace m) /\
                              real_lt (mdist m (f x,f y)) r [77]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [TAUT
     (parse_term
        "p /\\ q /\\ r /\\ s <=> (q /\\ r) /\\ (q /\\ r ==> p /\\ s)")]),4,10,9,8,7,38,37,36,35,42,41,47,49,52,76;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INTER; IN_ELIM_THM]),4,10,9,8,7,38,37,36,35,42,41,47,49,52,77;
                            rational y /\
                            (rational y
                             ==> ~(f y = f x) /\
                                 (s INTER mspace m) (f x) /\
                                 (s INTER mspace m) (f y) /\
                                 real_lt (mdist m (f x,f y)) r) [78]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,10,9,8,7,38,37,36,35,42,41,47,49,50,51;
                            rational y /\
                            ~(f y = f x) /\
                            (s INTER mspace m) (f x) /\
                            (s INTER mspace m) (f y) /\
                            real_lt (mdist m (f x,f y)) r [79]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "p /\\ (p ==> q) ==> p /\\ q"))),4,10,9,8,7,38,37,36,35,42,41,47,49,78;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "y:real")),4,10,9,8,7,38,37,36,35,42,41,47,49,79;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "y = x + &p' pow n")),4,10,9,8,7,38,37,36,35,42,41,47,48;
                        (?n.
                             real_lt
                             (real_pow (real_inv (real_of_num p')) n)
                             r)
                        ==> (?x'.
                                 rational x' /\
                                 ~(f x' = f x) /\
                                 (s INTER mspace m) (f x) /\
                                 (s INTER mspace m) (f x') /\
                                 real_lt (mdist m (f x,f x')) r) [80]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "n:num"))),4,10,9,8,7,38,37,36,35,42,41,46;
                        (real_lt (real_inv (real_of_num p'))
                         (real_of_num 1)
                         ==> (?n.
                                  real_lt
                                  (real_pow (real_inv (real_of_num p'))
                                  n)
                                  r))
                        ==> (?x'.
                                 rational x' /\
                                 ~(f x' = f x) /\
                                 (s INTER mspace m) (f x) /\
                                 (s INTER mspace m) (f x') /\
                                 real_lt (mdist m (f x,f x')) r) [81]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,10,9,8,7,38,37,36,35,42,41,45,80;
                        (real_lt (real_of_num 0) r /\
                         real_lt (real_inv (real_of_num p'))
                         (real_of_num 1)
                         ==> (?n.
                                  real_lt
                                  (real_pow (real_inv (real_of_num p'))
                                  n)
                                  r))
                        ==> (?x'.
                                 rational x' /\
                                 ~(f x' = f x) /\
                                 (s INTER mspace m) (f x) /\
                                 (s INTER mspace m) (f x') /\
                                 real_lt (mdist m (f x,f x')) r) [82]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,10,9,8,7,38,37,36,35,42,41,81;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "inv(&p')"; parse_term "r:real"] REAL_ARCH_POW_INV)),4,10,9,8,7,38,37,36,35,42,41,82;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "prime p' /\\ 2 <= p'") STRIP_ASSUME_TAC),4,10,9,8,7,38,37,36,35,39,40;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "p' = if prime p then p else 2")),4,10,9,8,7,33,32,31,34;
                  ?x'.
                      rational x' /\
                      ~(f x' = f x) /\
                      (s INTER mspace m) (f x) /\
                      (s INTER mspace m) (f x') /\
                      real_lt (mdist m (f x,f x')) r [83]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC
  (REWRITE_RULE
     [MESON []
        (parse_term
           "(if prime p then qnorm p x else qnorm q x) =\n          qnorm (if prime p then p else q) x")])),4,10,9,8,7,29,28,27,30;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN]),4,10,9,8,7,29,28,27,83;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [IN])),4,10,9,8,7,6,21,25,26;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),4,10,9,8,7,6,21,24;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,10,9,8,7,6,21,22,23;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),4,10,9,8,7,6,20;
        !x.
            x IN rational
            ==> f x IN
                {x | x IN mspace (submetric m s) /\
                     (!r.
                          real_lt (real_of_num 0) r
                          ==> (?y.
                                   y IN IMAGE f rational /\
                                   ~(y = x) /\
                                   y IN mball (submetric m s) (x,r)))} [84]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXISTS_IN_IMAGE; IN_ELIM_THM; IN_MBALL; SUBMETRIC]),4,10,9,8,7,6,19;
        !x.
            x IN rational
            ==> f x IN
                {x | x IN mspace (submetric m s) /\
                     (!r.
                          real_lt (real_of_num 0) r
                          ==> (?y.
                                   ~(y = x) /\
                                   y IN IMAGE f rational /\
                                   y IN mball (submetric m s) (x,r)))} [85]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "p /\\ q /\\ r <=> q /\\ p /\\ r")]),4,10,9,8,7,6,84;
        mtopology (submetric m s) derived_set_of IMAGE f rational SUBSET
        mtopology (submetric m s) derived_set_of IMAGE f rational /\
        IMAGE f rational SUBSET
        mtopology (submetric m s) derived_set_of IMAGE f rational [86]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [METRIC_DERIVED_SET_OF; SUBSET; FORALL_IN_IMAGE]),4,10,9,8,7,6,85;
        topspace (mtopology (submetric m s)) INTER
        (IMAGE f rational UNION
         mtopology (submetric m s) derived_set_of IMAGE f rational) SUBSET
        mtopology (submetric m s) derived_set_of IMAGE f rational [87]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE
     (parse_term "u SUBSET v /\\ t SUBSET u ==> s INTER (t UNION u) SUBSET v"))),4,10,9,8,7,6,86;
        mtopology (submetric m s) closure_of IMAGE f rational SUBSET
        mtopology (submetric m s) derived_set_of IMAGE f rational [88]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CLOSURE_OF]),4,10,9,8,7,6,87;
        s SUBSET mtopology (submetric m s) closure_of IMAGE f rational /\
        mtopology (submetric m s) closure_of IMAGE f rational SUBSET
        mtopology (submetric m s) derived_set_of IMAGE f rational [89]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,10,9,8,7,6,18,88;
        s SUBSET
        mtopology (submetric m s) derived_set_of IMAGE f rational [90]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (TRANS_TAC SUBSET_TRANS
  (parse_term
     "mtopology(submetric m s) closure_of\n           (IMAGE (f:real->real->real) rational)")),4,10,9,8,7,6,89;
        mtopology (submetric m s) derived_set_of IMAGE f rational SUBSET
        s /\
        s SUBSET
        mtopology (submetric m s) derived_set_of IMAGE f rational [91]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,10,9,8,7,6,16,90;
        mtopology (submetric m s) derived_set_of IMAGE f rational = s [92]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_ANTISYM),4,10,9,8,7,6,91;
        mtopology (submetric m s) derived_set_of IMAGE f rational = s
        ==> (?m.
                 mcomplete m /\
                 mspace m = (:padic) /\
                 mtopology m closure_of prational = (:padic) /\
                 mtopology m derived_set_of prational = (:padic) /\
                 (!x y.
                      rational x /\ rational y
                      ==> mdist m
                          (padic_of_rational x,padic_of_rational y) =
                          qnorm (if prime p then p else 2)
                          (real_sub x y))) [93]
        proof
          assume mtopology (submetric m s) derived_set_of
                 IMAGE f rational =
                 s [94];
          {f | (!x. x IN rational ==> f x IN (:real)) /\
               f IN EXTENSIONAL rational /\
               mbounded real_euclidean_metric (IMAGE f rational)} SUBSET
          {f | IMAGE f rational SUBSET (:real) /\
               EXTENSIONAL rational f} [95]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (SET_TAC []),4,10,9,8,7,6,94;
          {f | (!x. x IN rational ==> f x IN (:real)) /\
               f IN EXTENSIONAL rational /\
               mbounded real_euclidean_metric (IMAGE f rational)} <=_c
          {f | IMAGE f rational SUBSET (:real) /\
               EXTENSIONAL rational f} [96]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_LE_SUBSET),4,10,9,8,7,6,94,95;
          mspace (funspace rational real_euclidean_metric) <=_c
          (:real) ^_c rational [97]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXP_C; FUNSPACE; REAL_EUCLIDEAN_METRIC]),4,10,9,8,7,6,94,96;
          (:real) ^_c rational <=_c (:real) [98]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [CARD_EXP_LE_REAL; CARD_LE_REFL; COUNTABLE_RATIONAL]),4,10,9,8,7,6,94;
          mspace (funspace rational real_euclidean_metric) <=_c
          (:real) ^_c rational /\
          (:real) ^_c rational <=_c (:real) [99]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,10,9,8,7,6,94,97,98;
          mspace (funspace rational real_euclidean_metric) <=_c (:real) [100]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC CARD_LE_TRANS (parse_term "(:real) ^_c rational")),4,10,9,8,7,6,94,99;
          mspace m <=_c (:real) [101]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "m"),4,10,9,8,7,6,94,100;
          s <=_c mspace m /\ mspace m <=_c (:real) [102]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CARD_LE_SUBSET]),4,10,9,8,7,6,94,101;
          s <=_c (:real) [103]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC CARD_LE_TRANS (parse_term "mspace m:(real->real)->bool")),4,10,9,8,7,6,94,102;
          s SUBSET
          mtopology (submetric m s) derived_set_of IMAGE f rational /\
          mtopology (submetric m s) derived_set_of IMAGE f rational SUBSET
          mtopology (submetric m s) derived_set_of s [104]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [DERIVED_SET_OF_MONO; SUBSET_REFL]),4,10,9,8,7,6,94;
          s SUBSET mtopology (submetric m s) derived_set_of s [105]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC SUBSET_TRANS
  (parse_term
     "mtopology (submetric m s) derived_set_of\n              (IMAGE f rational):(real->real)->bool")),4,10,9,8,7,6,94,104;
          mtopology (submetric m s) derived_set_of s SUBSET s /\
          s SUBSET mtopology (submetric m s) derived_set_of s [106]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,10,9,8,7,6,94,14,105;
          mtopology (submetric m s) derived_set_of s = s [107]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_ANTISYM),4,10,9,8,7,6,94,106;
          (!n. rational (real_of_num n)) ==> (?x. x IN s) [108]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,10,9,8,7,6,94;
          ?x. x IN s [109]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC RATIONAL_NUM),4,10,9,8,7,6,94,108;
          mtopology (submetric m s) derived_set_of s = s /\
          (?x. x IN s) [110]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,10,9,8,7,6,94,107,109;
          mtopology (submetric m s) derived_set_of s = s /\ ~(s = {}) [111]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM MEMBER_NOT_EMPTY]),4,10,9,8,7,6,94,110;
          (completely_metrizable_space (mtopology (submetric m s)) \/
           locally_compact_space (mtopology (submetric m s)) /\
           hausdorff_space (mtopology (submetric m s))) /\
          mtopology (submetric m s) derived_set_of s = s /\
          ~(s = {}) [112]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [COMPLETELY_METRIZABLE_SPACE_MTOPOLOGY]),4,10,9,8,7,6,94,111;
          ?top.
              (completely_metrizable_space top \/
               locally_compact_space top /\ hausdorff_space top) /\
              top derived_set_of s = s /\
              ~(s = {}) [113]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "mtopology(submetric m (s:(real->real)->bool))")),4,10,9,8,7,6,94,112;
          (:real) <=_c s [114]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_GE_PERFECT_SET),4,10,9,8,7,6,94,113;
          s <=_c (:real) /\ (:real) <=_c s [115]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,10,9,8,7,6,94,103,114;
          s =_c (:real) [116]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM CARD_LE_ANTISYM]),4,10,9,8,7,6,94,115;
          s =_c (:real)
          ==> (?m.
                   mcomplete m /\
                   mspace m = (:padic) /\
                   mtopology m closure_of prational = (:padic) /\
                   mtopology m derived_set_of prational = (:padic) /\
                   (!x y.
                        rational x /\ rational y
                        ==> mdist m
                            (padic_of_rational x,padic_of_rational y) =
                            qnorm (if prime p then p else 2)
                            (real_sub x y))) [117]
          proof
            assume s =_c (:real) [118];
            !x y. x IN rational /\ y IN rational /\ f x = f y ==> x = y [119]
            proof
              let x y be real;
              f x = f y ==> y IN rational ==> x IN rational ==> x = y [120]
              proof
                assume f x = f y [121];
                assume y IN rational [122];
                assume x IN rational [123];
                f y IN mspace m [124]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,10,9,8,7,94,118,123,122,121;
                f x = f y
                ==> rational y
                ==> rational x
                ==> (real_of_num 0) =
                    (if prime p
                     then qnorm p (real_sub x y)
                     else qnorm 2 (real_sub x y))
                ==> x = y [125]
                proof
                  assume f x = f y [126];
                  assume rational y [127];
                  assume rational x [128];
                  prime p
                  ==> qnorm p (real_sub x y) = (real_of_num 0)
                  ==> x = y [129]
                  proof
                    assume prime p [130];
                    real_sub x y = (real_of_num 0) ==> x = y [131]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),4,10,9,8,7,94,118,128,127,126,130;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [QNORM_EQ_0; PRIME_2; RATIONAL_CLOSED]),4,10,9,8,7,94,118,128,127,126,130,131;
                  ~prime p
                  ==> qnorm 2 (real_sub x y) = (real_of_num 0)
                  ==> x = y [132]
                  proof
                    assume ~prime p [133];
                    real_sub x y = (real_of_num 0) ==> x = y [134]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),4,10,9,8,7,94,118,128,127,126,133;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [QNORM_EQ_0; PRIME_2; RATIONAL_CLOSED]),4,10,9,8,7,94,118,128,127,126,133,134;
                  (if prime p
                   then qnorm p (real_sub x y)
                   else qnorm 2 (real_sub x y)) =
                  (real_of_num 0)
                  ==> x = y [135]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),4,10,9,8,7,94,118,128,127,126,129,132;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (LAND_CONV SYM_CONV)),4,10,9,8,7,94,118,128,127,126,135;
                (real_of_num 0) =
                (if prime p
                 then qnorm p (real_sub x y)
                 else qnorm 2 (real_sub x y))
                ==> x = y [136]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [IN])),4,10,9,8,7,94,118,123,122,121,125;
                mdist m (f y,f y) = (real_of_num 0)
                ==> mdist m (f y,f y) =
                    (if prime p
                     then qnorm p (real_sub x y)
                     else qnorm 2 (real_sub x y))
                ==> x = y [137]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),4,10,9,8,7,94,118,123,122,121,136;
                (f y IN mspace m
                 ==> mdist m (f y,f y) = (real_of_num 0))
                ==> mdist m (f y,f y) =
                    (if prime p
                     then qnorm p (real_sub x y)
                     else qnorm 2 (real_sub x y))
                ==> x = y [138]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,10,9,8,7,94,118,123,122,121,124,137;
                mdist m (f y,f y) =
                (if prime p
                 then qnorm p (real_sub x y)
                 else qnorm 2 (real_sub x y))
                ==> x = y [139] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (W
  ((o)
     ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) lhand rand) MDIST_REFL)) lhand)
        lhand) snd)),4,10,9,8,7,94,118,123,122,121,138;
                (x IN rational /\ y IN rational
                 ==> mdist m (f x,f y) =
                     (if prime p
                      then qnorm p (real_sub x y)
                      else qnorm 2 (real_sub x y)))
                ==> x = y [140]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,10,9,8,7,94,118,123,122,121,139;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPECL [parse_term "x:real"; parse_term "y:real"]))),4,10,9,8,7,6,94,118,123,122,121,140;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,10,9,8,7,6,94,118,120;
            !f'.
                (!x. x IN rational ==> f' (f x) = x)
                ==> (?m.
                         mcomplete m /\
                         mspace m = (:padic) /\
                         mtopology m closure_of prational = (:padic) /\
                         mtopology m derived_set_of prational =
                         (:padic) /\
                         (!x y.
                              rational x /\ rational y
                              ==> mdist m
                                  (padic_of_rational x,
                                   padic_of_rational y) =
                                  qnorm (if prime p then p else 2)
                                  (real_sub x y))) [141]
            proof
              let f' be (real->real)->real;
              assume !x. x IN rational ==> f' (f x) = x [142];
              (:padic) =_c (:real) [143]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [CARD_EQ_PADIC]),4,10,9,8,7,6,94,118,142;
              (:real) =_c (:padic) [144]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [CARD_EQ_SYM]),4,10,9,8,7,6,94,118,142,143;
              s =_c (:real) /\ (:real) =_c (:padic) [145]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,10,9,8,7,6,94,118,142,144;
              s =_c (:padic) [146]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC CARD_EQ_TRANS (parse_term "(:real)")),4,10,9,8,7,6,94,118,142,145;
              IMAGE f rational =_c rational [147]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_EQ_IMAGE),4,10,9,8,7,6,94,118,142,119;
              prational =_c (:num) [148]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [prational]),4,10,9,8,7,6,94,118,142;
              (:num) =_c prational [149]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [CARD_EQ_SYM]),4,10,9,8,7,6,94,118,142,148;
              rational =_c (:num) /\ (:num) =_c prational [150]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CARD_EQ_RATIONAL]),4,10,9,8,7,6,94,118,142,149;
              rational =_c prational [151]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC CARD_EQ_TRANS (parse_term "(:num)")),4,10,9,8,7,6,94,118,142,150;
              IMAGE f rational =_c rational /\ rational =_c prational [152]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,10,9,8,7,6,94,118,142,147,151;
              IMAGE f rational =_c prational [153]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC CARD_EQ_TRANS (parse_term "rational")),4,10,9,8,7,6,94,118,142,152;
              (:num) <_c (:real) /\ (:real) <=_c s [154]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CARD_LT_NUM_REAL]),4,10,9,8,7,6,94,118,142,114;
              (:num) <_c s [155]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC CARD_LTE_TRANS (parse_term "(:real)")),4,10,9,8,7,6,94,118,142,154;
              rational <=_c (:num) /\ (:num) <_c s [156]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [CARD_EQ_RATIONAL; CARD_EQ_IMP_LE]),4,10,9,8,7,6,94,118,142,155;
              rational <_c s [157]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC CARD_LET_TRANS (parse_term "(:num)")),4,10,9,8,7,6,94,118,142,156;
              IMAGE f rational <=_c rational /\ rational <_c s [158]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CARD_LE_IMAGE]),4,10,9,8,7,6,94,118,142,157;
              IMAGE f rational <_c s [159]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC CARD_LET_TRANS (parse_term "rational")),4,10,9,8,7,6,94,118,142,158;
              INFINITE s ==> IMAGE f rational <_c s [160]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),4,10,9,8,7,6,94,118,142,159;
              s =_c (:padic) /\
              IMAGE f rational =_c prational /\
              (INFINITE s ==> IMAGE f rational <_c s) [161]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),4,10,9,8,7,6,94,118,142,146,153,160;
              IMAGE f rational SUBSET s /\
              prational SUBSET (:padic) /\
              s =_c (:padic) /\
              IMAGE f rational =_c prational /\
              (INFINITE s ==> IMAGE f rational <_c s) [162]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SUBSET_UNIV]),4,10,9,8,7,6,94,118,142,161;
              s DIFF IMAGE f rational =_c (:padic) DIFF prational [163]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_DIFF_CONG),4,10,9,8,7,6,94,118,142,162;
              (!x.
                   x IN prational
                   ==> rational_of_padic x IN rational /\
                       padic_of_rational (rational_of_padic x) = x)
              ==> (!y.
                       y IN rational
                       ==> padic_of_rational y IN prational /\
                           rational_of_padic (padic_of_rational y) = y)
              ==> (!x.
                       x IN rational
                       ==> padic_of_rational x IN prational /\
                           f (rational_of_padic (padic_of_rational x)) =
                           f x) /\
                  (!y.
                       y IN prational
                       ==> f (rational_of_padic y) IN IMAGE f rational /\
                           padic_of_rational
                           (f' (f (rational_of_padic y))) =
                           y) [164]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,10,9,8,7,6,94,118,142;
              (!y.
                   y IN rational
                   ==> padic_of_rational y IN prational /\
                       rational_of_padic (padic_of_rational y) = y)
              ==> (!x.
                       x IN rational
                       ==> padic_of_rational x IN prational /\
                           f (rational_of_padic (padic_of_rational x)) =
                           f x) /\
                  (!y.
                       y IN prational
                       ==> f (rational_of_padic y) IN IMAGE f rational /\
                           padic_of_rational
                           (f' (f (rational_of_padic y))) =
                           y) [165]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC padic_of_rational),4,10,9,8,7,6,94,118,142,164;
              (!x.
                   x IN rational
                   ==> padic_of_rational x IN prational /\
                       f (rational_of_padic (padic_of_rational x)) =
                       f x) /\
              (!y.
                   y IN prational
                   ==> f (rational_of_padic y) IN IMAGE f rational /\
                       padic_of_rational (f' (f (rational_of_padic y))) =
                       y) [166]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC rational_of_padic),4,10,9,8,7,6,94,118,142,165;
              (!x.
                   x IN IMAGE f rational
                   ==> (padic_of_rational o f') x IN prational /\
                       (f o rational_of_padic)
                       ((padic_of_rational o f') x) =
                       x) /\
              (!y.
                   y IN prational
                   ==> (f o rational_of_padic) y IN IMAGE f rational /\
                       (padic_of_rational o f')
                       ((f o rational_of_padic) y) =
                       y) [167]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [FORALL_IN_IMAGE; o_THM]),4,10,9,8,7,6,94,118,142,166;
              s DIFF IMAGE f rational =_c (:padic) DIFF prational /\
              (!x.
                   x IN IMAGE f rational
                   ==> (padic_of_rational o f') x IN prational /\
                       (f o rational_of_padic)
                       ((padic_of_rational o f') x) =
                       x) /\
              (!y.
                   y IN prational
                   ==> (f o rational_of_padic) y IN IMAGE f rational /\
                       (padic_of_rational o f')
                       ((f o rational_of_padic) y) =
                       y) [168]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,10,9,8,7,6,94,118,142,163,167;
              !g h.
                  (!x. x IN s ==> h (g x) = x) /\
                  (!y. h y IN s /\ g (h y) = y) /\
                  (!x.
                       x IN rational
                       ==> g (f x) = (padic_of_rational o f') (f x)) /\
                  (!y.
                       y IN prational
                       ==> h y = (f o rational_of_padic) y)
                  ==> (?m.
                           mcomplete m /\
                           mspace m = (:padic) /\
                           mtopology m closure_of prational = (:padic) /\
                           mtopology m derived_set_of prational =
                           (:padic) /\
                           (!x y.
                                rational x /\ rational y
                                ==> mdist m
                                    (padic_of_rational x,
                                     padic_of_rational y) =
                                    qnorm (if prime p then p else 2)
                                    (real_sub x y))) [169]
              proof
                let g be (real->real)->padic;
                let h be padic->real->real;
                (!y. y IN prational ==> h y = f (rational_of_padic y))
                ==> (!x.
                         x IN rational
                         ==> g (f x) = padic_of_rational x)
                ==> (!y. g (h y) = y)
                ==> (!y. h y IN s)
                ==> (!x. x IN s ==> h (g x) = x)
                ==> (?m.
                         mcomplete m /\
                         mspace m = (:padic) /\
                         mtopology m closure_of prational = (:padic) /\
                         mtopology m derived_set_of prational =
                         (:padic) /\
                         (!x y.
                              rational x /\ rational y
                              ==> mdist m
                                  (padic_of_rational x,
                                   padic_of_rational y) =
                                  qnorm (if prime p then p else 2)
                                  (real_sub x y))) [170]
                proof
                  assume !y.
                             y IN prational
                             ==> h y = f (rational_of_padic y) [171];
                  assume !x.
                             x IN rational
                             ==> g (f x) = padic_of_rational x [172];
                  assume !y. g (h y) = y [173];
                  assume !y. h y IN s [174];
                  assume !x. x IN s ==> h (g x) = x [175];
                  !m'.
                      metric (IMAGE g s,(\(x,y). mdist m (h x,h y))) =
                      m'
                      ==> (?m.
                               mcomplete m /\
                               mspace m = (:padic) /\
                               mtopology m closure_of prational =
                               (:padic) /\
                               mtopology m derived_set_of prational =
                               (:padic) /\
                               (!x y.
                                    rational x /\ rational y
                                    ==> mdist m
                                        (padic_of_rational x,
                                         padic_of_rational y) =
                                        qnorm
                                        (if prime p then p else 2)
                                        (real_sub x y))) [176]
                  proof
                    let m' be (padic)metric;
                    assume metric
                           (IMAGE g s,(\(x,y). mdist m (h x,h y))) =
                           m' [177];
                    metric (IMAGE g s,(\(x,y). mdist m (h x,h y))) = m'
                    ==> (!y.
                             y IN prational
                             ==> h y = f (rational_of_padic y))
                    ==> (!x.
                             x IN rational
                             ==> g (f x) = padic_of_rational x)
                    ==> (!y. g (h y) = y)
                    ==> (!y. h y IN s)
                    ==> (!x. x IN s ==> h (g x) = x)
                    ==> (!x. x IN rational ==> f' (f x) = x)
                    ==> s =_c (:real)
                    ==> mtopology (submetric m s) derived_set_of
                        IMAGE f rational =
                        s
                    ==> (!x y.
                             x IN rational /\ y IN rational
                             ==> mdist m (f x,f y) =
                                 (if prime p
                                  then qnorm p (real_sub x y)
                                  else qnorm 2 (real_sub x y)))
                    ==> mtopology m closure_of IMAGE f rational = s
                    ==> (!x. x IN IMAGE f rational ==> x IN s)
                    ==> mcomplete (submetric m s)
                    ==> (!x. x IN s ==> x IN mspace m)
                    ==> (!x.
                             x IN s
                             ==> (!x'.
                                      x' IN s
                                      ==> real_le (real_of_num 0)
                                          (mdist m (x,x')))) /\
                        (!x.
                             x IN s
                             ==> (!x'.
                                      x' IN s
                                      ==> (mdist m (x,x') =
                                           (real_of_num 0)) =
                                          g x =
                                          g x')) /\
                        (!x.
                             x IN s
                             ==> (!x'.
                                      x' IN s
                                      ==> mdist m (x,x') =
                                          mdist m (x',x))) /\
                        (!x.
                             x IN s
                             ==> (!x'.
                                      x' IN s
                                      ==> (!x''.
                                               x'' IN s
                                               ==> real_le
                                                   (mdist m (x,x''))
                                                   (real_add
                                                    (mdist m (x,x'))
                                                   (mdist m (x',x'')))))) [178]
                    proof
                      assume metric
                             (IMAGE g s,(\(x,y). mdist m (h x,h y))) =
                             m' [179];
                      assume !y.
                                 y IN prational
                                 ==> h y = f (rational_of_padic y) [180];
                      assume !x.
                                 x IN rational
                                 ==> g (f x) = padic_of_rational x [181];
                      assume !y. g (h y) = y [182];
                      assume !y. h y IN s [183];
                      assume !x. x IN s ==> h (g x) = x [184];
                      assume !x. x IN rational ==> f' (f x) = x [185];
                      assume s =_c (:real) [186];
                      assume mtopology (submetric m s) derived_set_of
                             IMAGE f rational =
                             s [187];
                      assume !x y.
                                 x IN rational /\ y IN rational
                                 ==> mdist m (f x,f y) =
                                     (if prime p
                                      then qnorm p (real_sub x y)
                                      else qnorm 2 (real_sub x y)) [188];
                      assume mtopology m closure_of IMAGE f rational =
                             s [189];
                      assume !x. x IN IMAGE f rational ==> x IN s [190];
                      assume mcomplete (submetric m s) [191];
                      assume !x. x IN s ==> x IN mspace m [192];
                      (!x.
                           x IN s
                           ==> (!x'. x' IN s ==> (x = x') = g x = g x')) /\
                      (!x.
                           x IN s
                           ==> (!x'.
                                    x' IN s
                                    ==> mdist m (x,x') = mdist m (x',x))) [193]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MDIST_SYM]),4,192,191,190,189,188,187,186,185,184,183,182,181,180,179;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [MDIST_POS_LE; MDIST_0; MDIST_TRIANGLE]),4,192,191,190,189,188,187,186,185,184,183,182,181,180,179,193;
                    (!x.
                         x IN s
                         ==> (!x'.
                                  x' IN s
                                  ==> real_le (real_of_num 0)
                                      (mdist m (x,x')))) /\
                    (!x.
                         x IN s
                         ==> (!x'.
                                  x' IN s
                                  ==> (mdist m (x,x') =
                                       (real_of_num 0)) =
                                      g x =
                                      g x')) /\
                    (!x.
                         x IN s
                         ==> (!x'.
                                  x' IN s
                                  ==> mdist m (x,x') = mdist m (x',x))) /\
                    (!x.
                         x IN s
                         ==> (!x'.
                                  x' IN s
                                  ==> (!x''.
                                           x'' IN s
                                           ==> real_le
                                               (mdist m (x,x''))
                                               (real_add
                                                (mdist m (x,x'))
                                               (mdist m (x',x'')))))) [194]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [SUBSET])),4,10,9,8,7,6,94,118,142,175,174,173,172,171,177,178;
                    (!x.
                         x IN s
                         ==> (!x'.
                                  x' IN s
                                  ==> real_le (real_of_num 0)
                                      (mdist m (h (g x),h (g x'))))) /\
                    (!x.
                         x IN s
                         ==> (!x'.
                                  x' IN s
                                  ==> (mdist m (h (g x),h (g x')) =
                                       (real_of_num 0)) =
                                      g x =
                                      g x')) /\
                    (!x.
                         x IN s
                         ==> (!x'.
                                  x' IN s
                                  ==> mdist m (h (g x),h (g x')) =
                                      mdist m (h (g x'),h (g x)))) /\
                    (!x.
                         x IN s
                         ==> (!x'.
                                  x' IN s
                                  ==> (!x''.
                                           x'' IN s
                                           ==> real_le
                                               (mdist m
                                               (h (g x),h (g x'')))
                                               (real_add
                                                (mdist m
                                                (h (g x),h (g x')))
                                               (mdist m
                                               (h (g x'),h (g x''))))))) [195]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),4,10,9,8,7,6,94,118,142,175,174,173,172,171,177,194;
                    (!x.
                         x IN IMAGE g s
                         ==> (!y.
                                  y IN IMAGE g s
                                  ==> real_le (real_of_num 0)
                                      (mdist m (h x,h y)))) /\
                    (!x.
                         x IN IMAGE g s
                         ==> (!y.
                                  y IN IMAGE g s
                                  ==> (mdist m (h x,h y) =
                                       (real_of_num 0)) =
                                      x =
                                      y)) /\
                    (!x.
                         x IN IMAGE g s
                         ==> (!y.
                                  y IN IMAGE g s
                                  ==> mdist m (h x,h y) =
                                      mdist m (h y,h x))) /\
                    (!x.
                         x IN IMAGE g s
                         ==> (!y.
                                  y IN IMAGE g s
                                  ==> (!z.
                                           z IN IMAGE g s
                                           ==> real_le
                                               (mdist m (h x,h z))
                                               (real_add
                                                (mdist m (h x,h y))
                                               (mdist m (h y,h z)))))) [196]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_IN_IMAGE]),4,10,9,8,7,6,94,118,142,175,174,173,172,171,177,195;
                    is_metric_space
                    (IMAGE g s,(\(x,y). mdist m (h x,h y))) [197]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [is_metric_space; IMP_CONJ; RIGHT_FORALL_IMP_THM]),4,10,9,8,7,6,94,118,142,175,174,173,172,171,177,196;
                    (!p1 p2. mdist m' (p1,p2) = mdist m (h p1,h p2))
                    ==> mspace m' = IMAGE g s
                    ==> mcomplete m' /\
                        mspace m' = (:padic) /\
                        mtopology m' closure_of prational = (:padic) /\
                        mtopology m' derived_set_of prational =
                        (:padic) /\
                        (!x y.
                             rational x /\ rational y
                             ==> mdist m'
                                 (padic_of_rational x,
                                  padic_of_rational y) =
                                 qnorm (if prime p then p else 2)
                                 (real_sub x y)) [198]
                    proof
                      assume !p1 p2.
                                 mdist m' (p1,p2) = mdist m (h p1,h p2) [199];
                      assume mspace m' = IMAGE g s [200];
                      (!s'.
                           (!n. s' n IN s) /\
                           (!n. s' n IN mspace m) /\
                           (!e.
                                real_lt (real_of_num 0) e
                                ==> (?N.
                                         !n n'.
                                             N <= n /\ N <= n'
                                             ==> real_lt
                                                 (mdist m (s' n,s' n'))
                                                 e))
                           ==> (?x.
                                    x IN s INTER mspace m /\
                                    (!e.
                                         real_lt (real_of_num 0) e
                                         ==> eventually
                                             (\x'.
                                                  s' x' IN
                                                  s INTER mspace m /\
                                                  real_lt
                                                  (mdist m (s' x',x))
                                                  e)
                                             sequentially)))
                      ==> (!s.
                               (!n. s n IN mspace m') /\
                               (!e.
                                    real_lt (real_of_num 0) e
                                    ==> (?N.
                                             !n n'.
                                                 N <= n /\ N <= n'
                                                 ==> real_lt
                                                     (mdist m'
                                                     (s n,s n'))
                                                     e))
                               ==> (?x.
                                        x IN mspace m' /\
                                        (!e.
                                             real_lt (real_of_num 0) e
                                             ==> eventually
                                                 (\x'.
                                                      s x' IN mspace m' /\
                                                      real_lt
                                                      (mdist m'
                                                      (s x',x))
                                                      e)
                                                 sequentially))) [201]
                      proof
                        assume !s'.
                                   (!n. s' n IN s) /\
                                   (!n. s' n IN mspace m) /\
                                   (!e.
                                        real_lt (real_of_num 0) e
                                        ==> (?N.
                                                 !n n'.
                                                     N <= n /\ N <= n'
                                                     ==> real_lt
                                                         (mdist m
                                                         (s' n,s' n'))
                                                         e))
                                   ==> (?x.
                                            x IN s INTER mspace m /\
                                            (!e.
                                                 real_lt
                                                 (real_of_num 0)
                                                 e
                                                 ==> eventually
                                                     (\x'.
                                                          s' x' IN
                                                          s INTER
                                                          mspace m /\
                                                          real_lt
                                                          (mdist m
                                                          (s' x',x))
                                                          e)
                                                     sequentially)) [202];
                        !x.
                            (!n. x n IN mspace m') /\
                            (!e.
                                 real_lt (real_of_num 0) e
                                 ==> (?N.
                                          !n n'.
                                              N <= n /\ N <= n'
                                              ==> real_lt
                                                  (mdist m' (x n,x n'))
                                                  e))
                            ==> (?x'.
                                     x' IN mspace m' /\
                                     (!e.
                                          real_lt (real_of_num 0) e
                                          ==> eventually
                                              (\x''.
                                                   x x'' IN mspace m' /\
                                                   real_lt
                                                   (mdist m'
                                                   (x x'',x'))
                                                   e)
                                              sequentially)) [203]
                        proof
                          let x be num->padic;
                          (!e.
                               real_lt (real_of_num 0) e
                               ==> (?N.
                                        !n n'.
                                            N <= n /\ N <= n'
                                            ==> real_lt
                                                (mdist m' (x n,x n'))
                                                e))
                          ==> (!n. x n IN mspace m')
                          ==> (?x'.
                                   x' IN mspace m' /\
                                   (!e.
                                        real_lt (real_of_num 0) e
                                        ==> eventually
                                            (\x''.
                                                 x x'' IN mspace m' /\
                                                 real_lt
                                                 (mdist m' (x x'',x'))
                                                 e)
                                            sequentially)) [204]
                          proof
                            assume !e.
                                       real_lt (real_of_num 0) e
                                       ==> (?N.
                                                !n n'.
                                                    N <= n /\ N <= n'
                                                    ==> real_lt
                                                        (mdist m'
                                                        (x n,x n'))
                                                        e) [205];
                            assume !n. x n IN mspace m' [206];
                            (!n. h (x n) IN mspace m) /\
                            (!e.
                                 real_lt (real_of_num 0) e
                                 ==> (?N.
                                          !n n'.
                                              N <= n /\ N <= n'
                                              ==> real_lt
                                                  (mdist m
                                                  (h (x n),h (x n')))
                                                  e)) [207]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,10,8,7,6,94,118,142,175,174,173,172,171,177,200,199,206,205;
                            !l.
                                (l IN s /\ l IN mspace m) /\
                                (!e.
                                     real_lt (real_of_num 0) e
                                     ==> eventually
                                         (\x'.
                                              (h (x x') IN s /\
                                               h (x x') IN mspace m) /\
                                              real_lt
                                              (mdist m (h (x x'),l))
                                              e)
                                         sequentially)
                                ==> l IN s /\
                                    (!e.
                                         real_lt (real_of_num 0) e
                                         ==> eventually
                                             (\x'.
                                                  real_lt
                                                  (mdist m
                                                  (h (x x'),h (g l)))
                                                  e)
                                             sequentially) [208]
                            proof
                              let l be real->real;
                              l IN mspace m
                              ==> l IN s
                              ==> (!e.
                                       real_lt (real_of_num 0) e
                                       ==> eventually
                                           (\x'.
                                                (h (x x') IN s /\
                                                 h (x x') IN mspace m) /\
                                                real_lt
                                                (mdist m (h (x x'),l))
                                                e)
                                           sequentially)
                              ==> l IN s /\
                                  (!e.
                                       real_lt (real_of_num 0) e
                                       ==> eventually
                                           (\x'.
                                                real_lt
                                                (mdist m
                                                (h (x x'),h (g l)))
                                                e)
                                           sequentially) [209]
                              proof
                                assume l IN mspace m [210];
                                assume l IN s [211];
                                !e.
                                    (real_lt (real_of_num 0) e
                                     ==> eventually
                                         (\x'.
                                              h (x x') IN mspace m /\
                                              real_lt
                                              (mdist m (h (x x'),l))
                                              e)
                                         sequentially)
                                    ==> real_lt (real_of_num 0) e
                                    ==> eventually
                                        (\x'.
                                             real_lt
                                             (mdist m
                                             (h (x x'),h (g l)))
                                             e)
                                        sequentially [212]
                                proof
                                  let e be real;
                                  !x'.
                                      (\x'.
                                           h (x x') IN mspace m /\
                                           real_lt
                                           (mdist m (h (x x'),l))
                                           e)
                                      x'
                                      ==> (\x'.
                                               real_lt
                                               (mdist m
                                               (h (x x'),h (g l)))
                                               e)
                                          x' [213]
                                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC [])),4,10,8,7,6,94,118,142,175,174,173,172,171,177,200,199,206,205,211,210;
                                  eventually
                                  (\x'.
                                       h (x x') IN mspace m /\
                                       real_lt (mdist m (h (x x'),l)) e)
                                  sequentially
                                  ==> eventually
                                      (\x'.
                                           real_lt
                                           (mdist m (h (x x'),h (g l)))
                                           e)
                                      sequentially [214]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] EVENTUALLY_MONO)),4,10,8,7,6,94,118,142,175,174,173,172,171,177,200,199,206,205,211,210,213;
                                  (real_lt (real_of_num 0) e
                                   ==> real_lt (real_of_num 0) e) /\
                                  (eventually
                                   (\x'.
                                        h (x x') IN mspace m /\
                                        real_lt (mdist m (h (x x'),l))
                                        e)
                                   sequentially
                                   ==> eventually
                                       (\x'.
                                            real_lt
                                            (mdist m
                                            (h (x x'),h (g l)))
                                            e)
                                       sequentially) [215]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),4,10,8,7,6,94,118,142,175,174,173,172,171,177,200,199,206,205,211,210,214;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_IMP),4,10,8,7,6,94,118,142,175,174,173,172,171,177,200,199,206,205,211,210,215;
                                (!e.
                                     real_lt (real_of_num 0) e
                                     ==> eventually
                                         (\x'.
                                              h (x x') IN mspace m /\
                                              real_lt
                                              (mdist m (h (x x'),l))
                                              e)
                                         sequentially)
                                ==> (!e.
                                         real_lt (real_of_num 0) e
                                         ==> eventually
                                             (\x'.
                                                  real_lt
                                                  (mdist m
                                                  (h (x x'),h (g l)))
                                                  e)
                                             sequentially) [216]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_FORALL),4,10,8,7,6,94,118,142,175,174,173,172,171,177,200,199,206,205,211,210,212;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,10,8,7,6,94,118,142,175,174,173,172,171,177,200,199,206,205,211,210,216;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC)),4,10,8,7,6,94,118,142,175,174,173,172,171,177,200,199,206,205,209;
                            !x'.
                                (x' IN s /\ x' IN mspace m) /\
                                (!e.
                                     real_lt (real_of_num 0) e
                                     ==> eventually
                                         (\x''.
                                              (h (x x'') IN s /\
                                               h (x x'') IN mspace m) /\
                                              real_lt
                                              (mdist m (h (x x''),x'))
                                              e)
                                         sequentially)
                                ==> x' IN s /\
                                    (!e.
                                         real_lt (real_of_num 0) e
                                         ==> eventually
                                             (\x''.
                                                  real_lt
                                                  (mdist m
                                                  (h (x x''),h (g x')))
                                                  e)
                                             sequentially) [217]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "l:real->real")),4,10,8,7,6,94,118,142,175,174,173,172,171,177,200,199,206,205,208;
                            (?x'.
                                 (x' IN s /\ x' IN mspace m) /\
                                 (!e.
                                      real_lt (real_of_num 0) e
                                      ==> eventually
                                          (\x''.
                                               (h (x x'') IN s /\
                                                h (x x'') IN mspace m) /\
                                               real_lt
                                               (mdist m (h (x x''),x'))
                                               e)
                                          sequentially))
                            ==> (?x'.
                                     x' IN s /\
                                     (!e.
                                          real_lt (real_of_num 0) e
                                          ==> eventually
                                              (\x''.
                                                   real_lt
                                                   (mdist m
                                                   (h (x x''),h (g x')))
                                                   e)
                                              sequentially)) [218]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),4,10,8,7,6,94,118,142,175,174,173,172,171,177,200,199,206,205,217;
                            (?x'.
                                 x' IN s INTER mspace m /\
                                 (!e.
                                      real_lt (real_of_num 0) e
                                      ==> eventually
                                          (\x''.
                                               h (x x'') IN
                                               s INTER mspace m /\
                                               real_lt
                                               (mdist m (h (x x''),x'))
                                               e)
                                          sequentially))
                            ==> (?x'.
                                     x' IN IMAGE g s /\
                                     (!e.
                                          real_lt (real_of_num 0) e
                                          ==> eventually
                                              (\x''.
                                                   real_lt
                                                   (mdist m
                                                   (h (x x''),h x'))
                                                   e)
                                              sequentially)) [219]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXISTS_IN_IMAGE; IN_INTER]),4,10,8,7,6,94,118,142,175,174,173,172,171,177,200,199,206,205,218;
                            ((!n. h (x n) IN mspace m) /\
                             (!e.
                                  real_lt (real_of_num 0) e
                                  ==> (?N.
                                           !n n'.
                                               N <= n /\ N <= n'
                                               ==> real_lt
                                                   (mdist m
                                                   (h (x n),h (x n')))
                                                   e))
                             ==> (?x'.
                                      x' IN s INTER mspace m /\
                                      (!e.
                                           real_lt (real_of_num 0) e
                                           ==> eventually
                                               (\x''.
                                                    h (x x'') IN
                                                    s INTER mspace m /\
                                                    real_lt
                                                    (mdist m
                                                    (h (x x''),x'))
                                                    e)
                                               sequentially)))
                            ==> (?x'.
                                     x' IN IMAGE g s /\
                                     (!e.
                                          real_lt (real_of_num 0) e
                                          ==> eventually
                                              (\x''.
                                                   real_lt
                                                   (mdist m
                                                   (h (x x''),h x'))
                                                   e)
                                              sequentially)) [220]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,10,8,7,6,94,118,142,175,174,173,172,171,177,200,199,206,205,207,219;
                            ((!n. (h o x) n IN s) /\
                             (!n. (h o x) n IN mspace m) /\
                             (!e.
                                  real_lt (real_of_num 0) e
                                  ==> (?N.
                                           !n n'.
                                               N <= n /\ N <= n'
                                               ==> real_lt
                                                   (mdist m
                                                   ((h o x) n,
                                                    (h o x) n'))
                                                   e))
                             ==> (?x'.
                                      x' IN s INTER mspace m /\
                                      (!e.
                                           real_lt (real_of_num 0) e
                                           ==> eventually
                                               (\x''.
                                                    (h o x) x'' IN
                                                    s INTER mspace m /\
                                                    real_lt
                                                    (mdist m
                                                    ((h o x) x'',x'))
                                                    e)
                                               sequentially)))
                            ==> (?x'.
                                     x' IN mspace m' /\
                                     (!e.
                                          real_lt (real_of_num 0) e
                                          ==> eventually
                                              (\x''.
                                                   x x'' IN mspace m' /\
                                                   real_lt
                                                   (mdist m'
                                                   (x x'',x'))
                                                   e)
                                              sequentially)) [221]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [o_THM]),4,10,8,7,6,94,118,142,175,174,173,172,171,177,200,199,206,205,220;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (SPEC (parse_term "(h:padic->real->real) o (x:num->padic)")))),4,10,8,7,6,94,118,142,175,174,173,172,171,177,200,199,202,206,205,221;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (STRIP_TAC),4,10,8,7,6,94,118,142,175,174,173,172,171,177,200,199,202,204;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; "*"] 1 (X_GEN_TAC (parse_term "x:num->padic")),4,10,8,7,6,94,118,142,175,174,173,172,171,177,200,199,202,203;
                      (!s'.
                           (!n. s' n IN s) /\ cauchy_in m s'
                           ==> (?x.
                                    x IN mspace (submetric m s) /\
                                    (!e.
                                         real_lt (real_of_num 0) e
                                         ==> eventually
                                             (\x'.
                                                  s' x' IN
                                                  mspace
                                                  (submetric m s) /\
                                                  real_lt
                                                  (mdist
                                                   (submetric m s)
                                                  (s' x',x))
                                                  e)
                                             sequentially)))
                      ==> (!s.
                               cauchy_in m' s
                               ==> (?x.
                                        x IN mspace m' /\
                                        (!e.
                                             real_lt (real_of_num 0) e
                                             ==> eventually
                                                 (\x'.
                                                      s x' IN mspace m' /\
                                                      real_lt
                                                      (mdist m'
                                                      (s x',x))
                                                      e)
                                                 sequentially))) [222]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBMETRIC; cauchy_in]),4,10,8,7,6,94,118,142,175,174,173,172,171,177,200,199,201;
                      (!s'.
                           cauchy_in (submetric m s) s'
                           ==> (?x.
                                    limit (mtopology (submetric m s))
                                    s'
                                    x
                                    sequentially))
                      ==> mcomplete m' [223]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CAUCHY_IN_SUBMETRIC; mcomplete; LIMIT_METRIC]),4,10,8,7,6,94,118,142,175,174,173,172,171,177,200,199,222;
                      mcomplete m' [224]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [mcomplete]))),4,10,9,8,7,6,94,118,142,175,174,173,172,171,177,200,199,223;
                      mspace m' = (:padic) [225]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,10,9,8,7,6,94,118,142,175,174,173,172,171,177,200,199;
                      (!x.
                           x IN prational
                           ==> rational_of_padic x IN rational /\
                               padic_of_rational (rational_of_padic x) =
                               x)
                      ==> (!y.
                               y IN rational
                               ==> padic_of_rational y IN prational /\
                                   rational_of_padic
                                   (padic_of_rational y) =
                                   y)
                      ==> prational = IMAGE g (IMAGE f rational) [226]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,10,9,8,7,6,94,118,142,175,174,173,172,171,177,200,199;
                      (!y.
                           y IN rational
                           ==> padic_of_rational y IN prational /\
                               rational_of_padic (padic_of_rational y) =
                               y)
                      ==> prational = IMAGE g (IMAGE f rational) [227]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC padic_of_rational),4,10,9,8,7,6,94,118,142,175,174,173,172,171,177,200,199,226;
                      prational = IMAGE g (IMAGE f rational) [228]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC rational_of_padic),4,10,9,8,7,6,94,118,142,175,174,173,172,171,177,200,199,227;
                      mtopology m' derived_set_of
                      IMAGE g (IMAGE f rational) =
                      (:padic)
                      ==> mspace m' INTER
                          (IMAGE g (IMAGE f rational) UNION
                           mtopology m' derived_set_of
                           IMAGE g (IMAGE f rational)) =
                          (:padic) [229]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,10,9,8,7,6,94,118,142,175,174,173,177,200,199;
                      mtopology m' derived_set_of
                      IMAGE g (IMAGE f rational) =
                      (:padic)
                      ==> mtopology m' closure_of
                          IMAGE g (IMAGE f rational) =
                          (:padic) [230]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CLOSURE_OF; TOPSPACE_MTOPOLOGY]),4,10,9,8,7,6,94,118,142,175,174,173,177,200,199,229;
                      (:padic) = IMAGE g s [231]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,10,9,8,7,6,94,118,142,175,174,173,177,200,199;
                      !k.
                          (k IN s /\
                           (!r.
                                real_lt (real_of_num 0) r
                                ==> (?x.
                                         x IN rational /\
                                         ~(f x = k) /\
                                         k IN s /\
                                         f x IN s /\
                                         real_lt (mdist m (k,f x)) r))) =
                          (k IN s /\
                           (!r.
                                real_lt (real_of_num 0) r
                                ==> (?x.
                                         x IN rational /\
                                         ~(g (f x) = g k) /\
                                         g k IN IMAGE g s /\
                                         g (f x) IN IMAGE g s /\
                                         real_lt
                                         (mdist m
                                         (h (g k),h (g (f x))))
                                         r))) [232]
                      proof
                        let k be real->real;
                        k IN s
                        ==> (k IN s /\
                             (!r.
                                  real_lt (real_of_num 0) r
                                  ==> (?x.
                                           x IN rational /\
                                           ~(f x = k) /\
                                           k IN s /\
                                           f x IN s /\
                                           real_lt (mdist m (k,f x)) r))) =
                            (k IN s /\
                             (!r.
                                  real_lt (real_of_num 0) r
                                  ==> (?x.
                                           x IN rational /\
                                           ~(g (f x) = g k) /\
                                           g k IN IMAGE g s /\
                                           g (f x) IN IMAGE g s /\
                                           real_lt
                                           (mdist m
                                           (h (g k),h (g (f x))))
                                           r))) [233]
                        proof
                          assume k IN s [234];
                          !r.
                              (\r.
                                   real_lt (real_of_num 0) r
                                   ==> (?x.
                                            x IN rational /\
                                            ~(f x = k) /\
                                            f x IN s /\
                                            real_lt (mdist m (k,f x)) r))
                              r =
                              (\r.
                                   real_lt (real_of_num 0) r
                                   ==> (?x.
                                            x IN rational /\
                                            ~(g (f x) = g k) /\
                                            g k IN IMAGE g s /\
                                            g (f x) IN IMAGE g s /\
                                            real_lt
                                            (mdist m
                                            (h (g k),h (g (f x))))
                                            r))
                              r [235]
                          proof
                            let r be real;
                            real_lt (real_of_num 0) r
                            ==> (\r.
                                     real_lt (real_of_num 0) r
                                     ==> (?x.
                                              x IN rational /\
                                              ~(f x = k) /\
                                              f x IN s /\
                                              real_lt (mdist m (k,f x))
                                              r))
                                r =
                                (\r.
                                     real_lt (real_of_num 0) r
                                     ==> (?x.
                                              x IN rational /\
                                              ~(g (f x) = g k) /\
                                              g k IN IMAGE g s /\
                                              g (f x) IN IMAGE g s /\
                                              real_lt
                                              (mdist m
                                              (h (g k),h (g (f x))))
                                              r))
                                r [236]
                            proof
                              assume real_lt (real_of_num 0) r [237];
                              !x.
                                  (x IN rational /\
                                   ~(f x = k) /\
                                   f x IN s /\
                                   real_lt (mdist m (k,f x)) r) =
                                  (x IN rational /\
                                   ~(g (f x) = g k) /\
                                   g k IN IMAGE g s /\
                                   g (f x) IN IMAGE g s /\
                                   real_lt
                                   (mdist m (h (g k),h (g (f x))))
                                   r) [238]
                              proof
                                let x be real;
                              qed
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,10,9,8,7,6,118,142,175,174,173,177,200,199,234,237;
                              (\x.
                                   x IN rational /\
                                   ~(f x = k) /\
                                   f x IN s /\
                                   real_lt (mdist m (k,f x)) r) =
                              (\x.
                                   x IN rational /\
                                   ~(g (f x) = g k) /\
                                   g k IN IMAGE g s /\
                                   g (f x) IN IMAGE g s /\
                                   real_lt
                                   (mdist m (h (g k),h (g (f x))))
                                   r) [239]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABS_TAC),4,10,9,8,7,6,118,142,175,174,173,177,200,199,234,237,238;
                              (?x.
                                   x IN rational /\
                                   ~(f x = k) /\
                                   f x IN s /\
                                   real_lt (mdist m (k,f x)) r) =
                              (?x.
                                   x IN rational /\
                                   ~(g (f x) = g k) /\
                                   g k IN IMAGE g s /\
                                   g (f x) IN IMAGE g s /\
                                   real_lt
                                   (mdist m (h (g k),h (g (f x))))
                                   r) [240]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),4,10,9,8,7,6,118,142,175,174,173,177,200,199,234,237,239;
                            qed
                              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),4,10,9,8,7,6,118,142,175,174,173,177,200,199,234,237,240;
                            ~real_lt (real_of_num 0) r
                            ==> (\r.
                                     real_lt (real_of_num 0) r
                                     ==> (?x.
                                              x IN rational /\
                                              ~(f x = k) /\
                                              f x IN s /\
                                              real_lt (mdist m (k,f x))
                                              r))
                                r =
                                (\r.
                                     real_lt (real_of_num 0) r
                                     ==> (?x.
                                              x IN rational /\
                                              ~(g (f x) = g k) /\
                                              g k IN IMAGE g s /\
                                              g (f x) IN IMAGE g s /\
                                              real_lt
                                              (mdist m
                                              (h (g k),h (g (f x))))
                                              r))
                                r [241]
                            proof
                              assume ~real_lt (real_of_num 0) r [242];
                            qed
                              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [])),4,10,9,8,7,6,118,142,175,174,173,177,200,199,234,242;
                          qed
                            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "&0 < r"))),4,10,9,8,7,6,118,142,175,174,173,177,200,199,234,236,241;
                          !x.
                              (\r.
                                   real_lt (real_of_num 0) r
                                   ==> (?x.
                                            x IN rational /\
                                            ~(f x = k) /\
                                            f x IN s /\
                                            real_lt (mdist m (k,f x)) r))
                              x =
                              (\r.
                                   real_lt (real_of_num 0) r
                                   ==> (?x.
                                            x IN rational /\
                                            ~(g (f x) = g k) /\
                                            g k IN IMAGE g s /\
                                            g (f x) IN IMAGE g s /\
                                            real_lt
                                            (mdist m
                                            (h (g k),h (g (f x))))
                                            r))
                              x [243]
                            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "r:real"))),4,10,9,8,7,6,118,142,175,174,173,177,200,199,234,235;
                          (\r.
                               real_lt (real_of_num 0) r
                               ==> (?x.
                                        x IN rational /\
                                        ~(f x = k) /\
                                        f x IN s /\
                                        real_lt (mdist m (k,f x)) r)) =
                          (\r.
                               real_lt (real_of_num 0) r
                               ==> (?x.
                                        x IN rational /\
                                        ~(g (f x) = g k) /\
                                        g k IN IMAGE g s /\
                                        g (f x) IN IMAGE g s /\
                                        real_lt
                                        (mdist m (h (g k),h (g (f x))))
                                        r)) [244]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC I [FUN_EQ_THM]),4,10,9,8,7,6,118,142,175,174,173,177,200,199,234,243;
                          (!r.
                               real_lt (real_of_num 0) r
                               ==> (?x.
                                        x IN rational /\
                                        ~(f x = k) /\
                                        f x IN s /\
                                        real_lt (mdist m (k,f x)) r)) =
                          (!r.
                               real_lt (real_of_num 0) r
                               ==> (?x.
                                        x IN rational /\
                                        ~(g (f x) = g k) /\
                                        g k IN IMAGE g s /\
                                        g (f x) IN IMAGE g s /\
                                        real_lt
                                        (mdist m (h (g k),h (g (f x))))
                                        r)) [245]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),4,10,9,8,7,6,118,142,175,174,173,177,200,199,234,244;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,10,9,8,7,6,118,142,175,174,173,177,200,199,234,245;
                        ~(k IN s)
                        ==> (k IN s /\
                             (!r.
                                  real_lt (real_of_num 0) r
                                  ==> (?x.
                                           x IN rational /\
                                           ~(f x = k) /\
                                           k IN s /\
                                           f x IN s /\
                                           real_lt (mdist m (k,f x)) r))) =
                            (k IN s /\
                             (!r.
                                  real_lt (real_of_num 0) r
                                  ==> (?x.
                                           x IN rational /\
                                           ~(g (f x) = g k) /\
                                           g k IN IMAGE g s /\
                                           g (f x) IN IMAGE g s /\
                                           real_lt
                                           (mdist m
                                           (h (g k),h (g (f x))))
                                           r))) [246]
                        proof
                          assume ~(k IN s) [247];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,10,9,8,7,6,118,142,175,174,173,177,200,199,247;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(k:real->real) IN s")),4,10,9,8,7,6,118,142,175,174,173,177,200,199,233,246;
                      !x.
                          (x IN s /\
                           (!r.
                                real_lt (real_of_num 0) r
                                ==> (?x'.
                                         x' IN rational /\
                                         ~(f x' = x) /\
                                         x IN s /\
                                         f x' IN s /\
                                         real_lt (mdist m (x,f x')) r))) =
                          (x IN s /\
                           (!r.
                                real_lt (real_of_num 0) r
                                ==> (?x'.
                                         x' IN rational /\
                                         ~(g (f x') = g x) /\
                                         g x IN IMAGE g s /\
                                         g (f x') IN IMAGE g s /\
                                         real_lt
                                         (mdist m
                                         (h (g x),h (g (f x'))))
                                         r))) [248]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "k:real->real")),4,10,9,8,7,6,118,142,175,174,173,177,200,199,232;
                      {x | x IN s /\
                           (!r.
                                real_lt (real_of_num 0) r
                                ==> (?x'.
                                         x' IN rational /\
                                         ~(f x' = x) /\
                                         x IN s /\
                                         f x' IN s /\
                                         real_lt (mdist m (x,f x')) r))} =
                      {x | x IN s /\
                           (!r.
                                real_lt (real_of_num 0) r
                                ==> (?x'.
                                         x' IN rational /\
                                         ~(g (f x') = g x) /\
                                         g x IN IMAGE g s /\
                                         g (f x') IN IMAGE g s /\
                                         real_lt
                                         (mdist m
                                         (h (g x),h (g (f x'))))
                                         r))} [249]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM]),4,10,9,8,7,6,118,142,175,174,173,177,200,199,248;
                      (=)
                      {x | x IN s /\
                           (!r.
                                real_lt (real_of_num 0) r
                                ==> (?x'.
                                         x' IN rational /\
                                         ~(f x' = x) /\
                                         x IN s /\
                                         f x' IN s /\
                                         real_lt (mdist m (x,f x')) r))} =
                      (=)
                      {x | x IN s /\
                           (!r.
                                real_lt (real_of_num 0) r
                                ==> (?x'.
                                         x' IN rational /\
                                         ~(g (f x') = g x) /\
                                         g x IN IMAGE g s /\
                                         g (f x') IN IMAGE g s /\
                                         real_lt
                                         (mdist m
                                         (h (g x),h (g (f x'))))
                                         r))} [250]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),4,10,9,8,7,6,118,142,175,174,173,177,200,199,249;
                      ({x | x IN s /\
                            (!r.
                                 real_lt (real_of_num 0) r
                                 ==> (?x'.
                                          x' IN rational /\
                                          ~(f x' = x) /\
                                          x IN s /\
                                          f x' IN s /\
                                          real_lt (mdist m (x,f x')) r))} =
                       s) =
                      {x | x IN s /\
                           (!r.
                                real_lt (real_of_num 0) r
                                ==> (?x'.
                                         x' IN rational /\
                                         ~(g (f x') = g x) /\
                                         g x IN IMAGE g s /\
                                         g (f x') IN IMAGE g s /\
                                         real_lt
                                         (mdist m
                                         (h (g x),h (g (f x'))))
                                         r))} =
                      s [251]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_THM_TAC),4,10,9,8,7,6,118,142,175,174,173,177,200,199,250;
                      {x | x IN s /\
                           (!r.
                                real_lt (real_of_num 0) r
                                ==> (?x'.
                                         x' IN rational /\
                                         ~(f x' = x) /\
                                         x IN s /\
                                         f x' IN s /\
                                         real_lt (mdist m (x,f x')) r))} =
                      s
                      ==> {x | x IN s /\
                               (!r.
                                    real_lt (real_of_num 0) r
                                    ==> (?x'.
                                             x' IN rational /\
                                             ~(g (f x') = g x) /\
                                             g x IN IMAGE g s /\
                                             g (f x') IN IMAGE g s /\
                                             real_lt
                                             (mdist m
                                             (h (g x),h (g (f x'))))
                                             r))} =
                          s [252]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP),4,10,9,8,7,6,118,142,175,174,173,177,200,199,251;
                      {x | x IN s INTER mspace m /\
                           (!r.
                                real_lt (real_of_num 0) r
                                ==> (?x'.
                                         x' IN rational /\
                                         ~(f x' = x) /\
                                         x IN s INTER mspace m /\
                                         f x' IN s INTER mspace m /\
                                         real_lt (mdist m (x,f x')) r))} =
                      s
                      ==> {x | x IN s /\
                               (!r.
                                    real_lt (real_of_num 0) r
                                    ==> (?x'.
                                             x' IN rational /\
                                             ~(g (f x') = g x) /\
                                             g x IN IMAGE g s /\
                                             g (f x') IN IMAGE g s /\
                                             real_lt
                                             (mdist m
                                             (h (g x),h (g (f x'))))
                                             r))} =
                          s [253]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [SET_RULE (parse_term "s SUBSET m ==> s INTER m = s")]),4,10,9,8,7,6,118,142,175,174,173,177,200,199,252;
                      {x | x IN s INTER mspace m /\
                           (!r.
                                real_lt (real_of_num 0) r
                                ==> (?y.
                                         y IN IMAGE f rational /\
                                         ~(y = x) /\
                                         x IN s INTER mspace m /\
                                         y IN s INTER mspace m /\
                                         real_lt (mdist m (x,y)) r))} =
                      s
                      ==> {x | x IN s /\
                               (!r.
                                    real_lt (real_of_num 0) r
                                    ==> (?y.
                                             y IN
                                             IMAGE g (IMAGE f rational) /\
                                             ~(y = g x) /\
                                             g x IN IMAGE g s /\
                                             y IN IMAGE g s /\
                                             real_lt
                                             (mdist m (h (g x),h y))
                                             r))} =
                          s [254]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXISTS_IN_IMAGE; IN_MBALL; SUBMETRIC]),4,10,9,8,7,6,118,142,175,174,173,177,200,199,253;
                      {x | x IN s INTER mspace m /\
                           (!r.
                                real_lt (real_of_num 0) r
                                ==> (?y.
                                         ~(y = x) /\
                                         y IN IMAGE f rational /\
                                         x IN s INTER mspace m /\
                                         y IN s INTER mspace m /\
                                         real_lt (mdist m (x,y)) r))} =
                      s
                      ==> {x | x IN s /\
                               (!r.
                                    real_lt (real_of_num 0) r
                                    ==> (?y.
                                             ~(y = g x) /\
                                             y IN
                                             IMAGE g (IMAGE f rational) /\
                                             g x IN IMAGE g s /\
                                             y IN IMAGE g s /\
                                             real_lt
                                             (mdist m (h (g x),h y))
                                             r))} =
                          s [255]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "p /\\ q /\\ r <=> q /\\ p /\\ r")]),4,10,9,8,7,6,118,142,175,174,173,177,200,199,254;
                      {x | x IN mspace (submetric m s) /\
                           (!r.
                                real_lt (real_of_num 0) r
                                ==> (?y.
                                         ~(y = x) /\
                                         y IN IMAGE f rational /\
                                         y IN
                                         mball (submetric m s) (x,r)))} =
                      s
                      ==> {x | x IN s /\
                               (!r.
                                    real_lt (real_of_num 0) r
                                    ==> (?y.
                                             ~(y = g x) /\
                                             y IN
                                             IMAGE g (IMAGE f rational) /\
                                             y IN mball m' (g x,r)))} =
                          s [256]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SUBMETRIC; IN_MBALL]),4,10,9,8,7,6,118,142,175,174,173,177,200,199,255;
                      {x | x IN s /\
                           (!r.
                                real_lt (real_of_num 0) r
                                ==> (?y.
                                         ~(y = g x) /\
                                         y IN
                                         IMAGE g (IMAGE f rational) /\
                                         y IN mball m' (g x,r)))} =
                      s [257]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (GEN_REWRITE_RULE LAND_CONV [METRIC_DERIVED_SET_OF]))),4,10,9,8,7,6,94,118,142,175,174,173,177,200,199,256;
                      IMAGE g
                      {x | x IN s /\
                           (!r.
                                real_lt (real_of_num 0) r
                                ==> (?y.
                                         ~(y = g x) /\
                                         y IN
                                         IMAGE g (IMAGE f rational) /\
                                         y IN mball m' (g x,r)))} =
                      IMAGE g s [258]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),4,10,9,8,7,6,94,118,142,175,174,173,177,200,199,257;
                      IMAGE g
                      {x | x IN s /\
                           (!r.
                                real_lt (real_of_num 0) r
                                ==> (?y.
                                         ~(y = g x) /\
                                         y IN
                                         IMAGE g (IMAGE f rational) /\
                                         y IN mball m' (g x,r)))} =
                      (:padic) [259] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(:padic) = IMAGE (g:(real->real)->padic) s")
  SUBST1_TAC),4,10,9,8,7,6,94,118,142,175,174,173,177,200,199,231,258;
                      {x | x IN mspace m' /\
                           (!r.
                                real_lt (real_of_num 0) r
                                ==> (?y.
                                         ~(y = x) /\
                                         y IN
                                         IMAGE g (IMAGE f rational) /\
                                         y IN mball m' (x,r)))} =
                      (:padic) [260]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [SET_RULE
     (parse_term
        "{y | y IN IMAGE f s /\\ P y} =\n          IMAGE f {x | x IN s /\\ P(f x)}")]),4,10,9,8,7,6,94,118,142,175,174,173,177,200,199,259;
                      mtopology m' derived_set_of
                      IMAGE g (IMAGE f rational) =
                      (:padic) [261]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [METRIC_DERIVED_SET_OF]),4,10,9,8,7,6,94,118,142,175,174,173,177,200,199,260;
                      !x y.
                          rational x /\ rational y
                          ==> mdist m' (g (f x),g (f y)) =
                              qnorm (if prime p then p else 2)
                              (real_sub x y) [262]
                      proof
                        let x y be real;
                        rational y
                        ==> rational x
                        ==> mdist m' (g (f x),g (f y)) =
                            qnorm (if prime p then p else 2)
                            (real_sub x y) [263]
                        proof
                          assume rational y [264];
                          assume rational x [265];
                          prime p
                          ==> (x IN rational /\ y IN rational
                               ==> mdist m (f x,f y) =
                                   qnorm p (real_sub x y))
                          ==> mdist m' (g (f x),g (f y)) =
                              qnorm (if T then p else 2) (real_sub x y) [266]
                          proof
                            assume prime p [267];
                            (x IN rational /\ y IN rational
                             ==> mdist m (f x,f y) =
                                 qnorm p (real_sub x y))
                            ==> mdist m (h (g (f x)),h (g (f y))) =
                                qnorm p (real_sub x y) [268]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,10,9,8,7,94,118,142,175,174,173,177,200,199,265,264,267;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,10,9,8,7,94,118,142,175,174,173,177,200,199,265,264,267,268;
                          ~prime p
                          ==> (x IN rational /\ y IN rational
                               ==> mdist m (f x,f y) =
                                   qnorm 2 (real_sub x y))
                          ==> mdist m' (g (f x),g (f y)) =
                              qnorm (if F then p else 2) (real_sub x y) [269]
                          proof
                            assume ~prime p [270];
                            (x IN rational /\ y IN rational
                             ==> mdist m (f x,f y) =
                                 qnorm 2 (real_sub x y))
                            ==> mdist m (h (g (f x)),h (g (f y))) =
                                qnorm 2 (real_sub x y) [271]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),4,10,9,8,7,94,118,142,175,174,173,177,200,199,265,264,270;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,10,9,8,7,94,118,142,175,174,173,177,200,199,265,264,270,271;
                          (x IN rational /\ y IN rational
                           ==> mdist m (f x,f y) =
                               (if prime p
                                then qnorm p (real_sub x y)
                                else qnorm 2 (real_sub x y)))
                          ==> mdist m' (g (f x),g (f y)) =
                              qnorm (if prime p then p else 2)
                              (real_sub x y) [272]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),4,10,9,8,7,94,118,142,175,174,173,177,200,199,265,264,266,269;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPECL [parse_term "x:real"; parse_term "y:real"]))),4,10,9,8,7,6,94,118,142,175,174,173,177,200,199,265,264,272;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,10,9,8,7,6,94,118,142,175,174,173,177,200,199,263;
                      (mtopology m' derived_set_of
                       IMAGE g (IMAGE f rational) =
                       (:padic)
                       ==> mtopology m' closure_of
                           IMAGE g (IMAGE f rational) =
                           (:padic)) /\
                      mtopology m' derived_set_of
                      IMAGE g (IMAGE f rational) =
                      (:padic) /\
                      (!x y.
                           rational x /\ rational y
                           ==> mdist m' (g (f x),g (f y)) =
                               qnorm (if prime p then p else 2)
                               (real_sub x y)) [273]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),4,10,9,8,7,6,94,118,142,175,174,173,177,200,199,230,261,262;
                      mtopology m' closure_of
                      IMAGE g (IMAGE f rational) =
                      (:padic) /\
                      mtopology m' derived_set_of
                      IMAGE g (IMAGE f rational) =
                      (:padic) /\
                      (!x y.
                           rational x /\ rational y
                           ==> mdist m' (g (f x),g (f y)) =
                               qnorm (if prime p then p else 2)
                               (real_sub x y)) [274]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "(q ==> p) /\\ q /\\ r ==> p /\\ q /\\ r"))),4,10,9,8,7,6,94,118,142,175,174,173,177,200,199,273;
                      (!x.
                           rational x ==> g (f x) = padic_of_rational x)
                      ==> mtopology m' closure_of
                          IMAGE g (IMAGE f rational) =
                          (:padic) /\
                          mtopology m' derived_set_of
                          IMAGE g (IMAGE f rational) =
                          (:padic) /\
                          (!x y.
                               rational x /\ rational y
                               ==> mdist m'
                                   (padic_of_rational x,
                                    padic_of_rational y) =
                                   qnorm (if prime p then p else 2)
                                   (real_sub x y)) [275]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> SIMP_TAC [GSYM th])),4,10,9,8,7,6,94,118,142,175,174,173,171,177,200,199,274;
                      (!x.
                           x IN rational
                           ==> g (f x) = padic_of_rational x)
                      ==> mtopology m' closure_of
                          IMAGE g (IMAGE f rational) =
                          (:padic) /\
                          mtopology m' derived_set_of
                          IMAGE g (IMAGE f rational) =
                          (:padic) /\
                          (!x y.
                               rational x /\ rational y
                               ==> mdist m'
                                   (padic_of_rational x,
                                    padic_of_rational y) =
                                   qnorm (if prime p then p else 2)
                                   (real_sub x y)) [276]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN]),4,10,9,8,7,6,94,118,142,175,174,173,171,177,200,199,275;
                      mtopology m' closure_of
                      IMAGE g (IMAGE f rational) =
                      (:padic) /\
                      mtopology m' derived_set_of
                      IMAGE g (IMAGE f rational) =
                      (:padic) /\
                      (!x y.
                           rational x /\ rational y
                           ==> mdist m'
                               (padic_of_rational x,
                                padic_of_rational y) =
                               qnorm (if prime p then p else 2)
                               (real_sub x y)) [277]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "!x. x IN rational\n          ==> g ((f:real->real->real) x) = padic_of_rational x")),4,10,9,8,7,6,94,118,142,175,174,173,172,171,177,200,199,276;
                      mtopology m' closure_of prational = (:padic) /\
                      mtopology m' derived_set_of prational = (:padic) /\
                      (!x y.
                           rational x /\ rational y
                           ==> mdist m'
                               (padic_of_rational x,
                                padic_of_rational y) =
                               qnorm (if prime p then p else 2)
                               (real_sub x y)) [278]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "prational = IMAGE (g:(real->real)->padic)\n                        (IMAGE (f:real->real->real) rational)")
  SUBST1_TAC),4,10,9,8,7,6,94,118,142,175,174,173,172,171,177,200,199,228,277;
                      mspace m' = (:padic) /\
                      mtopology m' closure_of prational = (:padic) /\
                      mtopology m' derived_set_of prational = (:padic) /\
                      (!x y.
                           rational x /\ rational y
                           ==> mdist m'
                               (padic_of_rational x,
                                padic_of_rational y) =
                               qnorm (if prime p then p else 2)
                               (real_sub x y)) [279]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,10,9,8,7,6,94,118,142,175,174,173,172,171,177,200,199,225,278;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,10,9,8,7,6,94,118,142,175,174,173,172,171,177,200,199,224,279;
                    mspace m' = IMAGE g s /\
                    (!p1 p2. mdist m' (p1,p2) = mdist m (h p1,h p2))
                    ==> mcomplete m' /\
                        mspace m' = (:padic) /\
                        mtopology m' closure_of prational = (:padic) /\
                        mtopology m' derived_set_of prational =
                        (:padic) /\
                        (!x y.
                             rational x /\ rational y
                             ==> mdist m'
                                 (padic_of_rational x,
                                  padic_of_rational y) =
                                 qnorm (if prime p then p else 2)
                                 (real_sub x y)) [280]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,10,9,8,7,6,94,118,142,175,174,173,172,171,177,198;
                    mspace m' = IMAGE g s /\
                    (!x. mdist m' x = (\(x,y). mdist m (h x,h y)) x)
                    ==> mcomplete m' /\
                        mspace m' = (:padic) /\
                        mtopology m' closure_of prational = (:padic) /\
                        mtopology m' derived_set_of prational =
                        (:padic) /\
                        (!x y.
                             rational x /\ rational y
                             ==> mdist m'
                                 (padic_of_rational x,
                                  padic_of_rational y) =
                                 qnorm (if prime p then p else 2)
                                 (real_sub x y)) [281]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_PAIR_THM]),4,10,9,8,7,6,94,118,142,175,174,173,172,171,177,280;
                    mspace m' = IMAGE g s /\
                    mdist m' = (\(x,y). mdist m (h x,h y))
                    ==> mcomplete m' /\
                        mspace m' = (:padic) /\
                        mtopology m' closure_of prational = (:padic) /\
                        mtopology m' derived_set_of prational =
                        (:padic) /\
                        (!x y.
                             rational x /\ rational y
                             ==> mdist m'
                                 (padic_of_rational x,
                                  padic_of_rational y) =
                                 qnorm (if prime p then p else 2)
                                 (real_sub x y)) [282]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [FUN_EQ_THM]),4,10,9,8,7,6,94,118,142,175,174,173,172,171,177,281;
                    (is_metric_space
                     (IMAGE g s,(\(x,y). mdist m (h x,h y)))
                     ==> mspace m' = IMAGE g s /\
                         mdist m' = (\(x,y). mdist m (h x,h y)))
                    ==> mcomplete m' /\
                        mspace m' = (:padic) /\
                        mtopology m' closure_of prational = (:padic) /\
                        mtopology m' derived_set_of prational =
                        (:padic) /\
                        (!x y.
                             rational x /\ rational y
                             ==> mdist m'
                                 (padic_of_rational x,
                                  padic_of_rational y) =
                                 qnorm (if prime p then p else 2)
                                 (real_sub x y)) [283]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,10,9,8,7,6,94,118,142,175,174,173,172,171,177,197,282;
                    (is_metric_space
                     (IMAGE g s,(\(x,y). mdist m (h x,h y)))
                     ==> mspace
                         (metric
                         (IMAGE g s,(\(x,y). mdist m (h x,h y)))) =
                         IMAGE g s /\
                         mdist
                         (metric
                         (IMAGE g s,(\(x,y). mdist m (h x,h y)))) =
                         (\(x,y). mdist m (h x,h y)))
                    ==> mcomplete m' /\
                        mspace m' = (:padic) /\
                        mtopology m' closure_of prational = (:padic) /\
                        mtopology m' derived_set_of prational =
                        (:padic) /\
                        (!x y.
                             rational x /\ rational y
                             ==> mdist m'
                                 (padic_of_rational x,
                                  padic_of_rational y) =
                                 qnorm (if prime p then p else 2)
                                 (real_sub x y)) [284]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,10,9,8,7,6,94,118,142,175,174,173,172,171,177,283;
                    mcomplete m' /\
                    mspace m' = (:padic) /\
                    mtopology m' closure_of prational = (:padic) /\
                    mtopology m' derived_set_of prational = (:padic) /\
                    (!x y.
                         rational x /\ rational y
                         ==> mdist m'
                             (padic_of_rational x,padic_of_rational y) =
                             qnorm (if prime p then p else 2)
                             (real_sub x y)) [285]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "IMAGE (g:(real->real)->padic) s";
     parse_term "\\(x,y). mdist m ((h:padic->real->real) x,h y)"] METRIC)),4,10,9,8,7,6,94,118,142,175,174,173,172,171,177,284;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "m':padic metric")),4,10,9,8,7,6,94,118,142,175,174,173,172,171,177,285;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "m' = metric(IMAGE (g:(real->real)->padic) s,\n                   (\\(x,y). mdist m ((h:padic->real->real) x,h y)))")),4,10,9,8,7,6,94,118,142,175,174,173,172,171,176;
                (!x. x IN s ==> h (g x) = x) /\
                ((!y. h y IN s) /\ (!y. g (h y) = y)) /\
                (!x. x IN rational ==> g (f x) = padic_of_rational x) /\
                (!y. y IN prational ==> h y = f (rational_of_padic y))
                ==> (?m.
                         mcomplete m /\
                         mspace m = (:padic) /\
                         mtopology m closure_of prational = (:padic) /\
                         mtopology m derived_set_of prational =
                         (:padic) /\
                         (!x y.
                              rational x /\ rational y
                              ==> mdist m
                                  (padic_of_rational x,
                                   padic_of_rational y) =
                                  qnorm (if prime p then p else 2)
                                  (real_sub x y))) [286]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,10,9,8,7,6,94,118,142,170;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [FORALL_AND_THM; o_THM]),4,10,9,8,7,6,94,118,142,286;
              !f'' g'.
                  (!x. x IN s ==> g' (f'' x) = x) /\
                  (!y. g' y IN s /\ f'' (g' y) = y) /\
                  (!x.
                       x IN rational
                       ==> f'' (f x) = (padic_of_rational o f') (f x)) /\
                  (!y.
                       y IN prational
                       ==> g' y = (f o rational_of_padic) y)
                  ==> (?m.
                           mcomplete m /\
                           mspace m = (:padic) /\
                           mtopology m closure_of prational = (:padic) /\
                           mtopology m derived_set_of prational =
                           (:padic) /\
                           (!x y.
                                rational x /\ rational y
                                ==> mdist m
                                    (padic_of_rational x,
                                     padic_of_rational y) =
                                    qnorm (if prime p then p else 2)
                                    (real_sub x y))) [287]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "g:(real->real)->padic"; parse_term "h:padic->(real->real)"]),4,10,9,8,7,6,94,118,142,169;
              (?f'' g'.
                   (!x. x IN s ==> g' (f'' x) = x) /\
                   (!y. g' y IN s /\ f'' (g' y) = y) /\
                   (!x.
                        x IN IMAGE f rational
                        ==> f'' x = (padic_of_rational o f') x) /\
                   (!y.
                        y IN prational
                        ==> g' y = (f o rational_of_padic) y))
              ==> (?m.
                       mcomplete m /\
                       mspace m = (:padic) /\
                       mtopology m closure_of prational = (:padic) /\
                       mtopology m derived_set_of prational = (:padic) /\
                       (!x y.
                            rational x /\ rational y
                            ==> mdist m
                                (padic_of_rational x,
                                 padic_of_rational y) =
                                qnorm (if prime p then p else 2)
                                (real_sub x y))) [288]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM; FORALL_IN_IMAGE; IN_UNIV]),4,10,9,8,7,6,94,118,142,287;
              (s DIFF IMAGE f rational =_c (:padic) DIFF prational /\
               (!x.
                    x IN IMAGE f rational
                    ==> (padic_of_rational o f') x IN prational /\
                        (f o rational_of_padic)
                        ((padic_of_rational o f') x) =
                        x) /\
               (!y.
                    y IN prational
                    ==> (f o rational_of_padic) y IN IMAGE f rational /\
                        (padic_of_rational o f')
                        ((f o rational_of_padic) y) =
                        y)
               ==> (?f'' g'.
                        (!x. x IN s ==> g' (f'' x) = x) /\
                        (!y. g' y IN s /\ f'' (g' y) = y) /\
                        (!x.
                             x IN IMAGE f rational
                             ==> f'' x = (padic_of_rational o f') x) /\
                        (!y.
                             y IN prational
                             ==> g' y = (f o rational_of_padic) y)))
              ==> (?m.
                       mcomplete m /\
                       mspace m = (:padic) /\
                       mtopology m closure_of prational = (:padic) /\
                       mtopology m derived_set_of prational = (:padic) /\
                       (!x y.
                            rational x /\ rational y
                            ==> mdist m
                                (padic_of_rational x,
                                 padic_of_rational y) =
                                qnorm (if prime p then p else 2)
                                (real_sub x y))) [289]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,10,9,8,7,6,94,118,142,168,288;
              (IMAGE f rational SUBSET s /\
               prational SUBSET (:padic) /\
               s DIFF IMAGE f rational =_c (:padic) DIFF prational /\
               (!x.
                    x IN IMAGE f rational
                    ==> (padic_of_rational o f') x IN prational /\
                        (f o rational_of_padic)
                        ((padic_of_rational o f') x) =
                        x) /\
               (!y.
                    y IN prational
                    ==> (f o rational_of_padic) y IN IMAGE f rational /\
                        (padic_of_rational o f')
                        ((f o rational_of_padic) y) =
                        y)
               ==> (?f'' g'.
                        (!x.
                             x IN s
                             ==> f'' x IN (:padic) /\ g' (f'' x) = x) /\
                        (!y.
                             y IN (:padic)
                             ==> g' y IN s /\ f'' (g' y) = y) /\
                        (!x.
                             x IN IMAGE f rational
                             ==> f'' x = (padic_of_rational o f') x) /\
                        (!y.
                             y IN prational
                             ==> g' y = (f o rational_of_padic) y)))
              ==> (?m.
                       mcomplete m /\
                       mspace m = (:padic) /\
                       mtopology m closure_of prational = (:padic) /\
                       mtopology m derived_set_of prational = (:padic) /\
                       (!x y.
                            rational x /\ rational y
                            ==> mdist m
                                (padic_of_rational x,
                                 padic_of_rational y) =
                                qnorm (if prime p then p else 2)
                                (real_sub x y))) [290]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_UNIV; SUBSET_UNIV]),4,10,9,8,7,6,94,118,142,289;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "padic_of_rational o (f':(real->real)->real)";
     parse_term "(f:real->real->real) o rational_of_padic";
     parse_term "IMAGE (f:real->real->real) rational";
     parse_term "s:(real->real)->bool";
     parse_term "prational";
     parse_term "(:padic)"] EQ_C_BIJECTIONS_EXTEND)),4,10,9,8,7,6,94,118,142,290;
            (?g. !x. x IN rational ==> g (f x) = x)
            ==> (?m.
                     mcomplete m /\
                     mspace m = (:padic) /\
                     mtopology m closure_of prational = (:padic) /\
                     mtopology m derived_set_of prational = (:padic) /\
                     (!x y.
                          rational x /\ rational y
                          ==> mdist m
                              (padic_of_rational x,padic_of_rational y) =
                              qnorm (if prime p then p else 2)
                              (real_sub x y))) [291]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "f':(real->real)->real"))),4,10,9,8,7,6,94,118,141;
            ((!x y.
                  x IN rational /\ y IN rational /\ f x = f y ==> x = y)
             ==> (?g. !x. x IN rational ==> g (f x) = x))
            ==> (?m.
                     mcomplete m /\
                     mspace m = (:padic) /\
                     mtopology m closure_of prational = (:padic) /\
                     mtopology m derived_set_of prational = (:padic) /\
                     (!x y.
                          rational x /\ rational y
                          ==> mdist m
                              (padic_of_rational x,padic_of_rational y) =
                              qnorm (if prime p then p else 2)
                              (real_sub x y))) [292]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,10,9,8,7,6,94,118,119,291;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (fst
     (EQ_IMP_RULE
        (ISPECL [parse_term "f:real->real->real"; parse_term "rational"]
           INJECTIVE_ON_LEFT_INVERSE)))),4,10,9,8,7,6,94,118,292;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(s:(real->real)->bool) =_c (:real)") ASSUME_TAC),4,10,9,8,7,6,94,116,117;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "mtopology (submetric m s) derived_set_of\n                (IMAGE f rational):(real->real)->bool = s")
  ASSUME_TAC),4,10,9,8,7,6,92,93;
    qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),4,5;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (ABBREV_TAC (parse_term "m = funspace rational real_euclidean_metric")),3;
  (?s f.
       s SUBSET
       mspace
       (funspace (mspace (qadic_metric p)) real_euclidean_metric) /\
       mcomplete
       (submetric
        (funspace (mspace (qadic_metric p)) real_euclidean_metric)
       s) /\
       IMAGE f (mspace (qadic_metric p)) SUBSET s /\
       mtopology
       (funspace (mspace (qadic_metric p)) real_euclidean_metric) closure_of
       IMAGE f (mspace (qadic_metric p)) =
       s /\
       (!x y.
            x IN mspace (qadic_metric p) /\
            y IN mspace (qadic_metric p)
            ==> mdist
                (funspace (mspace (qadic_metric p))
                real_euclidean_metric)
                (f x,f y) =
                mdist (qadic_metric p) (x,y)))
  ==> (?m.
           mcomplete m /\
           mspace m = (:padic) /\
           mtopology m closure_of prational = (:padic) /\
           mtopology m derived_set_of prational = (:padic) /\
           (!x y.
                rational x /\ rational y
                ==> mdist m (padic_of_rational x,padic_of_rational y) =
                    qnorm (if prime p then p else 2) (real_sub x y))) [293]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [QADIC_METRIC; LEFT_IMP_EXISTS_THM]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (ISPEC (parse_term "qadic_metric p") METRIC_COMPLETION_EXPLICIT)),293;
|miz})) in
  new_specification ["padic_metric"]
   (REWRITE_RULE[SKOLEM_THM] PADICS_EXIST);;

(* ------------------------------------------------------------------------- *)
(* Extract the individual characteristics.                                   *)
(* ------------------------------------------------------------------------- *)

let MSPACE_PADIC_METRIC = Miz3_inline.prove
 (`!p. mspace(padic_metric p) = (:padic)`,
  ("@binding:Examples/padics.ml:504:4:MSPACE_PADIC_METRIC:0", {miz|!p. (mspace (padic_metric p) = (:padic)) by REWRITE_TAC [padic_metric];
|miz}));;

let MCOMPLETE_PADIC_METRIC = Miz3_inline.prove
 (`!p. mcomplete (padic_metric p)`,
  ("@binding:Examples/padics.ml:508:4:MCOMPLETE_PADIC_METRIC:0", {miz|forall p. mcomplete (padic_metric p) by REWRITE_TAC [padic_metric];
|miz}));;

let padic_topology = new_definition
 `padic_topology p = mtopology (padic_metric p)`;;

let TOPSPACE_PADIC_TOPOLOGY = Miz3_inline.prove
 (`!p. topspace(padic_topology p) = (:padic)`,
  ("@binding:Examples/padics.ml:515:4:TOPSPACE_PADIC_TOPOLOGY:0", {miz|!p. (topspace (padic_topology p) = (:padic)) by REWRITE_TAC [padic_topology; TOPSPACE_MTOPOLOGY; MSPACE_PADIC_METRIC];
|miz}));;

let HAUSDORFF_SPACE_PADIC_TOPOLOGY = Miz3_inline.prove
 (`!p. hausdorff_space (padic_topology p)`,
  ("@binding:Examples/padics.ml:519:4:HAUSDORFF_SPACE_PADIC_TOPOLOGY:0", {miz|forall p. hausdorff_space (padic_topology p) by REWRITE_TAC [padic_topology; HAUSDORFF_SPACE_MTOPOLOGY];
|miz}));;

let CLOSURE_OF_PRATIONAL = Miz3_inline.prove
 (`!p. (padic_topology p) closure_of prational = (:padic)`,
  ("@binding:Examples/padics.ml:523:4:CLOSURE_OF_PRATIONAL:0", {miz|!p. (padic_topology p closure_of prational = (:padic)) by REWRITE_TAC [padic_topology; padic_metric];
|miz}));;

let DERIVED_SET_OF_PRATIONAL = Miz3_inline.prove
 (`!p. (padic_topology p) derived_set_of prational = (:padic)`,
  ("@binding:Examples/padics.ml:527:4:DERIVED_SET_OF_PRATIONAL:0", {miz|!p. (padic_topology p derived_set_of prational = (:padic)) by REWRITE_TAC [padic_topology; padic_metric];
|miz}));;

let pdist = new_definition
 `pdist p = mdist (padic_metric p)`;;

let PDIST_GEN = Miz3_inline.prove
 (`!p q r. rational q /\ rational r
         ==> pdist p (padic_of_rational q,padic_of_rational r) =
             if prime p then qnorm p (q - r) else qnorm 2 (q - r)`,
  ("@binding:Examples/padics.ml:534:4:PDIST_GEN:0", {miz|forall p q r.
    rational q /\ rational r
    ==> pdist p (padic_of_rational q,padic_of_rational r) =
        (if prime p then qnorm p (q - r) else qnorm 2 (q - r)) by (SIMP_TAC [pdist; padic_metric] THEN MESON_TAC []);
|miz}));;

let PDIST = Miz3_inline.prove
 (`!p q r. prime p /\ rational q /\ rational r
           ==> pdist p (padic_of_rational q,padic_of_rational r) =
               qnorm p (q - r)`,
  ("@binding:Examples/padics.ml:540:4:PDIST:0", {miz|!p q r. (prime p /\ rational q /\ rational r
==> pdist p (padic_of_rational q,padic_of_rational r) = qnorm p (q - r)) by SIMP_TAC [PDIST_GEN];
|miz}));;

let PDIST_ALT = Miz3_inline.prove
 (`!p q r. rational q /\ rational r
           ==> pdist p (padic_of_rational q,padic_of_rational r) =
               qnorm (if prime p then p else 2) (q - r)`,
  ("@binding:Examples/padics.ml:546:4:PDIST_ALT:0", {miz|forall p q r.
    rational q /\ rational r
    ==> pdist p (padic_of_rational q,padic_of_rational r) =
        qnorm (if prime p then p else 2) (q - r) by (SIMP_TAC [PDIST_GEN] THEN MESON_TAC []);
|miz}));;

let PDIST_POS_LE = Miz3_inline.prove
 (`!p x y. &0 <= pdist p (x,y)`,
  ("@binding:Examples/padics.ml:552:4:PDIST_POS_LE:0", {miz|forall p x y. &0 <= pdist p (x,y) by SIMP_TAC [pdist; MDIST_POS_LE; MSPACE_PADIC_METRIC; IN_UNIV];
|miz}));;

let PDIST_REFL = Miz3_inline.prove
 (`!p x. pdist p (x,x) = &0`,
  ("@binding:Examples/padics.ml:556:4:PDIST_REFL:0", {miz|forall p x. pdist p (x,x) = &0 by SIMP_TAC [pdist; MDIST_REFL; MSPACE_PADIC_METRIC; IN_UNIV];
|miz}));;

let PDIST_SYM = Miz3_inline.prove
 (`!p x y. pdist p (x,y) = pdist p (y,x)`,
  ("@binding:Examples/padics.ml:560:4:PDIST_SYM:0", {miz|forall p x y. pdist p (x,y) = pdist p (y,x) by SIMP_TAC [pdist; MDIST_SYM; MSPACE_PADIC_METRIC; IN_UNIV];
|miz}));;

let PDIST_EQ_0 = Miz3_inline.prove
 (`!p x y. pdist p (x,y) = &0 <=> x = y`,
  ("@binding:Examples/padics.ml:564:4:PDIST_EQ_0:0", {miz|forall p x y. pdist p (x,y) = &0 <=> x = y by SIMP_TAC [pdist; MDIST_0; MSPACE_PADIC_METRIC; IN_UNIV];
|miz}));;

let PDIST_TRIANGLE = Miz3_inline.prove
 (`!p x y z.
        pdist p (x,z) <= pdist p (x,y) + pdist p (y,z)`,
  ("@binding:Examples/padics.ml:568:4:PDIST_TRIANGLE:0", {miz|forall p x y z. pdist p (x,z) <= pdist p (x,y) + pdist p (y,z) by SIMP_TAC [pdist; MDIST_TRIANGLE; MSPACE_PADIC_METRIC; IN_UNIV];
|miz}));;

let PDIST_ULTRA = Miz3_inline.prove
 (`!p x y z.
        pdist p (x,z) <= max (pdist p (x,y)) (pdist p (y,z))`,
  ("@binding:Examples/padics.ml:573:4:PDIST_ULTRA:0", {miz|forall p x y z. pdist p (x,z) <= max (pdist p (x,y)) (pdist p (y,z))
proof
  let p be num;
  (forall x.
       x IN rational
       ==> (forall x'.
                x' IN rational
                ==> (forall x''.
                         x'' IN rational
                         ==> pdist p
                             (padic_of_rational x,padic_of_rational x'') <=
                             max
                             (pdist p
                             (padic_of_rational x,padic_of_rational x'))
                             (pdist p
                             (padic_of_rational x',padic_of_rational x''))))) /\
  closed_in
  (prod_topology (padic_topology p)
  (prod_topology (padic_topology p) (padic_topology p)))
  {x | x IN
       topspace
       (prod_topology (padic_topology p)
       (prod_topology (padic_topology p) (padic_topology p))) /\
       (\(x,y,z). pdist p (x,z) <= max (pdist p (x,y)) (pdist p (y,z))) x} [sufficient6]
  proof
    thus forall x.
        x IN rational
        ==> (forall x'.
                 x' IN rational
                 ==> (forall x''.
                          x'' IN rational
                          ==> pdist p
                              (padic_of_rational x,padic_of_rational x'') <=
                              max
                              (pdist p
                              (padic_of_rational x,padic_of_rational x'))
                              (pdist p
                              (padic_of_rational x',padic_of_rational x''))))
    proof
      forall x.
          rational x
          ==> (forall x'.
                   rational x'
                   ==> (forall x''.
                            rational x''
                            ==> pdist p
                                (padic_of_rational x,padic_of_rational x'') <=
                                max
                                (pdist p
                                (padic_of_rational x,padic_of_rational x'))
                                (pdist p
                                (padic_of_rational x',padic_of_rational x'')))) [sufficient26]
      proof
        let x be real;
        assume rational x [hyp];
        let x' be real;
        assume rational x' [hyp2];
        let x'' be real;
        assume rational x'' [hyp3];
        (if prime p then qnorm p (x - x'') else qnorm 2 (x - x'')) <=
        max (if prime p then qnorm p (x - x') else qnorm 2 (x - x'))
        (if prime p then qnorm p (x' - x'') else qnorm 2 (x' - x'')) [sufficient27]
        proof
          cases;
          suppose prime p [case_hyp];
            qnorm p (x - x' + x' - x'') = qnorm p (x - x'') [sufficient33] by (AP_TERM_TAC THEN REAL_ARITH_TAC), hyp, hyp2, hyp3, case_hyp;
            (<=) (qnorm p (x - x' + x' - x'')) = (<=) (qnorm p (x - x'')) [sufficient32] by AP_TERM_TAC, sufficient33;
            qnorm p (x - x' + x' - x'') <=
            max (qnorm p (x - x')) (qnorm p (x' - x'')) <=>
            qnorm p (x - x'') <= max (qnorm p (x - x')) (qnorm p (x' - x'')) [sufficient31] by AP_THM_TAC, hyp, hyp2, hyp3, case_hyp, sufficient32;
            qnorm p (x - x' + x' - x'') <=
            max (qnorm p (x - x')) (qnorm p (x' - x''))
            ==> qnorm p (x - x'') <= max (qnorm p (x - x')) (qnorm p (x' - x'')) [sufficient30] by MATCH_MP_TAC EQ_IMP, sufficient31;
            ((rational (x - x' + x' - x'')
              ==> rational (x - x') /\ rational (x' - x''))
             ==> qnorm p (x - x' + x' - x'') <=
                 max (qnorm p (x - x')) (qnorm p (x' - x'')))
            ==> qnorm p (x - x'') <= max (qnorm p (x - x')) (qnorm p (x' - x'')) [sufficient29] by ASM_SIMP_TAC [RATIONAL_CLOSED], hyp, hyp2, hyp3, case_hyp, sufficient30;
            qnorm p (x - x'') <= max (qnorm p (x - x')) (qnorm p (x' - x'')) [sufficient28] by W ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) rand rand) QNORM_ULTRA)) rand) snd), hyp, hyp2, hyp3, case_hyp, sufficient29;
            qnorm p (x - x'') <=
            max (if true then qnorm p (x - x') else qnorm 2 (x - x'))
            (if true then qnorm p (x' - x'') else qnorm 2 (x' - x'')) [reduced] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, case_hyp, sufficient28;
          qed by REWRITE_TAC, case_hyp, reduced;
          suppose ~prime p [case_hyp2];
            qnorm 2 (x - x' + x' - x'') = qnorm 2 (x - x'') [sufficient39] by (AP_TERM_TAC THEN REAL_ARITH_TAC), hyp, hyp2, hyp3, case_hyp2;
            (<=) (qnorm 2 (x - x' + x' - x'')) = (<=) (qnorm 2 (x - x'')) [sufficient38] by AP_TERM_TAC, sufficient39;
            qnorm 2 (x - x' + x' - x'') <=
            max (qnorm 2 (x - x')) (qnorm 2 (x' - x'')) <=>
            qnorm 2 (x - x'') <= max (qnorm 2 (x - x')) (qnorm 2 (x' - x'')) [sufficient37] by AP_THM_TAC, hyp, hyp2, hyp3, case_hyp2, sufficient38;
            qnorm 2 (x - x' + x' - x'') <=
            max (qnorm 2 (x - x')) (qnorm 2 (x' - x''))
            ==> qnorm 2 (x - x'') <= max (qnorm 2 (x - x')) (qnorm 2 (x' - x'')) [sufficient36] by MATCH_MP_TAC EQ_IMP, sufficient37;
            ((rational (x - x' + x' - x'')
              ==> rational (x - x') /\ rational (x' - x''))
             ==> qnorm 2 (x - x' + x' - x'') <=
                 max (qnorm 2 (x - x')) (qnorm 2 (x' - x'')))
            ==> qnorm 2 (x - x'') <= max (qnorm 2 (x - x')) (qnorm 2 (x' - x'')) [sufficient35] by ASM_SIMP_TAC [RATIONAL_CLOSED], hyp, hyp2, hyp3, case_hyp2, sufficient36;
            qnorm 2 (x - x'') <= max (qnorm 2 (x - x')) (qnorm 2 (x' - x'')) [sufficient34] by W ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) rand rand) QNORM_ULTRA)) rand) snd), hyp, hyp2, hyp3, case_hyp2, sufficient35;
            qnorm 2 (x - x'') <=
            max (if false then qnorm p (x - x') else qnorm 2 (x - x'))
            (if false then qnorm p (x' - x'') else qnorm 2 (x' - x'')) [reduced2] by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, case_hyp2, sufficient34;
          qed by REWRITE_TAC, case_hyp2, reduced2;
        end;
      qed by ASM_SIMP_TAC [PDIST_GEN], hyp, hyp2, hyp3, sufficient27;
    qed by REWRITE_TAC [IN], sufficient26;
    thus closed_in
    (prod_topology (padic_topology p)
    (prod_topology (padic_topology p) (padic_topology p)))
    {x | x IN
         topspace
         (prod_topology (padic_topology p)
         (prod_topology (padic_topology p) (padic_topology p))) /\
         (\(x,y,z). pdist p (x,z) <= max (pdist p (x,y)) (pdist p (y,z))) x}
    proof
      exists top'.
          continuous_map
          (prod_topology (padic_topology p)
           (prod_topology (padic_topology p) (padic_topology p)),
           top')
          (\x.
               max (pdist p (FST x,FST (SND x)))
               (pdist p (FST (SND x),SND (SND x))) -
               pdist p (FST x,SND (SND x))) /\
          closed_in top' {t | &0 <= t} [sufficient9]
      proof
        take euclideanreal;
        thus continuous_map
        (prod_topology (padic_topology p)
         (prod_topology (padic_topology p) (padic_topology p)),
         euclideanreal)
        (\x.
             max (pdist p (FST x,FST (SND x)))
             (pdist p (FST (SND x),SND (SND x))) -
             pdist p (FST x,SND (SND x)))
        proof
          continuous_map
          (prod_topology (padic_topology p)
           (prod_topology (padic_topology p) (padic_topology p)),
           euclideanreal)
          (\x.
               max (pdist p (FST x,FST (SND x)))
               (pdist p (FST (SND x),SND (SND x)))) /\
          continuous_map
          (prod_topology (padic_topology p)
           (prod_topology (padic_topology p) (padic_topology p)),
           euclideanreal)
          (\x. pdist p (FST x,SND (SND x))) [sufficient10]
          proof
            thus continuous_map
            (prod_topology (padic_topology p)
             (prod_topology (padic_topology p) (padic_topology p)),
             euclideanreal)
            (\x.
                 max (pdist p (FST x,FST (SND x)))
                 (pdist p (FST (SND x),SND (SND x))))
            proof
              continuous_map
              (prod_topology (padic_topology p)
               (prod_topology (padic_topology p) (padic_topology p)),
               euclideanreal)
              (\x. pdist p (FST x,FST (SND x))) [first]
              proof
                exists top2.
                    continuous_map
                    (prod_topology (padic_topology p)
                     (prod_topology (padic_topology p) (padic_topology p)),
                     prod_topology (padic_topology p) top2)
                    SND [sufficient20] by MESON_TAC [CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND];
                continuous_map
                (prod_topology (padic_topology p)
                 (prod_topology (padic_topology p) (padic_topology p)),
                 padic_topology p)
                (\x. FST (SND x)) [sufficient19] by REPEAT
                  (orelse_ (MATCH_MP_TAC CONTINUOUS_MAP_FST_OF)
                     (MATCH_MP_TAC CONTINUOUS_MAP_SND_OF)), sufficient20;
                continuous_map
                (prod_topology (padic_topology p)
                 (prod_topology (padic_topology p) (padic_topology p)),
                 padic_topology p)
                FST /\
                continuous_map
                (prod_topology (padic_topology p)
                 (prod_topology (padic_topology p) (padic_topology p)),
                 padic_topology p)
                (\x. FST (SND x)) [sufficient18] by REWRITE_TAC [CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND], sufficient19;
                continuous_map
                (prod_topology (padic_topology p)
                 (prod_topology (padic_topology p) (padic_topology p)),
                 mtopology (padic_metric p))
                FST /\
                continuous_map
                (prod_topology (padic_topology p)
                 (prod_topology (padic_topology p) (padic_topology p)),
                 mtopology (padic_metric p))
                (\x. FST (SND x)) [sufficient17] by REWRITE_TAC [GSYM padic_topology], sufficient18;
                continuous_map
                (prod_topology (padic_topology p)
                 (prod_topology (padic_topology p) (padic_topology p)),
                 euclideanreal)
                (\x. mdist (padic_metric p) (FST x,FST (SND x))) [sufficient16] by MATCH_MP_TAC CONTINUOUS_MAP_MDIST, sufficient17;
              qed by PURE_REWRITE_TAC [pdist], sufficient16;
              continuous_map
              (prod_topology (padic_topology p)
               (prod_topology (padic_topology p) (padic_topology p)),
               euclideanreal)
              (\x. pdist p (FST (SND x),SND (SND x))) [second]
              proof
                continuous_map
                (prod_topology (padic_topology p)
                 (prod_topology (padic_topology p) (padic_topology p)),
                 padic_topology p)
                (\x. FST (SND x)) /\
                continuous_map
                (prod_topology (padic_topology p)
                 (prod_topology (padic_topology p) (padic_topology p)),
                 padic_topology p)
                (\x. SND (SND x)) [sufficient23]
                proof
                  thus continuous_map
                  (prod_topology (padic_topology p)
                   (prod_topology (padic_topology p) (padic_topology p)),
                   padic_topology p)
                  (\x. FST (SND x))
                  proof
                    exists top2.
                        continuous_map
                        (prod_topology (padic_topology p)
                         (prod_topology (padic_topology p) (padic_topology p)),
                         prod_topology (padic_topology p) top2)
                        SND [sufficient25] by MESON_TAC [CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND];
                  qed by REPEAT
                    (orelse_ (MATCH_MP_TAC CONTINUOUS_MAP_FST_OF)
                       (MATCH_MP_TAC CONTINUOUS_MAP_SND_OF)), sufficient25;
                  thus continuous_map
                  (prod_topology (padic_topology p)
                   (prod_topology (padic_topology p) (padic_topology p)),
                   padic_topology p)
                  (\x. SND (SND x))
                  proof
                    exists top1.
                        continuous_map
                        (prod_topology (padic_topology p)
                         (prod_topology (padic_topology p) (padic_topology p)),
                         prod_topology top1 (padic_topology p))
                        SND [sufficient24] by MESON_TAC [CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND];
                  qed by REPEAT
                    (orelse_ (MATCH_MP_TAC CONTINUOUS_MAP_FST_OF)
                       (MATCH_MP_TAC CONTINUOUS_MAP_SND_OF)), sufficient24;
                end;
                continuous_map
                (prod_topology (padic_topology p)
                 (prod_topology (padic_topology p) (padic_topology p)),
                 mtopology (padic_metric p))
                (\x. FST (SND x)) /\
                continuous_map
                (prod_topology (padic_topology p)
                 (prod_topology (padic_topology p) (padic_topology p)),
                 mtopology (padic_metric p))
                (\x. SND (SND x)) [sufficient22] by REWRITE_TAC [GSYM padic_topology], sufficient23;
                continuous_map
                (prod_topology (padic_topology p)
                 (prod_topology (padic_topology p) (padic_topology p)),
                 euclideanreal)
                (\x. mdist (padic_metric p) (FST (SND x),SND (SND x))) [sufficient21] by MATCH_MP_TAC CONTINUOUS_MAP_MDIST, sufficient22;
              qed by PURE_REWRITE_TAC [pdist], sufficient21;
            qed by TRY (then_ (MATCH_MP_TAC CONTINUOUS_MAP_REAL_MAX) CONJ_TAC), first, second;
            thus continuous_map
            (prod_topology (padic_topology p)
             (prod_topology (padic_topology p) (padic_topology p)),
             euclideanreal)
            (\x. pdist p (FST x,SND (SND x)))
            proof
              exists top1.
                  continuous_map
                  (prod_topology (padic_topology p)
                   (prod_topology (padic_topology p) (padic_topology p)),
                   prod_topology top1 (padic_topology p))
                  SND [sufficient15] by MESON_TAC [CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND];
              continuous_map
              (prod_topology (padic_topology p)
               (prod_topology (padic_topology p) (padic_topology p)),
               padic_topology p)
              (\x. SND (SND x)) [sufficient14] by REPEAT
                (orelse_ (MATCH_MP_TAC CONTINUOUS_MAP_FST_OF)
                   (MATCH_MP_TAC CONTINUOUS_MAP_SND_OF)), sufficient15;
              continuous_map
              (prod_topology (padic_topology p)
               (prod_topology (padic_topology p) (padic_topology p)),
               padic_topology p)
              FST /\
              continuous_map
              (prod_topology (padic_topology p)
               (prod_topology (padic_topology p) (padic_topology p)),
               padic_topology p)
              (\x. SND (SND x)) [sufficient13] by REWRITE_TAC [CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND], sufficient14;
              continuous_map
              (prod_topology (padic_topology p)
               (prod_topology (padic_topology p) (padic_topology p)),
               mtopology (padic_metric p))
              FST /\
              continuous_map
              (prod_topology (padic_topology p)
               (prod_topology (padic_topology p) (padic_topology p)),
               mtopology (padic_metric p))
              (\x. SND (SND x)) [sufficient12] by REWRITE_TAC [GSYM padic_topology], sufficient13;
              continuous_map
              (prod_topology (padic_topology p)
               (prod_topology (padic_topology p) (padic_topology p)),
               euclideanreal)
              (\x. mdist (padic_metric p) (FST x,SND (SND x))) [sufficient11] by MATCH_MP_TAC CONTINUOUS_MAP_MDIST, sufficient12;
            qed by PURE_REWRITE_TAC [pdist], sufficient11;
          end;
        qed by MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB, sufficient10;
        thus closed_in euclideanreal {t | &0 <= t} by REWRITE_TAC [GSYM REAL_CLOSED_IN; GSYM real_ge; REAL_CLOSED_HALFSPACE_GE];
      end;
      closed_in
      (prod_topology (padic_topology p)
      (prod_topology (padic_topology p) (padic_topology p)))
      {x | x IN
           topspace
           (prod_topology (padic_topology p)
           (prod_topology (padic_topology p) (padic_topology p))) /\
           max (pdist p (FST x,FST (SND x)))
           (pdist p (FST (SND x),SND (SND x))) -
           pdist p (FST x,SND (SND x)) IN
           {t | &0 <= t}} [sufficient8] by MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE, sufficient9;
      closed_in
      (prod_topology (padic_topology p)
      (prod_topology (padic_topology p) (padic_topology p)))
      {x | x IN
           topspace
           (prod_topology (padic_topology p)
           (prod_topology (padic_topology p) (padic_topology p))) /\
           (\(x,y,z).
                &0 <= max (pdist p (x,y)) (pdist p (y,z)) - pdist p (x,z))
           x} [sufficient7] by exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"!p. (\\\\(x,y,z). &0 <= f x y z) p <=>\\n         f (FST p) (FST(SND p)) (SND(SND p)) IN {t | &0 <= t}\"),\n      (REWRITE_TAC [FORALL_PAIR_THM; IN_ELIM_THM])) in\nPURE_REWRITE_TAC [lemma]", sufficient8;
    qed by ONCE_REWRITE_TAC [GSYM REAL_SUB_LE], sufficient7;
  end;
  (forall x y z.
       x IN IMAGE padic_of_rational rational /\
       y IN IMAGE padic_of_rational rational /\
       z IN IMAGE padic_of_rational rational
       ==> pdist p (x,z) <= max (pdist p (x,y)) (pdist p (y,z))) /\
  closed_in
  (prod_topology (padic_topology p)
  (prod_topology (padic_topology p) (padic_topology p)))
  {x | x IN
       topspace
       (prod_topology (padic_topology p)
       (prod_topology (padic_topology p) (padic_topology p))) /\
       (\(x,y,z). pdist p (x,z) <= max (pdist p (x,y)) (pdist p (y,z))) x} [sufficient5] by REWRITE_TAC [RIGHT_FORALL_IMP_THM; IMP_CONJ; FORALL_IN_IMAGE], sufficient6;
  (forall x y z.
       x IN prational /\ y IN prational /\ z IN prational
       ==> pdist p (x,z) <= max (pdist p (x,y)) (pdist p (y,z))) /\
  closed_in
  (prod_topology (padic_topology p)
  (prod_topology (padic_topology p) (padic_topology p)))
  {x | x IN
       topspace
       (prod_topology (padic_topology p)
       (prod_topology (padic_topology p) (padic_topology p))) /\
       (\(x,y,z). pdist p (x,z) <= max (pdist p (x,y)) (pdist p (y,z))) x} [sufficient4] by REWRITE_TAC [GSYM IMAGE_PADIC_OF_RATIONAL_RATIONAL], sufficient5;
  ((forall p1 p1' p2.
        p1 IN prational /\ p1' IN prational /\ p2 IN prational
        ==> pdist p (p1,p2) <= max (pdist p (p1,p1')) (pdist p (p1',p2))) /\
   closed_in
   (prod_topology (padic_topology p)
   (prod_topology (padic_topology p) (padic_topology p)))
   {x | x IN
        topspace
        (prod_topology (padic_topology p)
        (prod_topology (padic_topology p) (padic_topology p))) /\
        (\(x,y,z). pdist p (x,z) <= max (pdist p (x,y)) (pdist p (y,z)))
        x}
   ==> (forall p1 p1' p2.
            pdist p (p1,p2) <= max (pdist p (p1,p1')) (pdist p (p1',p2))))
  ==> (forall x y z.
           pdist p (x,z) <= max (pdist p (x,y)) (pdist p (y,z))) [sufficient3] by DISCH_THEN MATCH_MP_TAC, sufficient4;
  ((forall p1 p1' p2.
        p1 IN prational /\ p1' IN prational /\ p2 IN prational
        ==> pdist p (p1,p2) <= max (pdist p (p1,p1')) (pdist p (p1',p2))) /\
   closed_in
   (prod_topology (padic_topology p)
   (prod_topology (padic_topology p) (padic_topology p)))
   {x | x IN
        topspace
        (prod_topology (padic_topology p)
        (prod_topology (padic_topology p) (padic_topology p))) /\
        (\(x,y,z). pdist p (x,z) <= max (pdist p (x,y)) (pdist p (y,z)))
        x}
   ==> (forall p1 p1' p2.
            p1 IN padic_topology p closure_of prational /\
            p1' IN padic_topology p closure_of prational /\
            p2 IN padic_topology p closure_of prational
            ==> pdist p (p1,p2) <=
                max (pdist p (p1,p1')) (pdist p (p1',p2))))
  ==> (forall x y z.
           pdist p (x,z) <= max (pdist p (x,y)) (pdist p (y,z))) [sufficient2] by REWRITE_TAC [CLOSURE_OF_PRATIONAL; IN_UNIV], sufficient3;
  ((forall x.
        x IN prational CROSS prational CROSS prational
        ==> (\(x,y,z).
                 pdist p (x,z) <= max (pdist p (x,y)) (pdist p (y,z)))
            x) /\
   closed_in
   (prod_topology (padic_topology p)
   (prod_topology (padic_topology p) (padic_topology p)))
   {x | x IN
        topspace
        (prod_topology (padic_topology p)
        (prod_topology (padic_topology p) (padic_topology p))) /\
        (\(x,y,z). pdist p (x,z) <= max (pdist p (x,y)) (pdist p (y,z)))
        x}
   ==> (forall x.
            x IN
            prod_topology (padic_topology p)
            (prod_topology (padic_topology p) (padic_topology p)) closure_of
            prational CROSS prational CROSS prational
            ==> (\(x,y,z).
                     pdist p (x,z) <= max (pdist p (x,y)) (pdist p (y,z)))
                x))
  ==> (forall x y z.
           pdist p (x,z) <= max (pdist p (x,y)) (pdist p (y,z))) [sufficient] by REWRITE_TAC [FORALL_PAIR_THM; IN_CROSS; CLOSURE_OF_CROSS], sufficient2;
qed by MP_TAC
  (ISPECL
     [`prod_topology (padic_topology p)
                   (prod_topology (padic_topology p) (padic_topology p))`;
     `\(x,y,z). pdist p (x,z)
               <= max (pdist p (x,y)) (pdist p (y,z))`;
     `prational CROSS prational CROSS prational`]
     FORALL_IN_CLOSURE_OF), sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Extend addition and multiplication operations from the rationals.         *)
(* Also introduce a few natural derived operations.                          *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_PADIC_ADDITION,PADIC_ADD_OF_RATIONAL =
  let lemma = Miz3_inline.prove
   (`!p x y. cauchy_in (qadic_metric p) x /\ cauchy_in (qadic_metric p) y
           ==> cauchy_in (qadic_metric p) (\n. x n + y n)`,
    ("@binding:Examples/padics.ml:620:14:__miz3_local_30015:0", {miz|forall p x y.
    cauchy_in (qadic_metric p) x /\ cauchy_in (qadic_metric p) y
    ==> cauchy_in (qadic_metric p) (\n. x n + y n)
proof
  let p be num;
  forall x y.
      ((forall n. x n IN rational) /\
       (forall e.
            &0 < e
            ==> (exists (N :num).
                     forall n n'.
                         (N :num) <= n /\ (N :num) <= n'
                         ==> qnorm (if prime p then p else 2)
                             (x n - x n') <
                             e))) /\
      (forall n. y n IN rational) /\
      (forall e.
           &0 < e
           ==> (exists (N :num).
                    forall n n'.
                        (N :num) <= n /\ (N :num) <= n'
                        ==> qnorm (if prime p then p else 2) (y n - y n') <
                            e))
      ==> (forall n. x n + y n IN rational) /\
          (forall e.
               &0 < e
               ==> (exists (N :num).
                        forall n n'.
                            (N :num) <= n /\ (N :num) <= n'
                            ==> qnorm (if prime p then p else 2)
                                ((x n + y n) - (x n' + y n')) <
                                e)) [sufficient4]
  proof
    set p' = if prime p then p else 2 [definition];
    (if prime p then p else 2) = p' [fold] by SYM, definition;
    prime p' [first] by ASM_MESON_TAC [PRIME_2], fold;
    prime p'
    ==> (forall x y.
             ((forall n. x n IN rational) /\
              (forall e.
                   &0 < e
                   ==> (exists (N :num).
                            forall n n'.
                                (N :num) <= n /\ (N :num) <= n'
                                ==> qnorm p' (x n - x n') < e))) /\
             (forall n. y n IN rational) /\
             (forall e.
                  &0 < e
                  ==> (exists (N :num).
                           forall n n'.
                               (N :num) <= n /\ (N :num) <= n'
                               ==> qnorm p' (y n - y n') < e))
             ==> (forall n. x n + y n IN rational) /\
                 (forall e.
                      &0 < e
                      ==> (exists (N :num).
                               forall n n'.
                                   (N :num) <= n /\ (N :num) <= n'
                                   ==> qnorm p'
                                       ((x n + y n) - (x n' + y n')) <
                                       e))) [second]
    proof
      now [sufficient7]
        let p be num;
        thus prime p
        ==> (forall x y.
                 ((forall n. x n IN rational) /\
                  (forall e.
                       &0 < e
                       ==> (exists (N :num).
                                forall n n'.
                                    (N :num) <= n /\ (N :num) <= n'
                                    ==> qnorm p (x n - x n') < e))) /\
                 (forall n. y n IN rational) /\
                 (forall e.
                      &0 < e
                      ==> (exists (N :num).
                               forall n n'.
                                   (N :num) <= n /\ (N :num) <= n'
                                   ==> qnorm p (y n - y n') < e))
                 ==> (forall n. x n + y n IN rational) /\
                     (forall e.
                          &0 < e
                          ==> (exists (N :num).
                                   forall n n'.
                                       (N :num) <= n /\ (N :num) <= n'
                                       ==> qnorm p
                                           ((x n + y n) - (x n' + y n')) <
                                           e)))
        proof
          assume prime p [hyp];
          forall x y.
              ((forall n. rational (x n)) /\
               (forall e.
                    &0 < e
                    ==> (exists (N :num).
                             forall n n'.
                                 (N :num) <= n /\ (N :num) <= n'
                                 ==> qnorm p (x n - x n') < e))) /\
              (forall n. rational (y n)) /\
              (forall e.
                   &0 < e
                   ==> (exists (N :num).
                            forall n n'.
                                (N :num) <= n /\ (N :num) <= n'
                                ==> qnorm p (y n - y n') < e))
              ==> (forall n. rational (x n + y n)) /\
                  (forall e.
                       &0 < e
                       ==> (exists (N :num).
                                forall n n'.
                                    (N :num) <= n /\ (N :num) <= n'
                                    ==> qnorm p ((x n + y n) - (x n' + y n')) < e)) [sufficient8]
          proof
            let x y be num->real;
            assume ((forall n. rational (x n)) /\
             (forall e.
                  &0 < e
                  ==> (exists N.
                           forall n n'.
                               N <= n /\ N <= n' ==> qnorm p (x n - x n') < e))) /\
            (forall n. rational (y n)) /\
            (forall e.
                 &0 < e
                 ==> (exists N.
                          forall n n'.
                              N <= n /\ N <= n' ==> qnorm p (y n - y n') < e)) [hyp2];
            forall n. rational (x n) [part] by MESON_TAC, hyp2;
            forall e.
                &0 < e
                ==> (exists N.
                         forall n n'.
                             N <= n /\ N <= n' ==> qnorm p (x n - x n') < e) [part2] by MESON_TAC, hyp2;
            forall n. rational (y n) [part3] by MESON_TAC, hyp2;
            forall e.
                &0 < e
                ==> (exists N.
                         forall n n'.
                             N <= n /\ N <= n' ==> qnorm p (y n - y n') < e) [part4] by MESON_TAC, hyp2;
            forall e.
                &0 < e
                ==> (exists N.
                         forall n n'.
                             N <= n /\ N <= n'
                             ==> qnorm p ((x n + y n) - (x n' + y n')) < e) [sufficient9]
            proof
              let e be real;
              assume &0 < e [hyp3];
              now [sufficient12]
                let M be num;
                thus (forall n n'. M <= n /\ M <= n' ==> qnorm p (x n - x n') < e)
                ==> (forall N.
                         (forall n n'. N <= n /\ N <= n' ==> qnorm p (y n - y n') < e)
                         ==> (exists N.
                                  forall n n'.
                                      N <= n /\ N <= n'
                                      ==> qnorm p ((x n + y n) - (x n' + y n')) < e))
                proof
                  assume forall n n'. M <= n /\ M <= n' ==> qnorm p (x n - x n') < e [hyp4];
                  let N be num;
                  assume forall n n'. N <= n /\ N <= n' ==> qnorm p (y n - y n') < e [hyp5];
                  take MAX M N;
                  forall n n'.
                      (M <= n /\ N <= n) /\ M <= n' /\ N <= n'
                      ==> qnorm p ((x n + y n) - (x n' + y n')) < e [sufficient13]
                  proof
                    let n n' be num;
                    assume (M <= n /\ N <= n) /\ M <= n' /\ N <= n' [hyp6];
                    M <= n [part5] by MESON_TAC, hyp6;
                    N <= n [part6] by MESON_TAC, hyp6;
                    M <= n' [part7] by MESON_TAC, hyp6;
                    N <= n' [part8] by MESON_TAC, hyp6;
                    qnorm p (x n - x n') < e /\ qnorm p (y n - y n') < e [sufficient17] by ASM_SIMP_TAC [], hyp, part, part3, hyp3, hyp4, hyp5, part5, part6, part7, part8;
                    qnorm p (x n - x n' + y n - y n') <=
                    max (qnorm p (x n - x n')) (qnorm p (y n - y n'))
                    ==> qnorm p (x n - x n' + y n - y n') < e [sufficient16] by MATCH_MP_TAC
                      (REAL_ARITH `a < e /\ b < e ==> x <= max a b ==> x < e`), sufficient17;
                    ((rational (x n - x n' + y n - y n')
                      ==> rational (x n - x n') /\ rational (y n - y n'))
                     ==> qnorm p (x n - x n' + y n - y n') <=
                         max (qnorm p (x n - x n')) (qnorm p (y n - y n')))
                    ==> qnorm p (x n - x n' + y n - y n') < e [sufficient15] by ASM_SIMP_TAC [RATIONAL_CLOSED], hyp, part, part3, hyp3, hyp4, hyp5, part5, part6, part7, part8, sufficient16;
                    qnorm p (x n - x n' + y n - y n') < e [sufficient14] by W
                      ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) lhand rand) QNORM_ULTRA)) lhand) snd), hyp, part, part3, hyp3, hyp4, hyp5, part5, part6, part7, part8, sufficient15;
                  qed by REWRITE_TAC
                    [REAL_ARITH `(x + y) - (x' + y'):real = (x - x') + (y - y')`], sufficient14;
                qed by REWRITE_TAC [ARITH_RULE `MAX M N <= n <=> M <= n /\ N <= n`], sufficient13;
              end;
              forall N.
                  (forall n n'. N <= n /\ N <= n' ==> qnorm p (x n - x n') < e)
                  ==> (forall N.
                           (forall n n'.
                                N <= n /\ N <= n' ==> qnorm p (y n - y n') < e)
                           ==> (exists N.
                                    forall n n'.
                                        N <= n /\ N <= n'
                                        ==> qnorm p ((x n + y n) - (x n' + y n')) < e)) [sufficient11] by X_GEN_TAC `M:num`, hyp, part, part3, hyp3, sufficient12;
              (&0 < e
               ==> (exists N.
                        forall n n'. N <= n /\ N <= n' ==> qnorm p (x n - x n') < e))
              ==> (&0 < e
                   ==> (exists N.
                            forall n n'.
                                N <= n /\ N <= n' ==> qnorm p (y n - y n') < e))
              ==> (exists N.
                       forall n n'.
                           N <= n /\ N <= n'
                           ==> qnorm p ((x n + y n) - (x n' + y n')) < e) [sufficient10] by ASM_REWRITE_TAC [LEFT_IMP_EXISTS_THM], hyp, part, part3, hyp3, sufficient11;
            qed by REPEAT (FIRST_X_ASSUM ((o) MP_TAC (SPEC `e:real`))), hyp, part, part2, part3, part4, hyp3, sufficient10;
          qed by ASM_SIMP_TAC [RATIONAL_CLOSED], hyp, part, part2, part3, part4, sufficient9;
        qed by REWRITE_TAC [IN], sufficient8;
      end;
      forall p'.
          prime p'
          ==> (forall x y.
                   ((forall n. x n IN rational) /\
                    (forall e.
                         &0 < e
                         ==> (exists (N :num).
                                  forall n n'.
                                      (N :num) <= n /\ (N :num) <= n'
                                      ==> qnorm p' (x n - x n') < e))) /\
                   (forall n. y n IN rational) /\
                   (forall e.
                        &0 < e
                        ==> (exists (N :num).
                                 forall n n'.
                                     (N :num) <= n /\ (N :num) <= n'
                                     ==> qnorm p' (y n - y n') < e))
                   ==> (forall n. x n + y n IN rational) /\
                       (forall e.
                            &0 < e
                            ==> (exists (N :num).
                                     forall n n'.
                                         (N :num) <= n /\ (N :num) <= n'
                                         ==> qnorm p'
                                             ((x n + y n) - (x n' + y n')) <
                                             e))) [sufficient6] by X_GEN_TAC `p:num`, sufficient7;
      forall p'.
          prime p'
          ==> (forall x y.
                   ((forall n. x n IN rational) /\
                    (forall e.
                         &0 < e
                         ==> (exists (N :num).
                                  forall n n'.
                                      (N :num) <= n /\ (N :num) <= n'
                                      ==> qnorm p' (x n - x n') < e))) /\
                   (forall n. y n IN rational) /\
                   (forall e.
                        &0 < e
                        ==> (exists (N :num).
                                 forall n n'.
                                     (N :num) <= n /\ (N :num) <= n'
                                     ==> qnorm p' (y n - y n') < e))
                   ==> (forall n. x n + y n IN rational) /\
                       (forall e.
                            &0 < e
                            ==> (exists (N :num).
                                     forall n n'.
                                         (N :num) <= n /\ (N :num) <= n'
                                         ==> qnorm p'
                                             ((x n + y n) - (x n' + y n')) <
                                             e))) [sufficient5] by POP_ASSUM_LIST (K ALL_TAC), fold, sufficient6;
    qed by SPEC_TAC (`p':num`, `p':num`), fold, sufficient5;
    forall x y.
        ((forall n. x n IN rational) /\
         (forall e.
              &0 < e
              ==> (exists (N :num).
                       forall n n'.
                           (N :num) <= n /\ (N :num) <= n'
                           ==> qnorm p' (x n - x n') < e))) /\
        (forall n. y n IN rational) /\
        (forall e.
             &0 < e
             ==> (exists (N :num).
                      forall n n'.
                          (N :num) <= n /\ (N :num) <= n'
                          ==> qnorm p' (y n - y n') < e))
        ==> (forall n. x n + y n IN rational) /\
            (forall e.
                 &0 < e
                 ==> (exists (N :num).
                          forall n n'.
                              (N :num) <= n /\ (N :num) <= n'
                              ==> qnorm p' ((x n + y n) - (x n' + y n')) <
                                  e)) [result] by SUBGOAL_THEN `prime p'` MP_TAC, fold, first, second;
  qed by SUBS, definition, result;
  forall x y.
      ((forall n. x n IN rational) /\
       (forall e.
            &0 < e
            ==> (exists (N :num).
                     forall n n'.
                         (N :num) <= n /\ (N :num) <= n'
                         ==> (if prime p then qnorm p else qnorm 2)
                             (x n - x n') <
                             e))) /\
      (forall n. y n IN rational) /\
      (forall e.
           &0 < e
           ==> (exists (N :num).
                    forall n n'.
                        (N :num) <= n /\ (N :num) <= n'
                        ==> (if prime p then qnorm p else qnorm 2)
                            (y n - y n') <
                            e))
      ==> (forall n. x n + y n IN rational) /\
          (forall e.
               &0 < e
               ==> (exists (N :num).
                        forall n n'.
                            (N :num) <= n /\ (N :num) <= n'
                            ==> (if prime p then qnorm p else qnorm 2)
                                ((x n + y n) - (x n' + y n')) <
                                e)) [sufficient3] by ONCE_REWRITE_TAC [GSYM COND_RAND], sufficient4;
  (((!) :((num->real)->bool)->bool)
   (\(x :num->real).
    (((!) :((num->real)->bool)->bool)
     (\(y :num->real).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            (((!) :(num->bool)->bool)
             (\(n :num).
              ((((IN) :real->(real->bool)->bool)
                ((x :num->real) (n :num))) (rational :real->bool)))))
           (((!) :(real->bool)->bool)
            (\(e :real).
             ((((==>) :bool->bool->bool)
               (((real_lt :real->real->bool)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) (_0 :num)))) (e :real)))
              (((?) :(num->bool)->bool)
               (\(N :num).
                (((!) :(num->bool)->bool)
                 (\(n :num).
                  (((!) :(num->bool)->bool)
                   (\(n' :num).
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((<=) :num->num->bool) (N :num)) (n :num)))
                       ((((<=) :num->num->bool) (N :num)) (n' :num))))
                     (((real_lt :real->real->bool)
                       (((((COND :bool->(real->real)->(real->real)->real->real)
                           ((prime :num->bool) (p :num)))
                          (\(_1038841 :real).
                           (((qnorm :num->real->real) (p :num))
                            (_1038841 :real))))
                         ((qnorm :num->real->real)
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        (((real_sub :real->real->real)
                          ((x :num->real) (n :num)))
                         ((x :num->real) (n' :num))))) (e :real))))))))))))))
         ((((/\) :bool->bool->bool)
           (((!) :(num->bool)->bool)
            (\(n :num).
             ((((IN) :real->(real->bool)->bool)
               ((y :num->real) (n :num))) (rational :real->bool)))))
          (((!) :(real->bool)->bool)
           (\(e :real).
            ((((==>) :bool->bool->bool)
              (((real_lt :real->real->bool)
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) (_0 :num)))) (e :real)))
             (((?) :(num->bool)->bool)
              (\(N :num).
               (((!) :(num->bool)->bool)
                (\(n :num).
                 (((!) :(num->bool)->bool)
                  (\(n' :num).
                   ((((==>) :bool->bool->bool)
                     ((((/\) :bool->bool->bool)
                       ((((<=) :num->num->bool) (N :num)) (n :num)))
                      ((((<=) :num->num->bool) (N :num)) (n' :num))))
                    (((real_lt :real->real->bool)
                      (((((COND :bool->(real->real)->(real->real)->real->real)
                          ((prime :num->bool) (p :num)))
                         (\(_1038843 :real).
                          (((qnorm :num->real->real) (p :num))
                           (_1038843 :real))))
                        ((qnorm :num->real->real)
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       (((real_sub :real->real->real)
                         ((y :num->real) (n :num)))
                        ((y :num->real) (n' :num))))) (e :real)))))))))))))))
       ((((/\) :bool->bool->bool)
         (((!) :(num->bool)->bool)
          (\(n :num).
           ((((IN) :real->(real->bool)->bool)
             (((real_add :real->real->real) ((x :num->real) (n :num)))
              ((y :num->real) (n :num)))) (rational :real->bool)))))
        (((!) :(real->bool)->bool)
         (\(e :real).
          ((((==>) :bool->bool->bool)
            (((real_lt :real->real->bool)
              ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
             (e :real)))
           (((?) :(num->bool)->bool)
            (\(N :num).
             (((!) :(num->bool)->bool)
              (\(n :num).
               (((!) :(num->bool)->bool)
                (\(n' :num).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((<=) :num->num->bool) (N :num)) (n :num)))
                    ((((<=) :num->num->bool) (N :num)) (n' :num))))
                  (((real_lt :real->real->bool)
                    (((((COND :bool->(real->real)->(real->real)->real->real)
                        ((prime :num->bool) (p :num)))
                       (\(_1038845 :real).
                        (((qnorm :num->real->real) (p :num))
                         (_1038845 :real))))
                      ((qnorm :num->real->real)
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     (((real_sub :real->real->real)
                       (((real_add :real->real->real)
                         ((x :num->real) (n :num)))
                        ((y :num->real) (n :num))))
                      (((real_add :real->real->real)
                        ((x :num->real) (n' :num)))
                       ((y :num->real) (n' :num)))))) (e :real)))))))))))))))))) [sufficient2] by REWRITE_TAC [ETA_AX], sufficient3;
  forall x y.
      ((forall n. x n IN rational) /\
       (forall e.
            &0 < e
            ==> (exists (N :num).
                     forall n n'.
                         (N :num) <= n /\ (N :num) <= n'
                         ==> (if prime p
                              then qnorm p (x n - x n')
                              else qnorm 2 (x n - x n')) <
                             e))) /\
      (forall n. y n IN rational) /\
      (forall e.
           &0 < e
           ==> (exists (N :num).
                    forall n n'.
                        (N :num) <= n /\ (N :num) <= n'
                        ==> (if prime p
                             then qnorm p (y n - y n')
                             else qnorm 2 (y n - y n')) <
                            e))
      ==> (forall n. x n + y n IN rational) /\
          (forall e.
               &0 < e
               ==> (exists (N :num).
                        forall n n'.
                            (N :num) <= n /\ (N :num) <= n'
                            ==> (if prime p
                                 then qnorm p
                                      ((x n + y n) - (x n' + y n'))
                                 else qnorm 2
                                      ((x n + y n) - (x n' + y n'))) <
                                e)) [sufficient] by ONCE_REWRITE_TAC [GSYM COND_RATOR], sufficient2;
qed by REWRITE_TAC [cauchy_in; QADIC_METRIC], sufficient;
|miz})) in
  let padic_addition_exists = Miz3_inline.prove
   (`!p. ?plus.
        continuous_map
         (prod_topology (padic_topology p) (padic_topology p),padic_topology p)
         (\(a,b). plus a b) /\
        !x y. rational x /\ rational y
              ==> plus (padic_of_rational x) (padic_of_rational y) =
                  padic_of_rational (x + y)`,
    ("@binding:Examples/padics.ml:643:30:__miz3_local_31337:0", {miz|!p.
    ?plus.
        continuous_map
        (prod_topology (padic_topology p) (padic_topology p),
         padic_topology p)
        (\(a,b). plus a b) /\
        (!x y.
             rational x /\ rational y
             ==> plus (padic_of_rational x) (padic_of_rational y) =
                 padic_of_rational (real_add x y)) [1]
proof
  let p be num;
  !x.
      (!n. x n IN rational)
      ==> (!h x'.
               h = (\n. padic_of_rational (x' n))
               ==> (!n. x' n IN rational)
               ==> cauchy_in (padic_metric p)
                   (\n. padic_of_rational (x n))
               ==> cauchy_in (padic_metric p) h
               ==> cauchy_in (padic_metric p)
                   (\x'.
                        padic_of_rational
                        (real_add
                         (rational_of_padic (padic_of_rational (x x')))
                        (rational_of_padic (h x'))))) [2]
  proof
    let x be num->real;
    (!n. x n IN rational)
    ==> (!h x'.
    h = (\n. padic_of_rational (x' n))
    ==> (!n. x' n IN rational)
    ==> cauchy_in (padic_metric p) (\n. padic_of_rational (x n))
    ==> cauchy_in (padic_metric p) h
    ==> cauchy_in (padic_metric p)
       (\x'.
            padic_of_rational
            (real_add (rational_of_padic (padic_of_rational (x x')))
            (rational_of_padic (h x'))))) [3]
    proof
      assume !n. x n IN rational [4];
      !y.
          (!n. y n IN rational)
          ==> cauchy_in (padic_metric p) (\n. padic_of_rational (x n))
          ==> cauchy_in (padic_metric p) (\n. padic_of_rational (y n))
          ==> cauchy_in (padic_metric p)
              (\x'.
                   padic_of_rational
                   (real_add
                    (rational_of_padic (padic_of_rational (x x')))
                   (rational_of_padic (padic_of_rational (y x'))))) [5]
      proof
        let y be num->real;
        (!n. y n IN rational)
        ==> cauchy_in (padic_metric p) (\n. padic_of_rational (x n))
        ==> cauchy_in (padic_metric p) (\n. padic_of_rational (y n))
        ==> cauchy_in (padic_metric p)
            (\x'.
                 padic_of_rational
                 (real_add
                  (rational_of_padic (padic_of_rational (x x')))
                 (rational_of_padic (padic_of_rational (y x'))))) [6]
        proof
          assume !n. y n IN rational [7];
          (!n. rational (y n))
          ==> (!n. rational (x n))
          ==> (!e.
                   real_lt (real_of_num 0) e
                   ==> (?N.
                            !n n'.
                                N <= n /\ N <= n'
                                ==> real_lt
                                    (pdist p
                                    (padic_of_rational (x n),
                                     padic_of_rational (x n')))
                                    e))
          ==> (!e.
                   real_lt (real_of_num 0) e
                   ==> (?N.
                            !n n'.
                                N <= n /\ N <= n'
                                ==> real_lt
                                    (pdist p
                                    (padic_of_rational (y n),
                                     padic_of_rational (y n')))
                                    e))
          ==> (!e.
                   real_lt (real_of_num 0) e
                   ==> (?N.
                            !n n'.
                                N <= n /\ N <= n'
                                ==> real_lt
                                    (pdist p
                                    (padic_of_rational
                                     (real_add (x n) (y n)),
                                     padic_of_rational
                                     (real_add (x n') (y n'))))
                                    e)) [8]
          proof
            assume !n. rational (y n) [9];
            assume !n. rational (x n) [10];
            prime p
            ==> (((!n. x n IN rational) /\
                  (!e.
                       real_lt (real_of_num 0) e
                       ==> (?N.
                                !n n'.
                                    N <= n /\ N <= n'
                                    ==> real_lt
                                        (if prime p
                                         then qnorm p
                                              (real_sub (x n) (x n'))
                                         else qnorm 2
                                              (real_sub (x n) (x n')))
                                        e))) /\
                 (!n. y n IN rational) /\
                 (!e.
                      real_lt (real_of_num 0) e
                      ==> (?N.
                               !n n'.
                                   N <= n /\ N <= n'
                                   ==> real_lt
                                       (if prime p
                                        then qnorm p
                                             (real_sub (y n) (y n'))
                                        else qnorm 2
                                             (real_sub (y n) (y n')))
                                       e))
                 ==> (!n. real_add (x n) (y n) IN rational) /\
                     (!e.
                          real_lt (real_of_num 0) e
                          ==> (?N.
                                   !n n'.
                                       N <= n /\ N <= n'
                                       ==> real_lt
                                           (if prime p
                                            then qnorm p
                                                 (real_sub
                                                  (real_add (x n)
                                                  (y n))
                                                 (real_add (x n')
                                                 (y n')))
                                            else qnorm 2
                                                 (real_sub
                                                  (real_add (x n)
                                                  (y n))
                                                 (real_add (x n')
                                                 (y n'))))
                                           e)))
            ==> (!e.
                     real_lt (real_of_num 0) e
                     ==> (?N.
                              !n n'.
                                  N <= n /\ N <= n'
                                  ==> real_lt
                                      (qnorm (if prime p then p else 2)
                                      (real_sub (x n) (x n')))
                                      e))
            ==> (!e.
                     real_lt (real_of_num 0) e
                     ==> (?N.
                              !n n'.
                                  N <= n /\ N <= n'
                                  ==> real_lt
                                      (qnorm (if prime p then p else 2)
                                      (real_sub (y n) (y n')))
                                      e))
            ==> (!e.
                     real_lt (real_of_num 0) e
                     ==> (?N.
                              !n n'.
                                  N <= n /\ N <= n'
                                  ==> real_lt
                                      (qnorm (if prime p then p else 2)
                                      (real_sub (real_add (x n) (y n))
                                      (real_add (x n') (y n'))))
                                      e)) [11]
            proof
              assume prime p [12];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [IN; RATIONAL_CLOSED]),10,9,12;
            ~prime p
            ==> (((!n. x n IN rational) /\
                  (!e.
                       real_lt (real_of_num 0) e
                       ==> (?N.
                                !n n'.
                                    N <= n /\ N <= n'
                                    ==> real_lt
                                        (if prime p
                                         then qnorm p
                                              (real_sub (x n) (x n'))
                                         else qnorm 2
                                              (real_sub (x n) (x n')))
                                        e))) /\
                 (!n. y n IN rational) /\
                 (!e.
                      real_lt (real_of_num 0) e
                      ==> (?N.
                               !n n'.
                                   N <= n /\ N <= n'
                                   ==> real_lt
                                       (if prime p
                                        then qnorm p
                                             (real_sub (y n) (y n'))
                                        else qnorm 2
                                             (real_sub (y n) (y n')))
                                       e))
                 ==> (!n. real_add (x n) (y n) IN rational) /\
                     (!e.
                          real_lt (real_of_num 0) e
                          ==> (?N.
                                   !n n'.
                                       N <= n /\ N <= n'
                                       ==> real_lt
                                           (if prime p
                                            then qnorm p
                                                 (real_sub
                                                  (real_add (x n)
                                                  (y n))
                                                 (real_add (x n')
                                                 (y n')))
                                            else qnorm 2
                                                 (real_sub
                                                  (real_add (x n)
                                                  (y n))
                                                 (real_add (x n')
                                                 (y n'))))
                                           e)))
            ==> (!e.
                     real_lt (real_of_num 0) e
                     ==> (?N.
                              !n n'.
                                  N <= n /\ N <= n'
                                  ==> real_lt
                                      (qnorm (if prime p then p else 2)
                                      (real_sub (x n) (x n')))
                                      e))
            ==> (!e.
                     real_lt (real_of_num 0) e
                     ==> (?N.
                              !n n'.
                                  N <= n /\ N <= n'
                                  ==> real_lt
                                      (qnorm (if prime p then p else 2)
                                      (real_sub (y n) (y n')))
                                      e))
            ==> (!e.
                     real_lt (real_of_num 0) e
                     ==> (?N.
                              !n n'.
                                  N <= n /\ N <= n'
                                  ==> real_lt
                                      (qnorm (if prime p then p else 2)
                                      (real_sub (real_add (x n) (y n))
                                      (real_add (x n') (y n'))))
                                      e)) [13]
            proof
              assume ~prime p [14];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [IN; RATIONAL_CLOSED]),10,9,14;
            (((!n. x n IN rational) /\
              (!e.
                   real_lt (real_of_num 0) e
                   ==> (?N.
                            !n n'.
                                N <= n /\ N <= n'
                                ==> real_lt
                                    (if prime p
                                     then qnorm p
                                          (real_sub (x n) (x n'))
                                     else qnorm 2
                                          (real_sub (x n) (x n')))
                                    e))) /\
             (!n. y n IN rational) /\
             (!e.
                  real_lt (real_of_num 0) e
                  ==> (?N.
                           !n n'.
                               N <= n /\ N <= n'
                               ==> real_lt
                                   (if prime p
                                    then qnorm p
                                         (real_sub (y n) (y n'))
                                    else qnorm 2
                                         (real_sub (y n) (y n')))
                                   e))
             ==> (!n. real_add (x n) (y n) IN rational) /\
                 (!e.
                      real_lt (real_of_num 0) e
                      ==> (?N.
                               !n n'.
                                   N <= n /\ N <= n'
                                   ==> real_lt
                                       (if prime p
                                        then qnorm p
                                             (real_sub
                                              (real_add (x n) (y n))
                                             (real_add (x n') (y n')))
                                        else qnorm 2
                                             (real_sub
                                              (real_add (x n) (y n))
                                             (real_add (x n') (y n'))))
                                       e)))
            ==> (!e.
                     real_lt (real_of_num 0) e
                     ==> (?N.
                              !n n'.
                                  N <= n /\ N <= n'
                                  ==> real_lt
                                      (qnorm (if prime p then p else 2)
                                      (real_sub (x n) (x n')))
                                      e))
            ==> (!e.
                     real_lt (real_of_num 0) e
                     ==> (?N.
                              !n n'.
                                  N <= n /\ N <= n'
                                  ==> real_lt
                                      (qnorm (if prime p then p else 2)
                                      (real_sub (y n) (y n')))
                                      e))
            ==> (!e.
                     real_lt (real_of_num 0) e
                     ==> (?N.
                              !n n'.
                                  N <= n /\ N <= n'
                                  ==> real_lt
                                      (qnorm (if prime p then p else 2)
                                      (real_sub (real_add (x n) (y n))
                                      (real_add (x n') (y n'))))
                                      e)) [15]
              by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "prime p")),10,9,11,13;
            (cauchy_in (qadic_metric p) x /\
             cauchy_in (qadic_metric p) y
             ==> cauchy_in (qadic_metric p) (\n. real_add (x n) (y n)))
            ==> (!e.
                     real_lt (real_of_num 0) e
                     ==> (?N.
                              !n n'.
                                  N <= n /\ N <= n'
                                  ==> real_lt
                                      (qnorm (if prime p then p else 2)
                                      (real_sub (x n) (x n')))
                                      e))
            ==> (!e.
                     real_lt (real_of_num 0) e
                     ==> (?N.
                              !n n'.
                                  N <= n /\ N <= n'
                                  ==> real_lt
                                      (qnorm (if prime p then p else 2)
                                      (real_sub (y n) (y n')))
                                      e))
            ==> (!e.
                     real_lt (real_of_num 0) e
                     ==> (?N.
                              !n n'.
                                  N <= n /\ N <= n'
                                  ==> real_lt
                                      (qnorm (if prime p then p else 2)
                                      (real_sub (real_add (x n) (y n))
                                      (real_add (x n') (y n'))))
                                      e)) [16]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [cauchy_in; QADIC_METRIC]),10,9,15;
            (!e.
                 real_lt (real_of_num 0) e
                 ==> (?N.
                          !n n'.
                              N <= n /\ N <= n'
                              ==> real_lt
                                  (qnorm (if prime p then p else 2)
                                  (real_sub (x n) (x n')))
                                  e))
            ==> (!e.
                     real_lt (real_of_num 0) e
                     ==> (?N.
                              !n n'.
                                  N <= n /\ N <= n'
                                  ==> real_lt
                                      (qnorm (if prime p then p else 2)
                                      (real_sub (y n) (y n')))
                                      e))
            ==> (!e.
                     real_lt (real_of_num 0) e
                     ==> (?N.
                              !n n'.
                                  N <= n /\ N <= n'
                                  ==> real_lt
                                      (qnorm (if prime p then p else 2)
                                      (real_sub (real_add (x n) (y n))
                                      (real_add (x n') (y n'))))
                                      e)) [17]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let lemma =\n  Miz3_import_facts.get\n    \"@binding:Examples/padics.ml:620:14:__miz3_local_30015:0\" in\nMP_TAC\n  (ISPECL\n     [parse_term \"p:num\"; parse_term \"x:num->real\"; parse_term \"y:num->real\"]\n     lemma)"),10,9,16;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [PDIST_ALT; RATIONAL_CLOSED]),10,9,17;
          (!e.
               real_lt (real_of_num 0) e
               ==> (?N.
                        !n n'.
                            N <= n /\ N <= n'
                            ==> real_lt
                                (pdist p
                                (padic_of_rational (x n),
                                 padic_of_rational (x n')))
                                e))
          ==> (!e.
                   real_lt (real_of_num 0) e
                   ==> (?N.
                            !n n'.
                                N <= n /\ N <= n'
                                ==> real_lt
                                    (pdist p
                                    (padic_of_rational (y n),
                                     padic_of_rational (y n')))
                                    e))
          ==> (!e.
                   real_lt (real_of_num 0) e
                   ==> (?N.
                            !n n'.
                                N <= n /\ N <= n'
                                ==> real_lt
                                    (pdist p
                                    (padic_of_rational
                                     (real_add (x n) (y n)),
                                     padic_of_rational
                                     (real_add (x n') (y n'))))
                                    e)) [18]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [IN])),4,7,8;
          (!e.
               real_lt (real_of_num 0) e
               ==> (?N.
                        !n n'.
                            N <= n /\ N <= n'
                            ==> real_lt
                                (mdist (padic_metric p)
                                (padic_of_rational (x n),
                                 padic_of_rational (x n')))
                                e))
          ==> (!e.
                   real_lt (real_of_num 0) e
                   ==> (?N.
                            !n n'.
                                N <= n /\ N <= n'
                                ==> real_lt
                                    (mdist (padic_metric p)
                                    (padic_of_rational (y n),
                                     padic_of_rational (y n')))
                                    e))
          ==> (!e.
                   real_lt (real_of_num 0) e
                   ==> (?N.
                            !n n'.
                                N <= n /\ N <= n'
                                ==> real_lt
                                    (mdist (padic_metric p)
                                    (padic_of_rational
                                     (real_add
                                      (rational_of_padic
                                      (padic_of_rational (x n)))
                                     (rational_of_padic
                                     (padic_of_rational (y n)))),
                                     padic_of_rational
                                     (real_add
                                      (rational_of_padic
                                      (padic_of_rational (x n')))
                                     (rational_of_padic
                                     (padic_of_rational (y n'))))))
                                    e)) [19]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [rational_of_padic; GSYM pdist]),4,7,18;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [cauchy_in; MSPACE_PADIC_METRIC; IN_UNIV]),4,7,19;
      qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),4,6;
      !x'.
          (!n. x' n IN rational)
          ==> cauchy_in (padic_metric p) (\n. padic_of_rational (x n))
          ==> cauchy_in (padic_metric p) (\n. padic_of_rational (x' n))
          ==> cauchy_in (padic_metric p)
              (\x''.
                   padic_of_rational
                   (real_add
                    (rational_of_padic (padic_of_rational (x x'')))
                   (rational_of_padic (padic_of_rational (x' x''))))) [20]
        by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "y:num->real")),4,5;
      !x' h.
          h = (\n. padic_of_rational (x' n))
          ==> (!n. x' n IN rational)
          ==> cauchy_in (padic_metric p) (\n. padic_of_rational (x n))
          ==> cauchy_in (padic_metric p) h
          ==> cauchy_in (padic_metric p)
              (\x'.
                   padic_of_rational
                   (real_add
                    (rational_of_padic (padic_of_rational (x x')))
                   (rational_of_padic (h x')))) [21]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FORALL_UNWIND_THM2]),4,20;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),4,21;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
  !x g.
      g = (\n. padic_of_rational (x n)) /\ (!n. x n IN rational)
      ==> (!h x.
               h = (\n. padic_of_rational (x n)) /\
               (!n. x n IN rational)
               ==> cauchy_in (padic_metric p) g /\
                   cauchy_in (padic_metric p) h
               ==> cauchy_in (padic_metric p)
                   (\x.
                        padic_of_rational
                        (real_add (rational_of_padic (g x))
                        (rational_of_padic (h x))))) [22]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ; FORALL_UNWIND_THM2]),2;
  !g x.
      g = (\n. padic_of_rational (x n)) /\ (!n. x n IN rational)
      ==> (!h x.
               h = (\n. padic_of_rational (x n)) /\
               (!n. x n IN rational)
               ==> cauchy_in (padic_metric p) g /\
                   cauchy_in (padic_metric p) h
               ==> cauchy_in (padic_metric p)
                   (\x.
                        padic_of_rational
                        (real_add (rational_of_padic (g x))
                        (rational_of_padic (h x))))) [23]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),22;
  !g.
      (?x. g = (\n. padic_of_rational (x n)) /\ (!n. x n IN rational))
      ==> (!h.
               (?x.
                    h = (\n. padic_of_rational (x n)) /\
                    (!n. x n IN rational))
               ==> cauchy_in (padic_metric p) g /\
                   cauchy_in (padic_metric p) h
               ==> cauchy_in (padic_metric p)
                   (\x.
                        padic_of_rational
                        (real_add (rational_of_padic (g x))
                        (rational_of_padic (h x))))) [24]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LEFT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM]),23;
  !g.
      (?x.
           (!n. g n = padic_of_rational (x n)) /\ (!n. x n IN rational))
      ==> (!h.
               (?x.
                    (!n. h n = padic_of_rational (x n)) /\
                    (!n. x n IN rational))
               ==> cauchy_in (padic_metric p) g /\
                   cauchy_in (padic_metric p) h
               ==> cauchy_in (padic_metric p)
                   (\x.
                        padic_of_rational
                        (real_add (rational_of_padic (g x))
                        (rational_of_padic (h x))))) [25]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM FUN_EQ_THM]),24;
  !g h.
      (!n. ?x. g n = padic_of_rational x /\ x IN rational)
      ==> (!n. ?x. h n = padic_of_rational x /\ x IN rational)
      ==> cauchy_in (padic_metric p) g /\ cauchy_in (padic_metric p) h
      ==> cauchy_in (padic_metric p)
          (\x.
               padic_of_rational
               (real_add (rational_of_padic (g x))
               (rational_of_padic (h x)))) [26]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SKOLEM_THM; RIGHT_FORALL_IMP_THM; FORALL_AND_THM]),25;
  !g h.
      (!n. g n IN prational)
      ==> (!n. h n IN prational)
      ==> cauchy_in (padic_metric p) g /\ cauchy_in (padic_metric p) h
      ==> cauchy_in (padic_metric p)
          (\x.
               padic_of_rational
               (real_add (rational_of_padic (g x))
               (rational_of_padic (h x)))) [27]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM IMAGE_PADIC_OF_RATIONAL_RATIONAL; IN_IMAGE]),26;
  !g h.
      cauchy_in (submetric (padic_metric p) prational) g /\
      cauchy_in (submetric (padic_metric p) prational) h
      ==> cauchy_in (padic_metric p)
          (\x.
               padic_of_rational
               (real_add (rational_of_padic (g x))
               (rational_of_padic (h x)))) [28]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [CAUCHY_IN_SUBMETRIC;
  TAUT
    (parse_term
       "(p /\\ p') /\\ q /\\ q' ==> r <=> p ==> q ==> p' /\\ q' ==> r")]),27;
  !g h.
      cauchy_in
      (prod_metric (submetric (padic_metric p) prational)
      (submetric (padic_metric p) prational))
      (\a. g a,h a)
      ==> cauchy_in (padic_metric p)
          ((\(x,y).
                padic_of_rational
                (real_add (rational_of_padic x) (rational_of_padic y))) o
           (\a. g a,h a)) [29]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CAUCHY_IN_PROD_METRIC; o_DEF; ETA_AX]),28;
  cauchy_continuous_map
  (prod_metric (submetric (padic_metric p) prational)
   (submetric (padic_metric p) prational),
   padic_metric p)
  (\(x,y).
       padic_of_rational
       (real_add (rational_of_padic x) (rational_of_padic y))) [30]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [cauchy_continuous_map; FORALL_PAIR_FUN_THM]),29;
  !plus.
      continuous_map
      (prod_topology (padic_topology p) (padic_topology p),
       padic_topology p)
      (\(a,b). plus a b) /\
      (!p1 p2.
           p1,p2 IN prational CROSS prational
           ==> plus p1 p2 =
               padic_of_rational
               (real_add (rational_of_padic p1) (rational_of_padic p2)))
      ==> continuous_map
          (prod_topology (padic_topology p) (padic_topology p),
           padic_topology p)
          (\(a,b). plus a b) /\
          (!x y.
               rational x /\ rational y
               ==> plus (padic_of_rational x) (padic_of_rational y) =
                   padic_of_rational (real_add x y)) [31]
  proof
    let plus be padic->padic->padic;
    continuous_map
    (prod_topology (padic_topology p) (padic_topology p),padic_topology p)
    (\(a,b). plus a b) /\
    (!p1 p2.
    p1 IN rational /\ p2 IN rational
    ==> plus (padic_of_rational p1) (padic_of_rational p2) =
    padic_of_rational (real_add p1 p2))
    ==> (!x y.
    rational x /\ rational y
    ==> plus (padic_of_rational x) (padic_of_rational y) =
       padic_of_rational (real_add x y)) [32] from SIMP_TAC [IN];
    continuous_map
    (prod_topology (padic_topology p) (padic_topology p),padic_topology p)
    (\(a,b). plus a b) /\
    (!p1 p2.
    p1 IN rational /\ p2 IN rational
    ==> plus (padic_of_rational p1) (padic_of_rational p2) =
    padic_of_rational
    (real_add (rational_of_padic (padic_of_rational p1))
    (rational_of_padic (padic_of_rational p2))))
    ==> continuous_map
    (prod_topology (padic_topology p) (padic_topology p),padic_topology p)
    (\(a,b). plus a b) /\
    (!x y.
    rational x /\ rational y
    ==> plus (padic_of_rational x) (padic_of_rational y) =
       padic_of_rational (real_add x y)) [33]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [rational_of_padic]),32;
    continuous_map
    (prod_topology (padic_topology p) (padic_topology p),padic_topology p)
    (\(a,b). plus a b) /\
    (!p1 p2.
    p1 IN prational /\ p2 IN prational
    ==> plus p1 p2 =
    padic_of_rational
    (real_add (rational_of_padic p1) (rational_of_padic p2)))
    ==> continuous_map
    (prod_topology (padic_topology p) (padic_topology p),padic_topology p)
    (\(a,b). plus a b) /\
    (!x y.
    rational x /\ rational y
    ==> plus (padic_of_rational x) (padic_of_rational y) =
       padic_of_rational (real_add x y)) [34]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM IMAGE_PADIC_OF_RATIONAL_RATIONAL; FORALL_IN_IMAGE_2]),33;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_CROSS]),34;
  !g.
      continuous_map
      (prod_topology (padic_topology p) (padic_topology p),
       padic_topology p)
      (\(a,b). g a b) /\
      (!p1 p2.
           p1,p2 IN prational CROSS prational
           ==> g p1 p2 =
               padic_of_rational
               (real_add (rational_of_padic p1) (rational_of_padic p2)))
      ==> continuous_map
          (prod_topology (padic_topology p) (padic_topology p),
           padic_topology p)
          (\(a,b). g a b) /\
          (!x y.
               rational x /\ rational y
               ==> g (padic_of_rational x) (padic_of_rational y) =
                   padic_of_rational (real_add x y)) [35]
    by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "plus:padic->padic->padic")),31;
  (?g.
       continuous_map
       (prod_topology (padic_topology p) (padic_topology p),
        padic_topology p)
       (\(a,b). g a b) /\
       (!p1 p2.
            p1,p2 IN prational CROSS prational
            ==> g p1 p2 =
                padic_of_rational
                (real_add (rational_of_padic p1)
                (rational_of_padic p2))))
  ==> (?plus.
           continuous_map
           (prod_topology (padic_topology p) (padic_topology p),
            padic_topology p)
           (\(a,b). plus a b) /\
           (!x y.
                rational x /\ rational y
                ==> plus (padic_of_rational x) (padic_of_rational y) =
                    padic_of_rational (real_add x y))) [36]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC MONO_EXISTS),35;
  (?g.
       continuous_map
       (prod_topology (padic_topology p) (padic_topology p),
        padic_topology p)
       g /\
       (!x.
            x IN prational CROSS prational
            ==> g x =
                (\(x,y).
                     padic_of_rational
                     (real_add (rational_of_padic x)
                     (rational_of_padic y)))
                x))
  ==> (?plus.
           continuous_map
           (prod_topology (padic_topology p) (padic_topology p),
            padic_topology p)
           (\(a,b). plus a b) /\
           (!x y.
                rational x /\ rational y
                ==> plus (padic_of_rational x) (padic_of_rational y) =
                    padic_of_rational (real_add x y))) [37]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXISTS_CURRY; FORALL_PAIR_THM]),36;
  (cauchy_continuous_map
   (prod_metric (submetric (padic_metric p) prational)
    (submetric (padic_metric p) prational),
    padic_metric p)
   (\(x,y).
        padic_of_rational
        (real_add (rational_of_padic x) (rational_of_padic y)))
   ==> (?g.
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),
             padic_topology p)
            g /\
            (!x.
                 x IN prational CROSS prational
                 ==> g x =
                     (\(x,y).
                          padic_of_rational
                          (real_add (rational_of_padic x)
                          (rational_of_padic y)))
                     x)))
  ==> (?plus.
           continuous_map
           (prod_topology (padic_topology p) (padic_topology p),
            padic_topology p)
           (\(a,b). plus a b) /\
           (!x y.
                rational x /\ rational y
                ==> plus (padic_of_rational x) (padic_of_rational y) =
                    padic_of_rational (real_add x y))) [38]
    by MIZ3_HOL_BRANCHES [] 2 (ANTS_TAC),30,37;
  (mcomplete (padic_metric p) /\
   cauchy_continuous_map
   (submetric (prod_metric (padic_metric p) (padic_metric p))
    (prational CROSS prational),
    padic_metric p)
   (\(x,y).
        padic_of_rational
        (real_add (rational_of_padic x) (rational_of_padic y)))
   ==> (?g.
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),
             padic_topology p)
            g /\
            (!x.
                 x IN prational CROSS prational
                 ==> g x =
                     (\(x,y).
                          padic_of_rational
                          (real_add (rational_of_padic x)
                          (rational_of_padic y)))
                     x)))
  ==> (?plus.
           continuous_map
           (prod_topology (padic_topology p) (padic_topology p),
            padic_topology p)
           (\(a,b). plus a b) /\
           (!x y.
                rational x /\ rational y
                ==> plus (padic_of_rational x) (padic_of_rational y) =
                    padic_of_rational (real_add x y))) [39]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MCOMPLETE_PADIC_METRIC; SUBMETRIC_PROD_METRIC]),38;
  (mcomplete (padic_metric p) /\
   cauchy_continuous_map
   (submetric (prod_metric (padic_metric p) (padic_metric p))
    (prational CROSS prational),
    padic_metric p)
   (\(x,y).
        padic_of_rational
        (real_add (rational_of_padic x) (rational_of_padic y)))
   ==> (?g.
            continuous_map
            (subtopology
             (prod_topology (padic_topology p) (padic_topology p))
             ((:padic) CROSS (:padic)),
             padic_topology p)
            g /\
            (!x.
                 x IN prational CROSS prational
                 ==> g x =
                     (\(x,y).
                          padic_of_rational
                          (real_add (rational_of_padic x)
                          (rational_of_padic y)))
                     x)))
  ==> (?plus.
           continuous_map
           (prod_topology (padic_topology p) (padic_topology p),
            padic_topology p)
           (\(a,b). plus a b) /\
           (!x y.
                rational x /\ rational y
                ==> plus (padic_of_rational x) (padic_of_rational y) =
                    padic_of_rational (real_add x y))) [40]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CROSS_UNIV; SUBTOPOLOGY_UNIV]),39;
  (mcomplete (padic_metric p) /\
   cauchy_continuous_map
   (submetric (prod_metric (padic_metric p) (padic_metric p))
    (prational CROSS prational),
    padic_metric p)
   (\(x,y).
        padic_of_rational
        (real_add (rational_of_padic x) (rational_of_padic y)))
   ==> (?g.
            continuous_map
            (subtopology
             (prod_topology (mtopology (padic_metric p))
             (mtopology (padic_metric p)))
             ((mtopology (padic_metric p) closure_of prational) CROSS
              (mtopology (padic_metric p) closure_of prational)),
             mtopology (padic_metric p))
            g /\
            (!x.
                 x IN prational CROSS prational
                 ==> g x =
                     (\(x,y).
                          padic_of_rational
                          (real_add (rational_of_padic x)
                          (rational_of_padic y)))
                     x)))
  ==> (?plus.
           continuous_map
           (prod_topology (padic_topology p) (padic_topology p),
            padic_topology p)
           (\(a,b). plus a b) /\
           (!x y.
                rational x /\ rational y
                ==> plus (padic_of_rational x) (padic_of_rational y) =
                    padic_of_rational (real_add x y))) [41]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM padic_topology; CLOSURE_OF_PRATIONAL]),40;
  (mcomplete (padic_metric p) /\
   cauchy_continuous_map
   (submetric (prod_metric (padic_metric p) (padic_metric p))
    (prational CROSS prational),
    padic_metric p)
   (\(x,y).
        padic_of_rational
        (real_add (rational_of_padic x) (rational_of_padic y)))
   ==> (?g.
            continuous_map
            (subtopology
             (mtopology
             (prod_metric (padic_metric p) (padic_metric p)))
             (mtopology (prod_metric (padic_metric p) (padic_metric p)) closure_of
              prational CROSS prational),
             mtopology (padic_metric p))
            g /\
            (!x.
                 x IN prational CROSS prational
                 ==> g x =
                     (\(x,y).
                          padic_of_rational
                          (real_add (rational_of_padic x)
                          (rational_of_padic y)))
                     x)))
  ==> (?plus.
           continuous_map
           (prod_topology (padic_topology p) (padic_topology p),
            padic_topology p)
           (\(a,b). plus a b) /\
           (!x y.
                rational x /\ rational y
                ==> plus (padic_of_rational x) (padic_of_rational y) =
                    padic_of_rational (real_add x y))) [42]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MTOPOLOGY_PROD_METRIC; CLOSURE_OF_CROSS]),41;
qed by MIZ3_HOL_BRANCHES [] 1 (MP_TAC
  (ISPECL
     [parse_term "prod_metric (padic_metric p) (padic_metric p)";
     parse_term "padic_metric p";
     parse_term
       "\\(x,y). padic_of_rational\n           (rational_of_padic x + rational_of_padic y)";
     parse_term "prational CROSS prational"]
     CAUCHY_CONTINUOUS_MAP_EXTENDS_TO_CONTINUOUS_CLOSURE_OF)),42;
|miz})) in
  let th = new_specification ["padic_add"]
    (REWRITE_RULE[SKOLEM_THM] padic_addition_exists) in
  CONJ_PAIR(REWRITE_RULE[FORALL_AND_THM] th);;

let CONTINUOUS_MAP_PADIC_MULTIPLICATION,PADIC_MUL_OF_RATIONAL =
  let sublemma = Miz3_inline.prove
   (`!p x. prime p /\ cauchy_in (qadic_metric p) x
           ==> ?b. &0 < b /\ !n. qnorm p (x n) <= b`,
    ("@binding:Examples/padics.ml:695:17:__miz3_local_33942:0", {miz|forall p x.
    prime p /\ cauchy_in (qadic_metric p) x
    ==> (exists b. &0 < b /\ (forall n. qnorm p (x n) <= b))
proof
  let p be num;
  let x be num->real;
  assume prime p /\ cauchy_in (qadic_metric p) x [hyp];
  prime p [part] by MESON_TAC, hyp;
  cauchy_in (qadic_metric p) x [part2] by MESON_TAC, hyp;
  mbounded (qadic_metric p) {x i | i IN (:num)} [fact] by MATCH_MP CAUCHY_IN_IMP_MBOUNDED, part2;
  forall c b.
      &0 < b /\
      (forall i.
           i IN (:num)
           ==> x i IN
               {y | c IN rational /\
                    y IN rational /\
                    (if prime p then qnorm p (c - y) else qnorm 2 (c - y)) <=
                    b})
      ==> (exists b. &0 < b /\ (forall n. qnorm p (x n) <= b)) [sufficient3]
  proof
    let c b be real;
    &0 < b /\
    rational c /\
    (forall i. rational (x i)) /\
    (forall i. qnorm p (c - x i) <= b)
    ==> (exists b. &0 < b /\ (forall n. qnorm p (x n) <= b)) [sufficient5]
    proof
      assume &0 < b /\
      rational c /\
      (forall i. rational (x i)) /\
      (forall i. qnorm p (c - x i) <= b) [hyp2];
      &0 < b [part3] by MESON_TAC, hyp2;
      rational c [part4] by MESON_TAC, hyp2;
      forall i. rational (x i) [part5] by MESON_TAC, hyp2;
      forall i. qnorm p (c - x i) <= b [part6] by MESON_TAC, hyp2;
      take qnorm p c + b;
      forall n. qnorm p (x n) <= qnorm p c + b [sufficient6]
      proof
        let n be num;
        rational (x n)
        ==> qnorm p (c - x n) <= b
        ==> qnorm p (--(c - x n) + c) <= qnorm p (c - x n) + qnorm p c
        ==> qnorm p (--(c - x n) + c) <= qnorm p c + b [sufficient10] by REAL_ARITH_TAC, part, part3, part4;
        qnorm p (--(c - x n) + c) <= qnorm p (c - x n) + qnorm p c
        ==> qnorm p (--(c - x n) + c) <= qnorm p c + b [sufficient9] by REPEAT (FIRST_X_ASSUM ((o) MP_TAC (SPEC `n:num`))), part, part3, part4, part5, part6, sufficient10;
        ((rational (--(c - x n) + c) ==> rational (--(c - x n)) /\ rational c)
         ==> qnorm p (--(c - x n) + c) <= qnorm p (--(c - x n)) + qnorm p c)
        ==> qnorm p (--(c - x n) + c) <= qnorm p c + b [sufficient8] by ASM_SIMP_TAC [RATIONAL_CLOSED; QNORM_NEG], part, part3, part4, part5, part6, sufficient9;
        qnorm p (--(c - x n) + c) <= qnorm p c + b [sufficient7] by W
          ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) lhand rand) QNORM_TRIANGLE)) lhand)
             snd), part, part3, part4, part5, part6, sufficient8;
      qed by SUBST1_TAC (REAL_ARITH `(x:num->real) n = --(c - x n) + c`), part, part3, part4, part5, part6, sufficient7;
    qed by ASM_SIMP_TAC [REAL_LET_ADD; QNORM_POS_LE], part, part3, part4, part5, part6, sufficient6;
    &0 < b /\
    c IN rational /\
    (forall i. x i IN rational) /\
    (forall i. qnorm p (c - x i) <= b)
    ==> (exists b. &0 < b /\ (forall n. qnorm p (x n) <= b)) [sufficient4] by REWRITE_TAC [IN], sufficient5;
  qed by ASM_REWRITE_TAC [IN_UNIV; IN_ELIM_THM; FORALL_AND_THM], part, sufficient4;
  (exists c b.
       &0 < b /\
       {x i | i IN (:num)} SUBSET
       {y | c IN rational /\
            y IN rational /\
            (if prime p then qnorm p (c - y) else qnorm 2 (c - y)) <= b})
  ==> (exists b. &0 < b /\ (forall n. qnorm p (x n) <= b)) [sufficient2] by REWRITE_TAC [LEFT_IMP_EXISTS_THM; SUBSET; FORALL_IN_GSPEC], sufficient3;
  mbounded (qadic_metric p) {x i | i IN (:num)}
  ==> (exists b. &0 < b /\ (forall n. qnorm p (x n) <= b)) [sufficient] by REWRITE_TAC [MBOUNDED_POS; mcball; QADIC_METRIC], sufficient2;
qed by MATCH_MP_TAC, sufficient, fact;
|miz})) in
  let lemma = Miz3_inline.prove
   (`!p x y. cauchy_in (qadic_metric p) x /\ cauchy_in (qadic_metric p) y
           ==> cauchy_in (qadic_metric p) (\n. x n * y n)`,
    ("@binding:Examples/padics.ml:710:14:__miz3_local_34807:0", {miz|!p x y.
    cauchy_in (qadic_metric p) x /\ cauchy_in (qadic_metric p) y
    ==> cauchy_in (qadic_metric p) (\n. real_mul (x n) (y n)) [1]
proof
  let p be num;
  let x y be num->real;
  !p'.
      (if prime p then p else 2) = p'
      ==> cauchy_in (qadic_metric p) x /\ cauchy_in (qadic_metric p) y
      ==> cauchy_in (qadic_metric p) (\n. real_mul (x n) (y n)) [2]
  proof
    let p' be num;
    assume (if prime p then p else 2) = p' [3];
    prime p
    ==> metric
    (rational,(\(x,y). qnorm (if prime p then p else 2) (real_sub x y))) =
    metric
    (rational,
    (\(x,y).
    qnorm
    (if prime (if prime p then p else 2)
     then if prime p then p else 2
     else 2)
    (real_sub x y))) [4]
    proof
      assume prime p [5];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [PRIME_2]),5;
    ~prime p
    ==> metric
    (rational,(\(x,y). qnorm (if prime p then p else 2) (real_sub x y))) =
    metric
    (rational,
    (\(x,y).
    qnorm
    (if prime (if prime p then p else 2)
     then if prime p then p else 2
     else 2)
    (real_sub x y))) [6]
    proof
      assume ~prime p [7];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [PRIME_2]),7;
    metric (rational,(\(x,y). qnorm (if prime p then p else 2) (real_sub x y))) =
    metric
    (rational,
    (\(x,y).
    qnorm
    (if prime (if prime p then p else 2)
     then if prime p then p else 2
     else 2)
    (real_sub x y))) [8]
      by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "prime p")),4,6;
    qadic_metric p = qadic_metric (if prime p then p else 2) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [qadic_metric]),3,8;
    qadic_metric p = qadic_metric p' [10]
      by MIZ3_HOL_BRANCHES [""] 1 (EXPAND_TAC "p'"),3,9;
    prime p' [11] by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [PRIME_2]),3;
    !p.
    prime p
    ==> cauchy_in (qadic_metric p) x /\ cauchy_in (qadic_metric p) y
    ==> cauchy_in (qadic_metric p) (\n. real_mul (x n) (y n)) [12]
    proof
      let p be num;
      prime p
      ==> cauchy_in (qadic_metric p) x /\ cauchy_in (qadic_metric p) y
      ==> cauchy_in (qadic_metric p) (\n. real_mul (x n) (y n)) [13]
      proof
        assume prime p [14];
        cauchy_in (qadic_metric p) x /\ cauchy_in (qadic_metric p) y
        ==> cauchy_in (qadic_metric p) (\n. real_mul (x n) (y n)) [15]
        proof
          assume cauchy_in (qadic_metric p) x /\
                 cauchy_in (qadic_metric p) y [16];
          !B.
              real_lt (real_of_num 0) B /\
              (!n. real_le (qnorm p (x n)) B)
              ==> (!b.
                       real_lt (real_of_num 0) b /\
                       (!n. real_le (qnorm p (y n)) b)
                       ==> (?B.
                                real_lt (real_of_num 0) B /\
                                (!n. real_le (qnorm p (x n)) B) /\
                                (!n. real_le (qnorm p (y n)) B))) [17]
          proof
            let B be real;
            (!n. real_le (qnorm p (x n)) B)
            ==> real_lt (real_of_num 0) B
            ==> (!b.
                     real_lt (real_of_num 0) b /\
                     (!n. real_le (qnorm p (y n)) b)
                     ==> (?B.
                              real_lt (real_of_num 0) B /\
                              (!n. real_le (qnorm p (x n)) B) /\
                              (!n. real_le (qnorm p (y n)) B))) [18]
            proof
              assume !n. real_le (qnorm p (x n)) B [19];
              assume real_lt (real_of_num 0) B [20];
              !C.
                  real_lt (real_of_num 0) C /\
                  (!n. real_le (qnorm p (y n)) C)
                  ==> (?B.
                           real_lt (real_of_num 0) B /\
                           (!n. real_le (qnorm p (x n)) B) /\
                           (!n. real_le (qnorm p (y n)) B)) [21]
              proof
                let C be real;
                (!n. real_le (qnorm p (y n)) C)
                ==> real_lt (real_of_num 0) C
                ==> (?B.
                         real_lt (real_of_num 0) B /\
                         (!n. real_le (qnorm p (x n)) B) /\
                         (!n. real_le (qnorm p (y n)) B)) [22]
                proof
                  assume !n. real_le (qnorm p (y n)) C [23];
                  assume real_lt (real_of_num 0) C [24];
                  real_lt (real_of_num 0) (real_max B C) /\
                  (!n. real_le (qnorm p (x n)) (real_max B C)) /\
                  (!n. real_le (qnorm p (y n)) (real_max B C)) [25]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [REAL_LT_MAX; REAL_LE_MAX]),14,16,20,19,24,23;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "max B C:real")),14,16,20,19,24,23,25;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),14,16,20,19,22;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "C:real")),14,16,20,19,21;
          qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),14,16,18;
          !b.
              real_lt (real_of_num 0) b /\
              (!n. real_le (qnorm p (x n)) b)
              ==> (!b.
                       real_lt (real_of_num 0) b /\
                       (!n. real_le (qnorm p (y n)) b)
                       ==> (?B.
                                real_lt (real_of_num 0) B /\
                                (!n. real_le (qnorm p (x n)) B) /\
                                (!n. real_le (qnorm p (y n)) B))) [26]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "B:real")),14,16,17;
          (prime p /\ cauchy_in (qadic_metric p) x
           ==> (?b.
                    real_lt (real_of_num 0) b /\
                    (!n. real_le (qnorm p (x n)) b)))
          ==> (prime p /\ cauchy_in (qadic_metric p) y
               ==> (?b.
                        real_lt (real_of_num 0) b /\
                        (!n. real_le (qnorm p (y n)) b)))
          ==> (?B.
                   real_lt (real_of_num 0) B /\
                   (!n. real_le (qnorm p (x n)) B) /\
                   (!n. real_le (qnorm p (y n)) B)) [27]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [LEFT_IMP_EXISTS_THM]),14,16,26;
          (!x.
               prime p /\ cauchy_in (qadic_metric p) x
               ==> (?b.
                        real_lt (real_of_num 0) b /\
                        (!n. real_le (qnorm p (x n)) b)))
          ==> (?B.
                   real_lt (real_of_num 0) B /\
                   (!n. real_le (qnorm p (x n)) B) /\
                   (!n. real_le (qnorm p (y n)) B)) [28] by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  (fun th ->
     then_ (MP_TAC (SPEC (parse_term "y:num->real") th))
       (MP_TAC (SPEC (parse_term "x:num->real") th)))),14,16,27;
          ?B.
              real_lt (real_of_num 0) B /\
              (!n. real_le (qnorm p (x n)) B) /\
              (!n. real_le (qnorm p (y n)) B) [29]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let sublemma =\n  Miz3_import_facts.get\n    \"@binding:Examples/padics.ml:695:17:__miz3_local_33942:0\" in\nMP_TAC (SPEC (parse_term \"p:num\") sublemma)"),14,16,28;
          !B.
              (!n. real_le (qnorm p (y n)) B)
              ==> (!n. real_le (qnorm p (x n)) B)
              ==> real_lt (real_of_num 0) B
              ==> cauchy_in (qadic_metric p) (\n. real_mul (x n) (y n)) [30]
          proof
            let B be real;
            assume !n. real_le (qnorm p (y n)) B [31];
            assume !n. real_le (qnorm p (x n)) B [32];
            assume real_lt (real_of_num 0) B [33];
            (!n. rational (x n))
            ==> (!n. rational (y n))
            ==> (!e.
                     real_lt (real_of_num 0) e
                     ==> (?N.
                              !n n'.
                                  N <= n /\ N <= n'
                                  ==> real_lt
                                      (qnorm p (real_sub (x n) (x n')))
                                      e))
            ==> (!e.
                     real_lt (real_of_num 0) e
                     ==> (?N.
                              !n n'.
                                  N <= n /\ N <= n'
                                  ==> real_lt
                                      (qnorm p (real_sub (y n) (y n')))
                                      e))
            ==> (!e.
                     real_lt (real_of_num 0) e
                     ==> (?N.
                              !n n'.
                                  N <= n /\ N <= n'
                                  ==> real_lt
                                      (qnorm p
                                      (real_sub (real_mul (x n) (y n))
                                      (real_mul (x n') (y n'))))
                                      e)) [34]
            proof
              assume !n. rational (x n) [35];
              assume !n. rational (y n) [36];
              (!e.
                   (real_lt (real_of_num 0) e
                    ==> (?N.
                             !n n'.
                                 N <= n /\ N <= n'
                                 ==> real_lt
                                     (qnorm p (real_sub (x n) (x n')))
                                     e)) /\
                   (real_lt (real_of_num 0) e
                    ==> (?N.
                             !n n'.
                                 N <= n /\ N <= n'
                                 ==> real_lt
                                     (qnorm p (real_sub (y n) (y n')))
                                     e)))
              ==> (!e.
                       real_lt (real_of_num 0) e
                       ==> (?N.
                                !n n'.
                                    N <= n /\ N <= n'
                                    ==> real_lt
                                        (qnorm p
                                        (real_sub
                                         (real_mul (x n) (y n))
                                        (real_mul (x n') (y n'))))
                                        e)) [37]
              proof
                assume !e.
                           (real_lt (real_of_num 0) e
                            ==> (?N.
                                     !n n'.
                                         N <= n /\ N <= n'
                                         ==> real_lt
                                             (qnorm p
                                             (real_sub (x n) (x n')))
                                             e)) /\
                           (real_lt (real_of_num 0) e
                            ==> (?N.
                                     !n n'.
                                         N <= n /\ N <= n'
                                         ==> real_lt
                                             (qnorm p
                                             (real_sub (y n) (y n')))
                                             e)) [38];
                !e.
                    real_lt (real_of_num 0) e
                    ==> (?N.
                             !n n'.
                                 N <= n /\ N <= n'
                                 ==> real_lt
                                     (qnorm p
                                     (real_sub (real_mul (x n) (y n))
                                     (real_mul (x n') (y n'))))
                                     e) [39]
                proof
                  let e be real;
                  real_lt (real_of_num 0) e
                  ==> (?N.
                           !n n'.
                               N <= n /\ N <= n'
                               ==> real_lt
                                   (qnorm p
                                   (real_sub (real_mul (x n) (y n))
                                   (real_mul (x n') (y n'))))
                                   e) [40]
                  proof
                    assume real_lt (real_of_num 0) e [41];
                    !N M.
                        (!n n'.
                             N <= n /\ N <= n'
                             ==> real_lt
                                 (qnorm p (real_sub (y n) (y n')))
                                 (real_div (real_div e (real_of_num 3))
                                 B))
                        ==> (!n n'.
                                 M <= n /\ M <= n'
                                 ==> real_lt
                                     (qnorm p (real_sub (x n) (x n')))
                                     (real_div
                                      (real_div e (real_of_num 3))
                                     B))
                        ==> (?N.
                                 !n n'.
                                     N <= n /\ N <= n'
                                     ==> real_lt
                                         (qnorm p
                                         (real_sub
                                          (real_mul (x n) (y n))
                                         (real_mul (x n') (y n'))))
                                         e) [42]
                    proof
                      let N M be num;
                      assume !n n'.
                                 N <= n /\ N <= n'
                                 ==> real_lt
                                     (qnorm p (real_sub (y n) (y n')))
                                     (real_div
                                      (real_div e (real_of_num 3))
                                     B) [43];
                      assume !n n'.
                                 M <= n /\ M <= n'
                                 ==> real_lt
                                     (qnorm p (real_sub (x n) (x n')))
                                     (real_div
                                      (real_div e (real_of_num 3))
                                     B) [44];
                      !m n.
                          MAX M N <= m /\ MAX M N <= n
                          ==> real_lt
                              (qnorm p
                              (real_sub (real_mul (x m) (y m))
                              (real_mul (x n) (y n))))
                              e [45]
                      proof
                        let m n be num;
                        N <= n
                        ==> M <= n
                        ==> N <= m
                        ==> M <= m
                        ==> real_lt
                            (qnorm p
                            (real_sub (real_mul (x m) (y m))
                            (real_mul (x n) (y n))))
                            e [46]
                        proof
                          assume N <= n [47];
                          assume M <= n [48];
                          assume N <= m [49];
                          assume M <= m [50];
                          real_le (real_of_num 0) (qnorm p (x m)) /\
                          real_le (qnorm p (x m)) B /\
                          real_le (real_of_num 0)
                          (qnorm p (real_sub (y m) (y n))) /\
                          real_le (qnorm p (real_sub (y m) (y n)))
                          (real_div (real_div e (real_of_num 3)) B) [51]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [QNORM_POS_LE; REAL_LT_IMP_LE]),14,33,32,31,36,35,41,44,43,50,49,48,47;
                          real_le
                          (real_mul (qnorm p (x m))
                          (qnorm p (real_sub (y m) (y n))))
                          (real_mul B
                          (real_div (real_div e (real_of_num 3)) B)) [52]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL2),14,33,32,31,36,35,41,44,43,50,49,48,47,51;
                          real_le (real_of_num 0) (qnorm p (y n)) /\
                          real_le (qnorm p (y n)) B /\
                          real_le (real_of_num 0)
                          (qnorm p (real_sub (x m) (x n))) /\
                          real_le (qnorm p (real_sub (x m) (x n)))
                          (real_div (real_div e (real_of_num 3)) B) [53]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [QNORM_POS_LE; REAL_LT_IMP_LE]),14,33,32,31,36,35,41,44,43,50,49,48,47;
                          real_le
                          (real_mul (qnorm p (y n))
                          (qnorm p (real_sub (x m) (x n))))
                          (real_mul B
                          (real_div (real_div e (real_of_num 3)) B)) [54]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL2),14,33,32,31,36,35,41,44,43,50,49,48,47,53;
                          real_le
                          (real_mul (qnorm p (x m))
                          (qnorm p (real_sub (y m) (y n))))
                          (real_mul B
                          (real_div (real_div e (real_of_num 3)) B)) /\
                          real_le
                          (real_mul (qnorm p (y n))
                          (qnorm p (real_sub (x m) (x n))))
                          (real_mul B
                          (real_div (real_div e (real_of_num 3)) B)) [55]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),14,33,32,31,36,35,41,44,43,50,49,48,47,52,54;
                          real_le
                          (real_add
                           (real_mul (qnorm p (x m))
                           (qnorm p (real_sub (y m) (y n))))
                          (real_mul (qnorm p (y n))
                          (qnorm p (real_sub (x m) (x n)))))
                          (real_add
                           (real_mul B
                           (real_div (real_div e (real_of_num 3)) B))
                          (real_mul B
                          (real_div (real_div e (real_of_num 3)) B))) [56]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_ADD2),14,33,32,31,36,35,41,44,43,50,49,48,47,55;
                          real_lt
                          (real_add (real_div e (real_of_num 3))
                          (real_div e (real_of_num 3)))
                          e [57]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),14,33,32,31,36,35,41,44,43,50,49,48,47;
                          real_lt
                          (real_add
                           (real_mul B
                           (real_div (real_div e (real_of_num 3)) B))
                          (real_mul B
                          (real_div (real_div e (real_of_num 3)) B)))
                          e [58]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_DIV_LMUL; REAL_LT_IMP_NZ]),14,33,32,31,36,35,41,44,43,50,49,48,47,57;
                          real_le
                          (real_add
                           (real_mul (qnorm p (x m))
                           (qnorm p (real_sub (y m) (y n))))
                          (real_mul (qnorm p (y n))
                          (qnorm p (real_sub (x m) (x n)))))
                          (real_add
                           (real_mul B
                           (real_div (real_div e (real_of_num 3)) B))
                          (real_mul B
                          (real_div (real_div e (real_of_num 3)) B))) /\
                          real_lt
                          (real_add
                           (real_mul B
                           (real_div (real_div e (real_of_num 3)) B))
                          (real_mul B
                          (real_div (real_div e (real_of_num 3)) B)))
                          e [59]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),14,33,32,31,36,35,41,44,43,50,49,48,47,56,58;
                          real_lt
                          (real_add
                           (real_mul (qnorm p (x m))
                           (qnorm p (real_sub (y m) (y n))))
                          (real_mul (qnorm p (y n))
                          (qnorm p (real_sub (x m) (x n)))))
                          e [60]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC REAL_LET_TRANS (parse_term "B * e / &3 / B + B * e / &3 / B")),14,33,32,31,36,35,41,44,43,50,49,48,47,59;
                          real_le
                          (qnorm p
                          (real_add
                           (real_mul (x m) (real_sub (y m) (y n)))
                          (real_mul (y n) (real_sub (x m) (x n)))))
                          (real_add
                           (real_mul (qnorm p (x m))
                           (qnorm p (real_sub (y m) (y n))))
                          (real_mul (qnorm p (y n))
                          (qnorm p (real_sub (x m) (x n)))))
                          ==> real_lt
                              (qnorm p
                              (real_add
                               (real_mul (x m) (real_sub (y m) (y n)))
                              (real_mul (y n) (real_sub (x m) (x n)))))
                              e [61]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] REAL_LET_TRANS)),14,33,32,31,36,35,41,44,43,50,49,48,47,60;
                          ((rational
                            (real_add
                             (real_mul (x m) (real_sub (y m) (y n)))
                            (real_mul (y n) (real_sub (x m) (x n))))
                            ==> rational
                                (real_mul (x m) (real_sub (y m) (y n))) /\
                                rational
                                (real_mul (y n) (real_sub (x m) (x n))))
                           ==> real_le
                               (qnorm p
                               (real_add
                                (real_mul (x m) (real_sub (y m) (y n)))
                               (real_mul (y n) (real_sub (x m) (x n)))))
                               (real_add
                                (qnorm p
                                (real_mul (x m) (real_sub (y m) (y n))))
                               (qnorm p
                               (real_mul (y n) (real_sub (x m) (x n))))))
                          ==> real_lt
                              (qnorm p
                              (real_add
                               (real_mul (x m) (real_sub (y m) (y n)))
                              (real_mul (y n) (real_sub (x m) (x n)))))
                              e [62]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [RATIONAL_CLOSED; QNORM_MUL]),14,33,32,31,36,35,41,44,43,50,49,48,47,61;
                          real_lt
                          (qnorm p
                          (real_add
                           (real_mul (x m) (real_sub (y m) (y n)))
                          (real_mul (y n) (real_sub (x m) (x n)))))
                          e [63] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (W
  ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) lhand rand) QNORM_TRIANGLE)) lhand)
     snd)),14,33,32,31,36,35,41,44,43,50,49,48,47,62;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBST1_TAC
  (REAL_ARITH
     (parse_term
        "(x:num->real) m * y m - x n * y n =\n      x m * (y m - y n) + y n * (x m - x n)"))),14,33,32,31,36,35,41,44,43,50,49,48,47,63;
                        (M <= m /\ N <= m) /\ M <= n /\ N <= n
                        ==> real_lt
                            (qnorm p
                            (real_sub (real_mul (x m) (y m))
                            (real_mul (x n) (y n))))
                            e [64]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),14,33,32,31,36,35,41,44,43,46;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "MAX M N <= n <=> M <= n /\\ N <= n")]),14,33,32,31,36,35,41,44,43,64;
                      !n n'.
                          MAX M N <= n /\ MAX M N <= n'
                          ==> real_lt
                              (qnorm p
                              (real_sub (real_mul (x n) (y n))
                              (real_mul (x n') (y n'))))
                              e [65]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "m:num"; parse_term "n:num"]),14,33,32,31,36,35,41,44,43,45;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "MAX M N")),14,33,32,31,36,35,41,44,43,65;
                    (?N.
                         !n n'.
                             N <= n /\ N <= n'
                             ==> real_lt
                                 (qnorm p (real_sub (x n) (x n')))
                                 (real_div (real_div e (real_of_num 3))
                                 B)) /\
                    (?N.
                         !n n'.
                             N <= n /\ N <= n'
                             ==> real_lt
                                 (qnorm p (real_sub (y n) (y n')))
                                 (real_div (real_div e (real_of_num 3))
                                 B))
                    ==> (?N.
                             !n n'.
                                 N <= n /\ N <= n'
                                 ==> real_lt
                                     (qnorm p
                                     (real_sub (real_mul (x n) (y n))
                                     (real_mul (x n') (y n'))))
                                     e) [66] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 (X_CHOOSE_TAC (parse_term "M:num"))
     (X_CHOOSE_TAC (parse_term "N:num")))),14,33,32,31,36,35,41,42;
                    (real_lt (real_of_num 0)
                     (real_div (real_div e (real_of_num 3)) B)
                     ==> (?N.
                              !n n'.
                                  N <= n /\ N <= n'
                                  ==> real_lt
                                      (qnorm p (real_sub (x n) (x n')))
                                      (real_div
                                       (real_div e (real_of_num 3))
                                      B))) /\
                    (real_lt (real_of_num 0)
                     (real_div (real_div e (real_of_num 3)) B)
                     ==> (?N.
                              !n n'.
                                  N <= n /\ N <= n'
                                  ==> real_lt
                                      (qnorm p (real_sub (y n) (y n')))
                                      (real_div
                                       (real_div e (real_of_num 3))
                                      B)))
                    ==> (?N.
                             !n n'.
                                 N <= n /\ N <= n'
                                 ==> real_lt
                                     (qnorm p
                                     (real_sub (real_mul (x n) (y n))
                                     (real_mul (x n') (y n'))))
                                     e) [67]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LT_DIV; REAL_ARITH (parse_term "&0 < &3")]),14,33,32,31,36,35,41,66;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "e / &3 / B")))),14,33,32,31,36,35,38,41,67;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),14,33,32,31,36,35,38,40;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "e:real")),14,33,32,31,36,35,38,39;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMP_IMP; AND_FORALL_THM]),14,33,32,31,36,35,37;
            ((!n. rational (y n)) /\
             (!e.
                  real_lt (real_of_num 0) e
                  ==> (?N.
                           !n n'.
                               N <= n /\ N <= n'
                               ==> real_lt
                                   (qnorm p (real_sub (y n) (y n')))
                                   e))) /\
            (!n. rational (x n)) /\
            (!e.
                 real_lt (real_of_num 0) e
                 ==> (?N.
                          !n n'.
                              N <= n /\ N <= n'
                              ==> real_lt
                                  (qnorm p (real_sub (x n) (x n')))
                                  e))
            ==> (!e.
                     real_lt (real_of_num 0) e
                     ==> (?N.
                              !n n'.
                                  N <= n /\ N <= n'
                                  ==> real_lt
                                      (qnorm p
                                      (real_sub (real_mul (x n) (y n))
                                      (real_mul (x n') (y n'))))
                                      e)) [68]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),14,33,32,31,34;
            cauchy_in (qadic_metric p) y
            ==> cauchy_in (qadic_metric p) x
            ==> cauchy_in (qadic_metric p) (\n. real_mul (x n) (y n)) [69]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [cauchy_in; QADIC_METRIC; IN; RATIONAL_CLOSED; IMP_IMP]),14,33,32,31,68;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (CONJUNCTS_THEN MP_TAC)),14,16,33,32,31,69;
        qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?B. &0 < B /\\\n          (!n:num. qnorm p (x n) <= B) /\\\n          (!n:num. qnorm p (y n) <= B)")
  STRIP_ASSUME_TAC),14,16,29,30;
      qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),14,15;
    qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),13;
    prime p'
    ==> cauchy_in (qadic_metric p') x /\ cauchy_in (qadic_metric p') y
    ==> cauchy_in (qadic_metric p') (\n. real_mul (x n) (y n)) [70]
      by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "p':num"), (parse_term "p:num"))),12;
    cauchy_in (qadic_metric p') x /\ cauchy_in (qadic_metric p') y
    ==> cauchy_in (qadic_metric p') (\n. real_mul (x n) (y n)) [71]
      by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "prime p'") MP_TAC),3,11,70;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "qadic_metric p = qadic_metric p'") SUBST1_TAC),3,10,71;
qed
  by MIZ3_HOL_BRANCHES [] 1 (ABBREV_TAC (parse_term "p' = if prime p then p else 2")),2;
|miz})) in
  let padic_multiplication_exists = Miz3_inline.prove
   (`!p. ?plus.
        continuous_map
         (prod_topology (padic_topology p) (padic_topology p),padic_topology p)
         (\(a,b). plus a b) /\
        !x y. rational x /\ rational y
              ==> plus (padic_of_rational x) (padic_of_rational y) =
                  padic_of_rational (x * y)`,
    ("@binding:Examples/padics.ml:758:36:__miz3_local_37258:0", {miz|!p.
    ?plus.
        continuous_map
        (prod_topology (padic_topology p) (padic_topology p),
         padic_topology p)
        (\(a,b). plus a b) /\
        (!x y.
             rational x /\ rational y
             ==> plus (padic_of_rational x) (padic_of_rational y) =
                 padic_of_rational (real_mul x y)) [1]
proof
  let p be num;
  !x.
      (!n. x n IN rational)
      ==> (!h x'.
               h = (\n. padic_of_rational (x' n))
               ==> (!n. x' n IN rational)
               ==> cauchy_in (padic_metric p)
                   (\n. padic_of_rational (x n))
               ==> cauchy_in (padic_metric p) h
               ==> cauchy_in (padic_metric p)
                   (\x'.
                        padic_of_rational
                        (real_mul
                         (rational_of_padic (padic_of_rational (x x')))
                        (rational_of_padic (h x'))))) [2]
  proof
    let x be num->real;
    (!n. x n IN rational)
    ==> (!h x'.
    h = (\n. padic_of_rational (x' n))
    ==> (!n. x' n IN rational)
    ==> cauchy_in (padic_metric p) (\n. padic_of_rational (x n))
    ==> cauchy_in (padic_metric p) h
    ==> cauchy_in (padic_metric p)
       (\x'.
            padic_of_rational
            (real_mul (rational_of_padic (padic_of_rational (x x')))
            (rational_of_padic (h x'))))) [3]
    proof
      assume !n. x n IN rational [4];
      !y.
          (!n. y n IN rational)
          ==> cauchy_in (padic_metric p) (\n. padic_of_rational (x n))
          ==> cauchy_in (padic_metric p) (\n. padic_of_rational (y n))
          ==> cauchy_in (padic_metric p)
              (\x'.
                   padic_of_rational
                   (real_mul
                    (rational_of_padic (padic_of_rational (x x')))
                   (rational_of_padic (padic_of_rational (y x'))))) [5]
      proof
        let y be num->real;
        (!n. y n IN rational)
        ==> cauchy_in (padic_metric p) (\n. padic_of_rational (x n))
        ==> cauchy_in (padic_metric p) (\n. padic_of_rational (y n))
        ==> cauchy_in (padic_metric p)
            (\x'.
                 padic_of_rational
                 (real_mul
                  (rational_of_padic (padic_of_rational (x x')))
                 (rational_of_padic (padic_of_rational (y x'))))) [6]
        proof
          assume !n. y n IN rational [7];
          (!n. rational (y n))
          ==> (!n. rational (x n))
          ==> (!e.
                   real_lt (real_of_num 0) e
                   ==> (?N.
                            !n n'.
                                N <= n /\ N <= n'
                                ==> real_lt
                                    (pdist p
                                    (padic_of_rational (x n),
                                     padic_of_rational (x n')))
                                    e))
          ==> (!e.
                   real_lt (real_of_num 0) e
                   ==> (?N.
                            !n n'.
                                N <= n /\ N <= n'
                                ==> real_lt
                                    (pdist p
                                    (padic_of_rational (y n),
                                     padic_of_rational (y n')))
                                    e))
          ==> (!e.
                   real_lt (real_of_num 0) e
                   ==> (?N.
                            !n n'.
                                N <= n /\ N <= n'
                                ==> real_lt
                                    (pdist p
                                    (padic_of_rational
                                     (real_mul (x n) (y n)),
                                     padic_of_rational
                                     (real_mul (x n') (y n'))))
                                    e)) [8]
          proof
            assume !n. rational (y n) [9];
            assume !n. rational (x n) [10];
            prime p
            ==> (((!n. x n IN rational) /\
                  (!e.
                       real_lt (real_of_num 0) e
                       ==> (?N.
                                !n n'.
                                    N <= n /\ N <= n'
                                    ==> real_lt
                                        (if prime p
                                         then qnorm p
                                              (real_sub (x n) (x n'))
                                         else qnorm 2
                                              (real_sub (x n) (x n')))
                                        e))) /\
                 (!n. y n IN rational) /\
                 (!e.
                      real_lt (real_of_num 0) e
                      ==> (?N.
                               !n n'.
                                   N <= n /\ N <= n'
                                   ==> real_lt
                                       (if prime p
                                        then qnorm p
                                             (real_sub (y n) (y n'))
                                        else qnorm 2
                                             (real_sub (y n) (y n')))
                                       e))
                 ==> (!n. real_mul (x n) (y n) IN rational) /\
                     (!e.
                          real_lt (real_of_num 0) e
                          ==> (?N.
                                   !n n'.
                                       N <= n /\ N <= n'
                                       ==> real_lt
                                           (if prime p
                                            then qnorm p
                                                 (real_sub
                                                  (real_mul (x n)
                                                  (y n))
                                                 (real_mul (x n')
                                                 (y n')))
                                            else qnorm 2
                                                 (real_sub
                                                  (real_mul (x n)
                                                  (y n))
                                                 (real_mul (x n')
                                                 (y n'))))
                                           e)))
            ==> (!e.
                     real_lt (real_of_num 0) e
                     ==> (?N.
                              !n n'.
                                  N <= n /\ N <= n'
                                  ==> real_lt
                                      (qnorm (if prime p then p else 2)
                                      (real_sub (x n) (x n')))
                                      e))
            ==> (!e.
                     real_lt (real_of_num 0) e
                     ==> (?N.
                              !n n'.
                                  N <= n /\ N <= n'
                                  ==> real_lt
                                      (qnorm (if prime p then p else 2)
                                      (real_sub (y n) (y n')))
                                      e))
            ==> (!e.
                     real_lt (real_of_num 0) e
                     ==> (?N.
                              !n n'.
                                  N <= n /\ N <= n'
                                  ==> real_lt
                                      (qnorm (if prime p then p else 2)
                                      (real_sub (real_mul (x n) (y n))
                                      (real_mul (x n') (y n'))))
                                      e)) [11]
            proof
              assume prime p [12];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [IN; RATIONAL_CLOSED]),10,9,12;
            ~prime p
            ==> (((!n. x n IN rational) /\
                  (!e.
                       real_lt (real_of_num 0) e
                       ==> (?N.
                                !n n'.
                                    N <= n /\ N <= n'
                                    ==> real_lt
                                        (if prime p
                                         then qnorm p
                                              (real_sub (x n) (x n'))
                                         else qnorm 2
                                              (real_sub (x n) (x n')))
                                        e))) /\
                 (!n. y n IN rational) /\
                 (!e.
                      real_lt (real_of_num 0) e
                      ==> (?N.
                               !n n'.
                                   N <= n /\ N <= n'
                                   ==> real_lt
                                       (if prime p
                                        then qnorm p
                                             (real_sub (y n) (y n'))
                                        else qnorm 2
                                             (real_sub (y n) (y n')))
                                       e))
                 ==> (!n. real_mul (x n) (y n) IN rational) /\
                     (!e.
                          real_lt (real_of_num 0) e
                          ==> (?N.
                                   !n n'.
                                       N <= n /\ N <= n'
                                       ==> real_lt
                                           (if prime p
                                            then qnorm p
                                                 (real_sub
                                                  (real_mul (x n)
                                                  (y n))
                                                 (real_mul (x n')
                                                 (y n')))
                                            else qnorm 2
                                                 (real_sub
                                                  (real_mul (x n)
                                                  (y n))
                                                 (real_mul (x n')
                                                 (y n'))))
                                           e)))
            ==> (!e.
                     real_lt (real_of_num 0) e
                     ==> (?N.
                              !n n'.
                                  N <= n /\ N <= n'
                                  ==> real_lt
                                      (qnorm (if prime p then p else 2)
                                      (real_sub (x n) (x n')))
                                      e))
            ==> (!e.
                     real_lt (real_of_num 0) e
                     ==> (?N.
                              !n n'.
                                  N <= n /\ N <= n'
                                  ==> real_lt
                                      (qnorm (if prime p then p else 2)
                                      (real_sub (y n) (y n')))
                                      e))
            ==> (!e.
                     real_lt (real_of_num 0) e
                     ==> (?N.
                              !n n'.
                                  N <= n /\ N <= n'
                                  ==> real_lt
                                      (qnorm (if prime p then p else 2)
                                      (real_sub (real_mul (x n) (y n))
                                      (real_mul (x n') (y n'))))
                                      e)) [13]
            proof
              assume ~prime p [14];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [IN; RATIONAL_CLOSED]),10,9,14;
            (((!n. x n IN rational) /\
              (!e.
                   real_lt (real_of_num 0) e
                   ==> (?N.
                            !n n'.
                                N <= n /\ N <= n'
                                ==> real_lt
                                    (if prime p
                                     then qnorm p
                                          (real_sub (x n) (x n'))
                                     else qnorm 2
                                          (real_sub (x n) (x n')))
                                    e))) /\
             (!n. y n IN rational) /\
             (!e.
                  real_lt (real_of_num 0) e
                  ==> (?N.
                           !n n'.
                               N <= n /\ N <= n'
                               ==> real_lt
                                   (if prime p
                                    then qnorm p
                                         (real_sub (y n) (y n'))
                                    else qnorm 2
                                         (real_sub (y n) (y n')))
                                   e))
             ==> (!n. real_mul (x n) (y n) IN rational) /\
                 (!e.
                      real_lt (real_of_num 0) e
                      ==> (?N.
                               !n n'.
                                   N <= n /\ N <= n'
                                   ==> real_lt
                                       (if prime p
                                        then qnorm p
                                             (real_sub
                                              (real_mul (x n) (y n))
                                             (real_mul (x n') (y n')))
                                        else qnorm 2
                                             (real_sub
                                              (real_mul (x n) (y n))
                                             (real_mul (x n') (y n'))))
                                       e)))
            ==> (!e.
                     real_lt (real_of_num 0) e
                     ==> (?N.
                              !n n'.
                                  N <= n /\ N <= n'
                                  ==> real_lt
                                      (qnorm (if prime p then p else 2)
                                      (real_sub (x n) (x n')))
                                      e))
            ==> (!e.
                     real_lt (real_of_num 0) e
                     ==> (?N.
                              !n n'.
                                  N <= n /\ N <= n'
                                  ==> real_lt
                                      (qnorm (if prime p then p else 2)
                                      (real_sub (y n) (y n')))
                                      e))
            ==> (!e.
                     real_lt (real_of_num 0) e
                     ==> (?N.
                              !n n'.
                                  N <= n /\ N <= n'
                                  ==> real_lt
                                      (qnorm (if prime p then p else 2)
                                      (real_sub (real_mul (x n) (y n))
                                      (real_mul (x n') (y n'))))
                                      e)) [15]
              by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "prime p")),10,9,11,13;
            (cauchy_in (qadic_metric p) x /\
             cauchy_in (qadic_metric p) y
             ==> cauchy_in (qadic_metric p) (\n. real_mul (x n) (y n)))
            ==> (!e.
                     real_lt (real_of_num 0) e
                     ==> (?N.
                              !n n'.
                                  N <= n /\ N <= n'
                                  ==> real_lt
                                      (qnorm (if prime p then p else 2)
                                      (real_sub (x n) (x n')))
                                      e))
            ==> (!e.
                     real_lt (real_of_num 0) e
                     ==> (?N.
                              !n n'.
                                  N <= n /\ N <= n'
                                  ==> real_lt
                                      (qnorm (if prime p then p else 2)
                                      (real_sub (y n) (y n')))
                                      e))
            ==> (!e.
                     real_lt (real_of_num 0) e
                     ==> (?N.
                              !n n'.
                                  N <= n /\ N <= n'
                                  ==> real_lt
                                      (qnorm (if prime p then p else 2)
                                      (real_sub (real_mul (x n) (y n))
                                      (real_mul (x n') (y n'))))
                                      e)) [16]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [cauchy_in; QADIC_METRIC]),10,9,15;
            (!e.
                 real_lt (real_of_num 0) e
                 ==> (?N.
                          !n n'.
                              N <= n /\ N <= n'
                              ==> real_lt
                                  (qnorm (if prime p then p else 2)
                                  (real_sub (x n) (x n')))
                                  e))
            ==> (!e.
                     real_lt (real_of_num 0) e
                     ==> (?N.
                              !n n'.
                                  N <= n /\ N <= n'
                                  ==> real_lt
                                      (qnorm (if prime p then p else 2)
                                      (real_sub (y n) (y n')))
                                      e))
            ==> (!e.
                     real_lt (real_of_num 0) e
                     ==> (?N.
                              !n n'.
                                  N <= n /\ N <= n'
                                  ==> real_lt
                                      (qnorm (if prime p then p else 2)
                                      (real_sub (real_mul (x n) (y n))
                                      (real_mul (x n') (y n'))))
                                      e)) [17]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (exec_tactic "let lemma =\n  Miz3_import_facts.get\n    \"@binding:Examples/padics.ml:710:14:__miz3_local_34807:0\" in\nMP_TAC\n  (ISPECL\n     [parse_term \"p:num\"; parse_term \"x:num->real\"; parse_term \"y:num->real\"]\n     lemma)"),10,9,16;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [PDIST_ALT; RATIONAL_CLOSED]),10,9,17;
          (!e.
               real_lt (real_of_num 0) e
               ==> (?N.
                        !n n'.
                            N <= n /\ N <= n'
                            ==> real_lt
                                (pdist p
                                (padic_of_rational (x n),
                                 padic_of_rational (x n')))
                                e))
          ==> (!e.
                   real_lt (real_of_num 0) e
                   ==> (?N.
                            !n n'.
                                N <= n /\ N <= n'
                                ==> real_lt
                                    (pdist p
                                    (padic_of_rational (y n),
                                     padic_of_rational (y n')))
                                    e))
          ==> (!e.
                   real_lt (real_of_num 0) e
                   ==> (?N.
                            !n n'.
                                N <= n /\ N <= n'
                                ==> real_lt
                                    (pdist p
                                    (padic_of_rational
                                     (real_mul (x n) (y n)),
                                     padic_of_rational
                                     (real_mul (x n') (y n'))))
                                    e)) [18]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [IN])),4,7,8;
          (!e.
               real_lt (real_of_num 0) e
               ==> (?N.
                        !n n'.
                            N <= n /\ N <= n'
                            ==> real_lt
                                (mdist (padic_metric p)
                                (padic_of_rational (x n),
                                 padic_of_rational (x n')))
                                e))
          ==> (!e.
                   real_lt (real_of_num 0) e
                   ==> (?N.
                            !n n'.
                                N <= n /\ N <= n'
                                ==> real_lt
                                    (mdist (padic_metric p)
                                    (padic_of_rational (y n),
                                     padic_of_rational (y n')))
                                    e))
          ==> (!e.
                   real_lt (real_of_num 0) e
                   ==> (?N.
                            !n n'.
                                N <= n /\ N <= n'
                                ==> real_lt
                                    (mdist (padic_metric p)
                                    (padic_of_rational
                                     (real_mul
                                      (rational_of_padic
                                      (padic_of_rational (x n)))
                                     (rational_of_padic
                                     (padic_of_rational (y n)))),
                                     padic_of_rational
                                     (real_mul
                                      (rational_of_padic
                                      (padic_of_rational (x n')))
                                     (rational_of_padic
                                     (padic_of_rational (y n'))))))
                                    e)) [19]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [rational_of_padic; GSYM pdist]),4,7,18;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [cauchy_in; MSPACE_PADIC_METRIC; IN_UNIV]),4,7,19;
      qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),4,6;
      !x'.
          (!n. x' n IN rational)
          ==> cauchy_in (padic_metric p) (\n. padic_of_rational (x n))
          ==> cauchy_in (padic_metric p) (\n. padic_of_rational (x' n))
          ==> cauchy_in (padic_metric p)
              (\x''.
                   padic_of_rational
                   (real_mul
                    (rational_of_padic (padic_of_rational (x x'')))
                   (rational_of_padic (padic_of_rational (x' x''))))) [20]
        by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "y:num->real")),4,5;
      !x' h.
          h = (\n. padic_of_rational (x' n))
          ==> (!n. x' n IN rational)
          ==> cauchy_in (padic_metric p) (\n. padic_of_rational (x n))
          ==> cauchy_in (padic_metric p) h
          ==> cauchy_in (padic_metric p)
              (\x'.
                   padic_of_rational
                   (real_mul
                    (rational_of_padic (padic_of_rational (x x')))
                   (rational_of_padic (h x')))) [21]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FORALL_UNWIND_THM2]),4,20;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),4,21;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
  !x g.
      g = (\n. padic_of_rational (x n)) /\ (!n. x n IN rational)
      ==> (!h x.
               h = (\n. padic_of_rational (x n)) /\
               (!n. x n IN rational)
               ==> cauchy_in (padic_metric p) g /\
                   cauchy_in (padic_metric p) h
               ==> cauchy_in (padic_metric p)
                   (\x.
                        padic_of_rational
                        (real_mul (rational_of_padic (g x))
                        (rational_of_padic (h x))))) [22]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ; FORALL_UNWIND_THM2]),2;
  !g x.
      g = (\n. padic_of_rational (x n)) /\ (!n. x n IN rational)
      ==> (!h x.
               h = (\n. padic_of_rational (x n)) /\
               (!n. x n IN rational)
               ==> cauchy_in (padic_metric p) g /\
                   cauchy_in (padic_metric p) h
               ==> cauchy_in (padic_metric p)
                   (\x.
                        padic_of_rational
                        (real_mul (rational_of_padic (g x))
                        (rational_of_padic (h x))))) [23]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),22;
  !g.
      (?x. g = (\n. padic_of_rational (x n)) /\ (!n. x n IN rational))
      ==> (!h.
               (?x.
                    h = (\n. padic_of_rational (x n)) /\
                    (!n. x n IN rational))
               ==> cauchy_in (padic_metric p) g /\
                   cauchy_in (padic_metric p) h
               ==> cauchy_in (padic_metric p)
                   (\x.
                        padic_of_rational
                        (real_mul (rational_of_padic (g x))
                        (rational_of_padic (h x))))) [24]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LEFT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM]),23;
  !g.
      (?x.
           (!n. g n = padic_of_rational (x n)) /\ (!n. x n IN rational))
      ==> (!h.
               (?x.
                    (!n. h n = padic_of_rational (x n)) /\
                    (!n. x n IN rational))
               ==> cauchy_in (padic_metric p) g /\
                   cauchy_in (padic_metric p) h
               ==> cauchy_in (padic_metric p)
                   (\x.
                        padic_of_rational
                        (real_mul (rational_of_padic (g x))
                        (rational_of_padic (h x))))) [25]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM FUN_EQ_THM]),24;
  !g h.
      (!n. ?x. g n = padic_of_rational x /\ x IN rational)
      ==> (!n. ?x. h n = padic_of_rational x /\ x IN rational)
      ==> cauchy_in (padic_metric p) g /\ cauchy_in (padic_metric p) h
      ==> cauchy_in (padic_metric p)
          (\x.
               padic_of_rational
               (real_mul (rational_of_padic (g x))
               (rational_of_padic (h x)))) [26]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SKOLEM_THM; RIGHT_FORALL_IMP_THM; FORALL_AND_THM]),25;
  !g h.
      (!n. g n IN prational)
      ==> (!n. h n IN prational)
      ==> cauchy_in (padic_metric p) g /\ cauchy_in (padic_metric p) h
      ==> cauchy_in (padic_metric p)
          (\x.
               padic_of_rational
               (real_mul (rational_of_padic (g x))
               (rational_of_padic (h x)))) [27]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM IMAGE_PADIC_OF_RATIONAL_RATIONAL; IN_IMAGE]),26;
  !g h.
      cauchy_in (submetric (padic_metric p) prational) g /\
      cauchy_in (submetric (padic_metric p) prational) h
      ==> cauchy_in (padic_metric p)
          (\x.
               padic_of_rational
               (real_mul (rational_of_padic (g x))
               (rational_of_padic (h x)))) [28]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [CAUCHY_IN_SUBMETRIC;
  TAUT
    (parse_term
       "(p /\\ p') /\\ q /\\ q' ==> r <=> p ==> q ==> p' /\\ q' ==> r")]),27;
  !g h.
      cauchy_in
      (prod_metric (submetric (padic_metric p) prational)
      (submetric (padic_metric p) prational))
      (\a. g a,h a)
      ==> cauchy_in (padic_metric p)
          ((\(x,y).
                padic_of_rational
                (real_mul (rational_of_padic x) (rational_of_padic y))) o
           (\a. g a,h a)) [29]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CAUCHY_IN_PROD_METRIC; o_DEF; ETA_AX]),28;
  cauchy_continuous_map
  (prod_metric (submetric (padic_metric p) prational)
   (submetric (padic_metric p) prational),
   padic_metric p)
  (\(x,y).
       padic_of_rational
       (real_mul (rational_of_padic x) (rational_of_padic y))) [30]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [cauchy_continuous_map; FORALL_PAIR_FUN_THM]),29;
  !plus.
      continuous_map
      (prod_topology (padic_topology p) (padic_topology p),
       padic_topology p)
      (\(a,b). plus a b) /\
      (!p1 p2.
           p1,p2 IN prational CROSS prational
           ==> plus p1 p2 =
               padic_of_rational
               (real_mul (rational_of_padic p1) (rational_of_padic p2)))
      ==> continuous_map
          (prod_topology (padic_topology p) (padic_topology p),
           padic_topology p)
          (\(a,b). plus a b) /\
          (!x y.
               rational x /\ rational y
               ==> plus (padic_of_rational x) (padic_of_rational y) =
                   padic_of_rational (real_mul x y)) [31]
  proof
    let plus be padic->padic->padic;
    continuous_map
    (prod_topology (padic_topology p) (padic_topology p),padic_topology p)
    (\(a,b). plus a b) /\
    (!p1 p2.
    p1 IN rational /\ p2 IN rational
    ==> plus (padic_of_rational p1) (padic_of_rational p2) =
    padic_of_rational (real_mul p1 p2))
    ==> (!x y.
    rational x /\ rational y
    ==> plus (padic_of_rational x) (padic_of_rational y) =
       padic_of_rational (real_mul x y)) [32] from SIMP_TAC [IN];
    continuous_map
    (prod_topology (padic_topology p) (padic_topology p),padic_topology p)
    (\(a,b). plus a b) /\
    (!p1 p2.
    p1 IN rational /\ p2 IN rational
    ==> plus (padic_of_rational p1) (padic_of_rational p2) =
    padic_of_rational
    (real_mul (rational_of_padic (padic_of_rational p1))
    (rational_of_padic (padic_of_rational p2))))
    ==> continuous_map
    (prod_topology (padic_topology p) (padic_topology p),padic_topology p)
    (\(a,b). plus a b) /\
    (!x y.
    rational x /\ rational y
    ==> plus (padic_of_rational x) (padic_of_rational y) =
       padic_of_rational (real_mul x y)) [33]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [rational_of_padic]),32;
    continuous_map
    (prod_topology (padic_topology p) (padic_topology p),padic_topology p)
    (\(a,b). plus a b) /\
    (!p1 p2.
    p1 IN prational /\ p2 IN prational
    ==> plus p1 p2 =
    padic_of_rational
    (real_mul (rational_of_padic p1) (rational_of_padic p2)))
    ==> continuous_map
    (prod_topology (padic_topology p) (padic_topology p),padic_topology p)
    (\(a,b). plus a b) /\
    (!x y.
    rational x /\ rational y
    ==> plus (padic_of_rational x) (padic_of_rational y) =
       padic_of_rational (real_mul x y)) [34]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM IMAGE_PADIC_OF_RATIONAL_RATIONAL; FORALL_IN_IMAGE_2]),33;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_CROSS]),34;
  !g.
      continuous_map
      (prod_topology (padic_topology p) (padic_topology p),
       padic_topology p)
      (\(a,b). g a b) /\
      (!p1 p2.
           p1,p2 IN prational CROSS prational
           ==> g p1 p2 =
               padic_of_rational
               (real_mul (rational_of_padic p1) (rational_of_padic p2)))
      ==> continuous_map
          (prod_topology (padic_topology p) (padic_topology p),
           padic_topology p)
          (\(a,b). g a b) /\
          (!x y.
               rational x /\ rational y
               ==> g (padic_of_rational x) (padic_of_rational y) =
                   padic_of_rational (real_mul x y)) [35]
    by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "plus:padic->padic->padic")),31;
  (?g.
       continuous_map
       (prod_topology (padic_topology p) (padic_topology p),
        padic_topology p)
       (\(a,b). g a b) /\
       (!p1 p2.
            p1,p2 IN prational CROSS prational
            ==> g p1 p2 =
                padic_of_rational
                (real_mul (rational_of_padic p1)
                (rational_of_padic p2))))
  ==> (?plus.
           continuous_map
           (prod_topology (padic_topology p) (padic_topology p),
            padic_topology p)
           (\(a,b). plus a b) /\
           (!x y.
                rational x /\ rational y
                ==> plus (padic_of_rational x) (padic_of_rational y) =
                    padic_of_rational (real_mul x y))) [36]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC MONO_EXISTS),35;
  (?g.
       continuous_map
       (prod_topology (padic_topology p) (padic_topology p),
        padic_topology p)
       g /\
       (!x.
            x IN prational CROSS prational
            ==> g x =
                (\(x,y).
                     padic_of_rational
                     (real_mul (rational_of_padic x)
                     (rational_of_padic y)))
                x))
  ==> (?plus.
           continuous_map
           (prod_topology (padic_topology p) (padic_topology p),
            padic_topology p)
           (\(a,b). plus a b) /\
           (!x y.
                rational x /\ rational y
                ==> plus (padic_of_rational x) (padic_of_rational y) =
                    padic_of_rational (real_mul x y))) [37]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXISTS_CURRY; FORALL_PAIR_THM]),36;
  (cauchy_continuous_map
   (prod_metric (submetric (padic_metric p) prational)
    (submetric (padic_metric p) prational),
    padic_metric p)
   (\(x,y).
        padic_of_rational
        (real_mul (rational_of_padic x) (rational_of_padic y)))
   ==> (?g.
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),
             padic_topology p)
            g /\
            (!x.
                 x IN prational CROSS prational
                 ==> g x =
                     (\(x,y).
                          padic_of_rational
                          (real_mul (rational_of_padic x)
                          (rational_of_padic y)))
                     x)))
  ==> (?plus.
           continuous_map
           (prod_topology (padic_topology p) (padic_topology p),
            padic_topology p)
           (\(a,b). plus a b) /\
           (!x y.
                rational x /\ rational y
                ==> plus (padic_of_rational x) (padic_of_rational y) =
                    padic_of_rational (real_mul x y))) [38]
    by MIZ3_HOL_BRANCHES [] 2 (ANTS_TAC),30,37;
  (mcomplete (padic_metric p) /\
   cauchy_continuous_map
   (submetric (prod_metric (padic_metric p) (padic_metric p))
    (prational CROSS prational),
    padic_metric p)
   (\(x,y).
        padic_of_rational
        (real_mul (rational_of_padic x) (rational_of_padic y)))
   ==> (?g.
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),
             padic_topology p)
            g /\
            (!x.
                 x IN prational CROSS prational
                 ==> g x =
                     (\(x,y).
                          padic_of_rational
                          (real_mul (rational_of_padic x)
                          (rational_of_padic y)))
                     x)))
  ==> (?plus.
           continuous_map
           (prod_topology (padic_topology p) (padic_topology p),
            padic_topology p)
           (\(a,b). plus a b) /\
           (!x y.
                rational x /\ rational y
                ==> plus (padic_of_rational x) (padic_of_rational y) =
                    padic_of_rational (real_mul x y))) [39]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MCOMPLETE_PADIC_METRIC; SUBMETRIC_PROD_METRIC]),38;
  (mcomplete (padic_metric p) /\
   cauchy_continuous_map
   (submetric (prod_metric (padic_metric p) (padic_metric p))
    (prational CROSS prational),
    padic_metric p)
   (\(x,y).
        padic_of_rational
        (real_mul (rational_of_padic x) (rational_of_padic y)))
   ==> (?g.
            continuous_map
            (subtopology
             (prod_topology (padic_topology p) (padic_topology p))
             ((:padic) CROSS (:padic)),
             padic_topology p)
            g /\
            (!x.
                 x IN prational CROSS prational
                 ==> g x =
                     (\(x,y).
                          padic_of_rational
                          (real_mul (rational_of_padic x)
                          (rational_of_padic y)))
                     x)))
  ==> (?plus.
           continuous_map
           (prod_topology (padic_topology p) (padic_topology p),
            padic_topology p)
           (\(a,b). plus a b) /\
           (!x y.
                rational x /\ rational y
                ==> plus (padic_of_rational x) (padic_of_rational y) =
                    padic_of_rational (real_mul x y))) [40]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CROSS_UNIV; SUBTOPOLOGY_UNIV]),39;
  (mcomplete (padic_metric p) /\
   cauchy_continuous_map
   (submetric (prod_metric (padic_metric p) (padic_metric p))
    (prational CROSS prational),
    padic_metric p)
   (\(x,y).
        padic_of_rational
        (real_mul (rational_of_padic x) (rational_of_padic y)))
   ==> (?g.
            continuous_map
            (subtopology
             (prod_topology (mtopology (padic_metric p))
             (mtopology (padic_metric p)))
             ((mtopology (padic_metric p) closure_of prational) CROSS
              (mtopology (padic_metric p) closure_of prational)),
             mtopology (padic_metric p))
            g /\
            (!x.
                 x IN prational CROSS prational
                 ==> g x =
                     (\(x,y).
                          padic_of_rational
                          (real_mul (rational_of_padic x)
                          (rational_of_padic y)))
                     x)))
  ==> (?plus.
           continuous_map
           (prod_topology (padic_topology p) (padic_topology p),
            padic_topology p)
           (\(a,b). plus a b) /\
           (!x y.
                rational x /\ rational y
                ==> plus (padic_of_rational x) (padic_of_rational y) =
                    padic_of_rational (real_mul x y))) [41]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM padic_topology; CLOSURE_OF_PRATIONAL]),40;
  (mcomplete (padic_metric p) /\
   cauchy_continuous_map
   (submetric (prod_metric (padic_metric p) (padic_metric p))
    (prational CROSS prational),
    padic_metric p)
   (\(x,y).
        padic_of_rational
        (real_mul (rational_of_padic x) (rational_of_padic y)))
   ==> (?g.
            continuous_map
            (subtopology
             (mtopology
             (prod_metric (padic_metric p) (padic_metric p)))
             (mtopology (prod_metric (padic_metric p) (padic_metric p)) closure_of
              prational CROSS prational),
             mtopology (padic_metric p))
            g /\
            (!x.
                 x IN prational CROSS prational
                 ==> g x =
                     (\(x,y).
                          padic_of_rational
                          (real_mul (rational_of_padic x)
                          (rational_of_padic y)))
                     x)))
  ==> (?plus.
           continuous_map
           (prod_topology (padic_topology p) (padic_topology p),
            padic_topology p)
           (\(a,b). plus a b) /\
           (!x y.
                rational x /\ rational y
                ==> plus (padic_of_rational x) (padic_of_rational y) =
                    padic_of_rational (real_mul x y))) [42]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MTOPOLOGY_PROD_METRIC; CLOSURE_OF_CROSS]),41;
qed by MIZ3_HOL_BRANCHES [] 1 (MP_TAC
  (ISPECL
     [parse_term "prod_metric (padic_metric p) (padic_metric p)";
     parse_term "padic_metric p";
     parse_term
       "\\(x,y). padic_of_rational\n           (rational_of_padic x * rational_of_padic y)";
     parse_term "prational CROSS prational"]
     CAUCHY_CONTINUOUS_MAP_EXTENDS_TO_CONTINUOUS_CLOSURE_OF)),42;
|miz})) in
  let th = new_specification ["padic_mul"]
    (REWRITE_RULE[SKOLEM_THM] padic_multiplication_exists) in
  CONJ_PAIR(REWRITE_RULE[FORALL_AND_THM] th);;

let padic_of_num = new_definition
 `padic_of_num n = padic_of_rational(&n)`;;

let padic_neg = new_definition
 `padic_neg p x = padic_mul p (padic_of_rational(-- &1)) x`;;

let padic_sub = new_definition
 `padic_sub p x y = padic_add p x (padic_neg p y)`;;

let PADIC_NEG_OF_RATIONAL = Miz3_inline.prove
 (`!p x. rational x
         ==> padic_neg p (padic_of_rational x) =
             padic_of_rational (--x)`,
  ("@binding:Examples/padics.ml:818:4:PADIC_NEG_OF_RATIONAL:0", {miz|forall p x.
    rational x
    ==> padic_neg p (padic_of_rational x) = padic_of_rational (--x) by (SIMP_TAC [padic_neg; PADIC_MUL_OF_RATIONAL; RATIONAL_CLOSED] THEN REWRITE_TAC [REAL_MUL_LNEG; REAL_MUL_LID]);
|miz}));;

let PADIC_SUB_OF_RATIONAL = Miz3_inline.prove
 (`!p x y.
         rational x /\ rational y
         ==> padic_sub p (padic_of_rational x) (padic_of_rational y) =
             padic_of_rational (x - y)`,
  ("@binding:Examples/padics.ml:825:4:PADIC_SUB_OF_RATIONAL:0", {miz|forall p x y.
    rational x /\ rational y
    ==> padic_sub p (padic_of_rational x) (padic_of_rational y) =
        padic_of_rational (x - y) by SIMP_TAC
  [padic_sub;
  PADIC_NEG_OF_RATIONAL;
  PADIC_ADD_OF_RATIONAL;
  RATIONAL_CLOSED;
  real_sub];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Continuity lemmas.                                                        *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_PADIC_ADD = Miz3_inline.prove
 (`!p top f g:A->padic.
      continuous_map (top,padic_topology p) f /\
      continuous_map (top,padic_topology p) g
      ==> continuous_map (top,padic_topology p) (\x. padic_add p (f x) (g x))`,
  ("@binding:Examples/padics.ml:837:4:CONTINUOUS_MAP_PADIC_ADD:0", {miz|!p (top:(A)topology) f g. (continuous_map (top,padic_topology p) f /\
continuous_map (top,padic_topology p) g
==> continuous_map (top,padic_topology p) (\x. padic_add p (f x) (g x)))
proof
  let p be num;
  let top be (A)topology;
  let f g be A->padic;
  assume continuous_map (top,padic_topology p) f /\
  continuous_map (top,padic_topology p) g [hyp];
  (\x. padic_add p (f x) (g x)) =
  (\(x,y). padic_add p x y) o (\a. f a,g a) [first] by REWRITE_TAC [FUN_EQ_THM; o_THM; FORALL_PAIR_THM];
  continuous_map (top,padic_topology p)
  ((\(x,y). padic_add p x y) o (\a. f a,g a)) [second]
  proof
    exists top'.
        continuous_map (top,top') (\a. f a,g a) /\
        continuous_map (top',padic_topology p) (\(x,y). padic_add p x y) [sufficient]
    proof
      take prod_topology (padic_topology p) (padic_topology p);
      continuous_map
      (top,prod_topology (padic_topology p) (padic_topology p))
      (\a. f a,g a) [sufficient2] by (REWRITE_TAC [CONTINUOUS_MAP_PAIRWISE; o_DEF] THEN ASM_REWRITE_TAC [ETA_AX]), hyp;
    qed by REWRITE_TAC [CONTINUOUS_MAP_PADIC_ADDITION], sufficient2;
  qed by MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE, sufficient;
qed by SUBGOAL_THEN
  `(\x. padic_add p (f x) (g x)) =
    (\(x,y). padic_add p x y) o (\a. (f:A->padic) a,g a)`
  SUBST1_TAC, hyp, first, second;
|miz}));;

let CONTINUOUS_MAP_PADIC_MUL = Miz3_inline.prove
 (`!p top f g:A->padic.
      continuous_map (top,padic_topology p) f /\
      continuous_map (top,padic_topology p) g
      ==> continuous_map (top,padic_topology p) (\x. padic_mul p (f x) (g x))`,
  ("@binding:Examples/padics.ml:854:4:CONTINUOUS_MAP_PADIC_MUL:0", {miz|!p (top:(A)topology) f g. (continuous_map (top,padic_topology p) f /\
continuous_map (top,padic_topology p) g
==> continuous_map (top,padic_topology p) (\x. padic_mul p (f x) (g x)))
proof
  let p be num;
  let top be (A)topology;
  let f g be A->padic;
  assume continuous_map (top,padic_topology p) f /\
  continuous_map (top,padic_topology p) g [hyp];
  (\x. padic_mul p (f x) (g x)) =
  (\(x,y). padic_mul p x y) o (\a. f a,g a) [first] by REWRITE_TAC [FUN_EQ_THM; o_THM; FORALL_PAIR_THM];
  continuous_map (top,padic_topology p)
  ((\(x,y). padic_mul p x y) o (\a. f a,g a)) [second]
  proof
    exists top'.
        continuous_map (top,top') (\a. f a,g a) /\
        continuous_map (top',padic_topology p) (\(x,y). padic_mul p x y) [sufficient]
    proof
      take prod_topology (padic_topology p) (padic_topology p);
      continuous_map
      (top,prod_topology (padic_topology p) (padic_topology p))
      (\a. f a,g a) [sufficient2] by (REWRITE_TAC [CONTINUOUS_MAP_PAIRWISE; o_DEF] THEN ASM_REWRITE_TAC [ETA_AX]), hyp;
    qed by REWRITE_TAC [CONTINUOUS_MAP_PADIC_MULTIPLICATION], sufficient2;
  qed by MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE, sufficient;
qed by SUBGOAL_THEN
  `(\x. padic_mul p (f x) (g x)) =
    (\(x,y). padic_mul p x y) o (\a. (f:A->padic) a,g a)`
  SUBST1_TAC, hyp, first, second;
|miz}));;

let CONTINUOUS_MAP_PADIC_NEG = Miz3_inline.prove
 (`!p top f:A->padic.
        continuous_map (top,padic_topology p) f
        ==> continuous_map (top,padic_topology p) (\x. padic_neg p (f x))`,
  ("@binding:Examples/padics.ml:871:4:CONTINUOUS_MAP_PADIC_NEG:0", {miz|!p (top:(A)topology) f. (continuous_map (top,padic_topology p) f
==> continuous_map (top,padic_topology p) (\x. padic_neg p (f x))) by SIMP_TAC
  [padic_neg;
  CONTINUOUS_MAP_PADIC_MUL;
  CONTINUOUS_MAP_CONST;
  TOPSPACE_PADIC_TOPOLOGY;
  IN_UNIV];
|miz}));;

let CONTINUOUS_MAP_PADIC_SUB = Miz3_inline.prove
 (`!p top f g:A->padic.
      continuous_map (top,padic_topology p) f /\
      continuous_map (top,padic_topology p) g
      ==> continuous_map (top,padic_topology p) (\x. padic_sub p (f x) (g x))`,
  ("@binding:Examples/padics.ml:878:4:CONTINUOUS_MAP_PADIC_SUB:0", {miz|!p (top:(A)topology) f g. (continuous_map (top,padic_topology p) f /\
continuous_map (top,padic_topology p) g
==> continuous_map (top,padic_topology p) (\x. padic_sub p (f x) (g x))) by SIMP_TAC [padic_sub; CONTINUOUS_MAP_PADIC_ADD; CONTINUOUS_MAP_PADIC_NEG];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Bootstrap some basic field properties by continuity.                      *)
(* ------------------------------------------------------------------------- *)

let FORALL_IN_PADIC_CLOSURE_OF = Miz3_inline.prove
 (`!p top s f g:A->padic.
        (continuous_map (top,padic_topology p) f /\
         continuous_map (top,padic_topology p) g) /\
        (!x. x IN s ==> f x = g x)
        ==> (!x. x IN top closure_of s ==> f x = g x)`,
  ("@binding:Examples/padics.ml:889:4:FORALL_IN_PADIC_CLOSURE_OF:0", {miz|!p (top:(A)topology) s f g. ((continuous_map (top,padic_topology p) f /\
 continuous_map (top,padic_topology p) g) /\
(forall x. x IN s ==> f x = g x)
==> (forall x. x IN top closure_of s ==> f x = g x))
proof
  let p be num;
  let top be (A)topology;
  let s be A->bool;
  let f g be A->padic;
  assume (continuous_map (top,padic_topology p) f /\
   continuous_map (top,padic_topology p) g) /\
  (forall x. x IN s ==> f x = g x) [hyp];
  exists top'.
      hausdorff_space top' /\
      continuous_map (top,top') f /\
      continuous_map (top,top') g /\
      (forall x. x IN s ==> f x = g x) [sufficient]
  proof
    take padic_topology p;
  qed by ASM_REWRITE_TAC [HAUSDORFF_SPACE_PADIC_TOPOLOGY], hyp;
qed by MATCH_MP_TAC FORALL_IN_CLOSURE_OF_EQ, sufficient;
|miz}));;

let SIMPLE_PADIC_ARITH_TAC =
  TRY(X_GEN_TAC `p:num`) THEN
  REWRITE_TAC[FORALL_UNPAIR_THM] THEN
  ONCE_REWRITE_TAC[SET_RULE `(!x. P x) <=> (!x. x IN UNIV ==> P x)`] THEN
  REWRITE_TAC[GSYM CROSS_UNIV] THEN
  REWRITE_TAC[GSYM CLOSURE_OF_PRATIONAL] THEN
  REWRITE_TAC[GSYM CLOSURE_OF_CROSS] THEN
  MATCH_MP_TAC FORALL_IN_PADIC_CLOSURE_OF THEN EXISTS_TAC `p:num` THEN
  CONJ_TAC THENL
   [CONJ_TAC THEN
    REPEAT((MATCH_MP_TAC CONTINUOUS_MAP_PADIC_ADD THEN CONJ_TAC) ORELSE
           (MATCH_MP_TAC CONTINUOUS_MAP_PADIC_SUB THEN CONJ_TAC) ORELSE
           (MATCH_MP_TAC CONTINUOUS_MAP_PADIC_MUL THEN CONJ_TAC) ORELSE
           (MATCH_MP_TAC CONTINUOUS_MAP_PADIC_NEG)) THEN
    REPEAT(GEN_REWRITE_TAC I
             [CONTINUOUS_MAP_OF_FST; CONTINUOUS_MAP_OF_SND] THEN
           DISJ2_TAC) THEN
    REWRITE_TAC[CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND;
                CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST] THEN
    REWRITE_TAC[TOPSPACE_PADIC_TOPOLOGY; IN_UNIV];
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; GSYM CONJ_ASSOC] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    REWRITE_TAC[GSYM IMAGE_PADIC_OF_RATIONAL_RATIONAL] THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN
    REWRITE_TAC[IN; RIGHT_IMP_FORALL_THM; IMP_IMP; GSYM CONJ_ASSOC] THEN
    SIMP_TAC[padic_of_num; PADIC_ADD_OF_RATIONAL; PADIC_SUB_OF_RATIONAL;
      PADIC_NEG_OF_RATIONAL; PADIC_MUL_OF_RATIONAL; RATIONAL_CLOSED] THEN
    REPEAT GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN AP_TERM_TAC THEN
    CONV_TAC REAL_RING];;

let PADIC_ADD_SYM = Miz3_inline.prove
 (`!p x y. padic_add p x y = padic_add p y x`,
  ("@binding:Examples/padics.ml:930:4:PADIC_ADD_SYM:0", {miz|forall p x y. padic_add p x y = padic_add p y x by SIMPLE_PADIC_ARITH_TAC;
|miz}));;

let PADIC_ADD_ASSOC = Miz3_inline.prove
 (`!p x y z. padic_add p x (padic_add p y z) =
             padic_add p (padic_add p x y) z`,
  ("@binding:Examples/padics.ml:934:4:PADIC_ADD_ASSOC:0", {miz|forall p x y z.
    padic_add p x (padic_add p y z) = padic_add p (padic_add p x y) z by SIMPLE_PADIC_ARITH_TAC;
|miz}));;

let PADIC_ADD_LID = Miz3_inline.prove
 (`!p x. padic_add p (padic_of_num 0) x = x`,
  ("@binding:Examples/padics.ml:939:4:PADIC_ADD_LID:0", {miz|forall p x. padic_add p (padic_of_num 0) x = x by SIMPLE_PADIC_ARITH_TAC;
|miz}));;

let PADIC_ADD_LINV = Miz3_inline.prove
 (`!p x. padic_add p (padic_neg p x) x = padic_of_num 0`,
  ("@binding:Examples/padics.ml:943:4:PADIC_ADD_LINV:0", {miz|forall p x. padic_add p (padic_neg p x) x = padic_of_num 0 by SIMPLE_PADIC_ARITH_TAC;
|miz}));;

let PADIC_MUL_SYM = Miz3_inline.prove
 (`!p x y. padic_mul p x y = padic_mul p y x`,
  ("@binding:Examples/padics.ml:947:4:PADIC_MUL_SYM:0", {miz|forall p x y. padic_mul p x y = padic_mul p y x by SIMPLE_PADIC_ARITH_TAC;
|miz}));;

let PADIC_MUL_ASSOC = Miz3_inline.prove
 (`!p x y z. padic_mul p x (padic_mul p y z) =
             padic_mul p (padic_mul p x y) z`,
  ("@binding:Examples/padics.ml:951:4:PADIC_MUL_ASSOC:0", {miz|forall p x y z.
    padic_mul p x (padic_mul p y z) = padic_mul p (padic_mul p x y) z by SIMPLE_PADIC_ARITH_TAC;
|miz}));;

let PADIC_MUL_LID = Miz3_inline.prove
 (`!p x. padic_mul p (padic_of_num 1) x = x`,
  ("@binding:Examples/padics.ml:956:4:PADIC_MUL_LID:0", {miz|forall p x. padic_mul p (padic_of_num 1) x = x by SIMPLE_PADIC_ARITH_TAC;
|miz}));;

let PADIC_ADD_LDISTRIB = Miz3_inline.prove
 (`!p x y z. padic_mul p x (padic_add p y z) =
             padic_add p (padic_mul p x y)  (padic_mul p x z)`,
  ("@binding:Examples/padics.ml:960:4:PADIC_ADD_LDISTRIB:0", {miz|forall p x y z.
    padic_mul p x (padic_add p y z) =
    padic_add p (padic_mul p x y) (padic_mul p x z) by SIMPLE_PADIC_ARITH_TAC;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Also define the padic norm explicitly. Our connection to qnorm is a bit   *)
(* roundabout because we are using completion machinery that is specifically *)
(* about metric spaces. So we go qnorm -> qdist -> pdist -> pnorm.           *)
(* ------------------------------------------------------------------------- *)

let pnorm = new_definition
 `pnorm p x = pdist p (padic_of_num 0,x)`;;

let PDIST_PNORM = Miz3_inline.prove
 (`!p x y. pdist p (x,y) = pnorm p (padic_sub p x y)`,
  ("@binding:Examples/padics.ml:974:4:PDIST_PNORM:0", {miz|forall p x y. pdist p (x,y) = pnorm p (padic_sub p x y)
proof
  forall p x y. pdist p (x,y) = pdist p (padic_of_num 0,padic_sub p x y) [sufficient]
  proof
    let p be num;
    exists top'.
        hausdorff_space top' /\
        continuous_map
        (prod_topology (padic_topology p) (padic_topology p),top')
        (\z. pdist p z) /\
        continuous_map
        (prod_topology (padic_topology p) (padic_topology p),top')
        (\z. pdist p (padic_of_num 0,padic_sub p (FST z) (SND z))) /\
        (forall z.
             z IN prational CROSS prational
             ==> pdist p z =
                 pdist p (padic_of_num 0,padic_sub p (FST z) (SND z))) [sufficient7]
    proof
      take euclideanreal;
      (continuous_map
       (prod_topology (padic_topology p) (padic_topology p),euclideanreal)
       (\z. pdist p z) /\
       continuous_map
       (prod_topology (padic_topology p) (padic_topology p),euclideanreal)
       (\z. pdist p (padic_of_num 0,padic_sub p (FST z) (SND z)))) /\
      (forall z.
           z IN prational CROSS prational
           ==> pdist p z =
               pdist p (padic_of_num 0,padic_sub p (FST z) (SND z))) [sufficient8]
      proof
        thus continuous_map
        (prod_topology (padic_topology p) (padic_topology p),euclideanreal)
        (\z. pdist p z) /\
        continuous_map
        (prod_topology (padic_topology p) (padic_topology p),euclideanreal)
        (\z. pdist p (padic_of_num 0,padic_sub p (FST z) (SND z)))
        proof
          thus continuous_map
          (prod_topology (padic_topology p) (padic_topology p),euclideanreal)
          (\z. pdist p z)
          proof
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),
             prod_topology (mtopology (padic_metric p))
             (mtopology (padic_metric p)))
            (\z. z) [sufficient18] by REWRITE_TAC [GSYM padic_topology; CONTINUOUS_MAP_ID];
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),euclideanreal)
            (\z. mdist (padic_metric p) z) [sufficient17] by MATCH_MP_TAC CONTINUOUS_MAP_MDIST_ALT, sufficient18;
          qed by REWRITE_TAC [pdist], sufficient17;
          thus continuous_map
          (prod_topology (padic_topology p) (padic_topology p),euclideanreal)
          (\z. pdist p (padic_of_num 0,padic_sub p (FST z) (SND z)))
          proof
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),padic_topology p)
            FST /\
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),padic_topology p)
            SND [sufficient16] by REWRITE_TAC [CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND];
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),padic_topology p)
            (\x. padic_sub p (FST x) (SND x)) [sufficient15] by MATCH_MP_TAC CONTINUOUS_MAP_PADIC_SUB, sufficient16;
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),padic_topology p)
            (\x. padic_of_num 0) /\
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),padic_topology p)
            (\x. padic_sub p (FST x) (SND x)) [sufficient14] by REWRITE_TAC [CONTINUOUS_MAP_CONST; TOPSPACE_PADIC_TOPOLOGY; IN_UNIV], sufficient15;
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),
             prod_topology (padic_topology p) (padic_topology p))
            (\z. padic_of_num 0,padic_sub p (FST z) (SND z)) [sufficient13] by REWRITE_TAC [CONTINUOUS_MAP_PAIRWISE; o_DEF], sufficient14;
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),
             prod_topology (mtopology (padic_metric p))
             (mtopology (padic_metric p)))
            (\z. padic_of_num 0,padic_sub p (FST z) (SND z)) [sufficient12] by REWRITE_TAC [GSYM padic_topology; CONTINUOUS_MAP_ID], sufficient13;
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),euclideanreal)
            (\z.
                 mdist (padic_metric p)
                 (padic_of_num 0,padic_sub p (FST z) (SND z))) [sufficient11] by MATCH_MP_TAC CONTINUOUS_MAP_MDIST_ALT, sufficient12;
          qed by REWRITE_TAC [pdist], sufficient11;
        end;
        thus forall z.
            z IN prational CROSS prational
            ==> pdist p z =
                pdist p (padic_of_num 0,padic_sub p (FST z) (SND z))
        proof
          forall p1 p2.
              p1 IN rational /\ p2 IN rational
              ==> mdist (padic_metric p)
                  (padic_of_rational p1,padic_of_rational p2) =
                  mdist (padic_metric p)
                  (padic_of_num 0,
                   padic_sub p (padic_of_rational p1) (padic_of_rational p2)) [sufficient10] by (SIMP_TAC
            [IN; padic_metric; padic_of_num; RATIONAL_CLOSED; PADIC_SUB_OF_RATIONAL] THEN REWRITE_TAC [REAL_SUB_LZERO; QNORM_NEG]);
          forall p1 p2.
              p1 IN prational /\ p2 IN prational
              ==> mdist (padic_metric p) (p1,p2) =
                  mdist (padic_metric p) (padic_of_num 0,padic_sub p p1 p2) [sufficient9] by REWRITE_TAC [GSYM IMAGE_PADIC_OF_RATIONAL_RATIONAL; FORALL_IN_IMAGE_2], sufficient10;
        qed by REWRITE_TAC [FORALL_PAIR_THM; IN_CROSS; pdist], sufficient9;
      end;
    qed by REWRITE_TAC [HAUSDORFF_SPACE_EUCLIDEANREAL; CONJ_ASSOC], sufficient8;
    forall z.
        z IN
        prod_topology (padic_topology p) (padic_topology p) closure_of
        prational CROSS prational
        ==> pdist p z =
            pdist p (padic_of_num 0,padic_sub p (FST z) (SND z)) [sufficient6] by MATCH_MP_TAC FORALL_IN_CLOSURE_OF_EQ, sufficient7;
    forall z.
        z IN
        (padic_topology p closure_of prational) CROSS
        (padic_topology p closure_of prational)
        ==> pdist p z =
            pdist p (padic_of_num 0,padic_sub p (FST z) (SND z)) [sufficient5] by REWRITE_TAC [GSYM CLOSURE_OF_CROSS], sufficient6;
    forall z.
        z IN (:padic) CROSS (:padic)
        ==> pdist p z =
            pdist p (padic_of_num 0,padic_sub p (FST z) (SND z)) [sufficient4] by REWRITE_TAC [GSYM CLOSURE_OF_PRATIONAL], sufficient5;
    forall z.
        z IN (:padic#padic)
        ==> pdist p z =
            pdist p (padic_of_num 0,padic_sub p (FST z) (SND z)) [sufficient3] by REWRITE_TAC [GSYM CROSS_UNIV], sufficient4;
    forall z.
        pdist p z = pdist p (padic_of_num 0,padic_sub p (FST z) (SND z)) [sufficient2] by ONCE_REWRITE_TAC
      [SET_RULE `(!x. P x) <=> (!x. x IN UNIV ==> P x)`], sufficient3;
  qed by REWRITE_TAC [FORALL_UNPAIR_THM], sufficient2;
qed by REWRITE_TAC [pnorm], sufficient;
|miz}));;

let PNORM_0 = Miz3_inline.prove
 (`!p. pnorm p (padic_of_num 0) = &0`,
  ("@binding:Examples/padics.ml:998:4:PNORM_0:0", {miz|forall p. pnorm p (padic_of_num 0) = &0 by REWRITE_TAC [pnorm; PDIST_REFL];
|miz}));;

let PNORM_RATIONAL = Miz3_inline.prove
 (`!p x. rational x
         ==> pnorm p (padic_of_rational x) =
             qnorm (if prime p then p else 2) x`,
  ("@binding:Examples/padics.ml:1002:4:PNORM_RATIONAL:0", {miz|!p x. (rational x
==> pnorm p (padic_of_rational x) = qnorm (if prime p then p else 2) x)
proof
  forall p x.
      rational x
      ==> mdist (padic_metric p)
          (padic_of_rational (&0),padic_of_rational x) =
          qnorm (if prime p then p else 2) x [sufficient] by (SIMP_TAC [padic_metric; RATIONAL_CLOSED] THEN REWRITE_TAC [REAL_SUB_LZERO; QNORM_NEG]);
qed by REWRITE_TAC [pnorm; pdist; padic_of_num], sufficient;
|miz}));;

let PNORM_1 = Miz3_inline.prove
 (`!p. pnorm p (padic_of_num 1) = &1`,
  ("@binding:Examples/padics.ml:1010:4:PNORM_1:0", {miz|forall p. pnorm p (padic_of_num 1) = &1
proof
  forall p. qnorm (if prime p then p else 2) (&1) = &1 [sufficient] by (REWRITE_TAC [QNORM_1] THEN MESON_TAC [PRIME_2]);
qed by SIMP_TAC [PNORM_RATIONAL; padic_of_num; RATIONAL_CLOSED], sufficient;
|miz}));;

let PNORM_NEG = Miz3_inline.prove
 (`!p x. pnorm p (padic_neg p x) = pnorm p x`,
  ("@binding:Examples/padics.ml:1015:4:PNORM_NEG:0", {miz|forall p x. pnorm p (padic_neg p x) = pnorm p x
proof
  let p be num;
  let x be padic;
  forall x. padic_neg p x = padic_sub p (padic_of_num 0) x [sufficient4] by SIMPLE_PADIC_ARITH_TAC;
  padic_neg p x = padic_sub p (padic_of_num 0) x [sufficient3] by SPEC_TAC (`x:padic`, `x:padic`), sufficient4;
  pnorm p (padic_neg p x) = pnorm p (padic_sub p (padic_of_num 0) x) [sufficient2] by AP_TERM_TAC, sufficient3;
  pnorm p (padic_neg p x) = pdist p (padic_of_num 0,x) [sufficient] by REWRITE_TAC [PDIST_PNORM], sufficient2;
qed by GEN_REWRITE_TAC RAND_CONV [pnorm], sufficient;
|miz}));;

let PNORM_POS_LE = Miz3_inline.prove
 (`!p x. &0 <= pnorm p x`,
  ("@binding:Examples/padics.ml:1022:4:PNORM_POS_LE:0", {miz|forall p x. &0 <= pnorm p x by REWRITE_TAC [pnorm; PDIST_POS_LE];
|miz}));;

let PNORM_0 = Miz3_inline.prove
 (`!p x. pnorm p (padic_of_num 0) = &0`,
  ("@binding:Examples/padics.ml:1026:4:PNORM_0:0", {miz|!p (x:?467377). (pnorm p (padic_of_num 0) = &0) by REWRITE_TAC [pnorm; PDIST_REFL];
|miz}));;

let PNORM_EQ_0 = Miz3_inline.prove
 (`!p x. pnorm p x = &0 <=> x = padic_of_num 0`,
  ("@binding:Examples/padics.ml:1030:4:PNORM_EQ_0:0", {miz|forall p x. pnorm p x = &0 <=> x = padic_of_num 0 by (REWRITE_TAC [pnorm; PDIST_EQ_0] THEN MESON_TAC []);
|miz}));;

let PNORM_POS_LT = Miz3_inline.prove
 (`!p x. &0 < pnorm p x <=> ~(x = padic_of_num 0)`,
  ("@binding:Examples/padics.ml:1034:4:PNORM_POS_LT:0", {miz|forall p x. &0 < pnorm p x <=> ~(x = padic_of_num 0) by REWRITE_TAC [REAL_ARITH `&0 < x <=> &0 <= x /\ ~(x = &0)`; PNORM_POS_LE; PNORM_EQ_0];
|miz}));;

let PNORM_ULTRA = Miz3_inline.prove
 (`!p x y. pnorm p (padic_add p x y) <= max (pnorm p x) (pnorm p y)`,
  ("@binding:Examples/padics.ml:1039:4:PNORM_ULTRA:0", {miz|forall p x y. pnorm p (padic_add p x y) <= max (pnorm p x) (pnorm p y)
proof
  let p be num;
  let x y be padic;
  pnorm p (padic_add p x y) <= pnorm p (padic_sub p x (padic_neg p y)) /\
  pnorm p (padic_sub p x (padic_neg p y)) <= max (pnorm p x) (pnorm p y) [sufficient]
  proof
    thus pnorm p (padic_add p x y) <= pnorm p (padic_sub p x (padic_neg p y))
    proof
      forall x y. padic_add p x y = padic_sub p x (padic_neg p y) [sufficient8] by SIMPLE_PADIC_ARITH_TAC;
      padic_add p x y = padic_sub p x (padic_neg p y) [sufficient7] by MAP_EVERY (fun t -> SPEC_TAC (t, t))
        [`y:padic`; `x:padic`], sufficient8;
      pnorm p (padic_add p x y) = pnorm p (padic_sub p x (padic_neg p y)) [sufficient6] by AP_TERM_TAC, sufficient7;
    qed by MATCH_MP_TAC REAL_EQ_IMP_LE, sufficient6;
    thus pnorm p (padic_sub p x (padic_neg p y)) <= max (pnorm p x) (pnorm p y)
    proof
      pdist p (x,padic_neg p y) <=
      max (pdist p (x,padic_of_num 0))
      (pdist p (padic_of_num 0,padic_neg p y))
      ==> pdist p (x,padic_neg p y) <=
          max (pdist p (padic_of_num 0,x))
          (pdist p (padic_of_num 0,padic_neg p y)) [sufficient5] by REWRITE_TAC [PDIST_SYM];
      pdist p (x,padic_neg p y) <=
      max (pdist p (padic_of_num 0,x))
      (pdist p (padic_of_num 0,padic_neg p y)) [sufficient4] by MP_TAC
        (ISPECL
           [`p:num`;
           `x:padic`;
           `padic_of_num 0`;
           `padic_neg p y`] PDIST_ULTRA), sufficient5;
      pdist p (x,padic_neg p y) <= max (pnorm p x) (pnorm p (padic_neg p y)) [sufficient3] by REWRITE_TAC [pnorm], sufficient4;
      pdist p (x,padic_neg p y) <= max (pnorm p x) (pnorm p y) [sufficient2] by GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM PNORM_NEG], sufficient3;
    qed by REWRITE_TAC [GSYM PDIST_PNORM], sufficient2;
  end;
qed by TRANS_TAC REAL_LE_TRANS
  `pnorm p (padic_sub p x (padic_neg p y))`, sufficient;
|miz}));;

let PNORM_TRIANGLE = Miz3_inline.prove
 (`!p x y. pnorm p (padic_add p x y) <= pnorm p x + pnorm p y`,
  ("@binding:Examples/padics.ml:1054:4:PNORM_TRIANGLE:0", {miz|forall p x y. pnorm p (padic_add p x y) <= pnorm p x + pnorm p y
proof
  let p be num;
  let x y be padic;
  pnorm p (padic_add p x y) <= max (pnorm p x) (pnorm p y) /\
  &0 <= pnorm p x /\
  &0 <= pnorm p y [sufficient] by REWRITE_TAC [PNORM_ULTRA; PNORM_POS_LE];
qed by MATCH_MP_TAC
  (REAL_ARITH
     `x <= max y z /\ &0 <= y /\ &0 <= z ==> x <= y + z`), sufficient;
|miz}));;

let PNORM_MUL = Miz3_inline.prove
 (`!p x y. pnorm p (padic_mul p x y) = pnorm p x * pnorm p y`,
  ("@binding:Examples/padics.ml:1060:4:PNORM_MUL:0", {miz|forall p x y. pnorm p (padic_mul p x y) = pnorm p x * pnorm p y
proof
  forall p x y.
      pdist p (padic_of_num 0,padic_mul p x y) =
      pdist p (padic_of_num 0,x) * pdist p (padic_of_num 0,y) [sufficient]
  proof
    let p be num;
    exists top'.
        hausdorff_space top' /\
        continuous_map
        (prod_topology (padic_topology p) (padic_topology p),top')
        (\z. pdist p (padic_of_num 0,padic_mul p (FST z) (SND z))) /\
        continuous_map
        (prod_topology (padic_topology p) (padic_topology p),top')
        (\z.
             pdist p (padic_of_num 0,FST z) *
             pdist p (padic_of_num 0,SND z)) /\
        (forall z.
             z IN prational CROSS prational
             ==> pdist p (padic_of_num 0,padic_mul p (FST z) (SND z)) =
                 pdist p (padic_of_num 0,FST z) *
                 pdist p (padic_of_num 0,SND z)) [sufficient7]
    proof
      take euclideanreal;
      (continuous_map
       (prod_topology (padic_topology p) (padic_topology p),euclideanreal)
       (\z. pdist p (padic_of_num 0,padic_mul p (FST z) (SND z))) /\
       continuous_map
       (prod_topology (padic_topology p) (padic_topology p),euclideanreal)
       (\z. pdist p (padic_of_num 0,FST z) * pdist p (padic_of_num 0,SND z))) /\
      (forall z.
           z IN prational CROSS prational
           ==> pdist p (padic_of_num 0,padic_mul p (FST z) (SND z)) =
               pdist p (padic_of_num 0,FST z) *
               pdist p (padic_of_num 0,SND z)) [sufficient8]
      proof
        thus continuous_map
        (prod_topology (padic_topology p) (padic_topology p),euclideanreal)
        (\z. pdist p (padic_of_num 0,padic_mul p (FST z) (SND z))) /\
        continuous_map
        (prod_topology (padic_topology p) (padic_topology p),euclideanreal)
        (\z. pdist p (padic_of_num 0,FST z) * pdist p (padic_of_num 0,SND z))
        proof
          thus continuous_map
          (prod_topology (padic_topology p) (padic_topology p),euclideanreal)
          (\z. pdist p (padic_of_num 0,padic_mul p (FST z) (SND z)))
          proof
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),padic_topology p)
            (\x. padic_mul p (FST x) (SND x)) [sufficient25] by (TRY (MATCH_MP_TAC CONTINUOUS_MAP_PADIC_MUL) THEN REWRITE_TAC [CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND; ETA_AX]);
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),padic_topology p)
            (\x. padic_of_num 0) /\
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),padic_topology p)
            (\x. padic_mul p (FST x) (SND x)) [sufficient24] by REWRITE_TAC [CONTINUOUS_MAP_CONST; TOPSPACE_PADIC_TOPOLOGY; IN_UNIV], sufficient25;
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),
             mtopology (padic_metric p))
            (\x. padic_of_num 0) /\
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),
             mtopology (padic_metric p))
            (\x. padic_mul p (FST x) (SND x)) [sufficient23] by REWRITE_TAC [GSYM padic_topology; CONTINUOUS_MAP_ID], sufficient24;
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),
             prod_topology (mtopology (padic_metric p))
             (mtopology (padic_metric p)))
            (\z. padic_of_num 0,padic_mul p (FST z) (SND z)) [sufficient22] by REWRITE_TAC [CONTINUOUS_MAP_PAIRWISE; o_DEF], sufficient23;
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),euclideanreal)
            (\z.
                 mdist (padic_metric p)
                 (padic_of_num 0,padic_mul p (FST z) (SND z))) [sufficient21] by MATCH_MP_TAC CONTINUOUS_MAP_MDIST_ALT, sufficient22;
          qed by REWRITE_TAC [pdist], sufficient21;
          thus continuous_map
          (prod_topology (padic_topology p) (padic_topology p),euclideanreal)
          (\z. pdist p (padic_of_num 0,FST z) * pdist p (padic_of_num 0,SND z))
          proof
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),euclideanreal)
            (\z. mdist (padic_metric p) (padic_of_num 0,FST z)) [first]
            proof
              continuous_map
              (prod_topology (padic_topology p) (padic_topology p),padic_topology p)
              (\x. FST x) [sufficient16] by REWRITE_TAC [CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND; ETA_AX];
              continuous_map
              (prod_topology (padic_topology p) (padic_topology p),padic_topology p)
              (\x. padic_of_num 0) /\
              continuous_map
              (prod_topology (padic_topology p) (padic_topology p),padic_topology p)
              (\x. FST x) [sufficient15] by REWRITE_TAC [CONTINUOUS_MAP_CONST; TOPSPACE_PADIC_TOPOLOGY; IN_UNIV], sufficient16;
              continuous_map
              (prod_topology (padic_topology p) (padic_topology p),
               mtopology (padic_metric p))
              (\x. padic_of_num 0) /\
              continuous_map
              (prod_topology (padic_topology p) (padic_topology p),
               mtopology (padic_metric p))
              (\x. FST x) [sufficient14] by REWRITE_TAC [GSYM padic_topology; CONTINUOUS_MAP_ID], sufficient15;
              continuous_map
              (prod_topology (padic_topology p) (padic_topology p),
               prod_topology (mtopology (padic_metric p))
               (mtopology (padic_metric p)))
              (\z. padic_of_num 0,FST z) [sufficient13] by REWRITE_TAC [CONTINUOUS_MAP_PAIRWISE; o_DEF], sufficient14;
            qed by MATCH_MP_TAC CONTINUOUS_MAP_MDIST_ALT, sufficient13;
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),euclideanreal)
            (\z. mdist (padic_metric p) (padic_of_num 0,SND z)) [second]
            proof
              continuous_map
              (prod_topology (padic_topology p) (padic_topology p),padic_topology p)
              (\x. SND x) [sufficient20] by REWRITE_TAC [CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND; ETA_AX];
              continuous_map
              (prod_topology (padic_topology p) (padic_topology p),padic_topology p)
              (\x. padic_of_num 0) /\
              continuous_map
              (prod_topology (padic_topology p) (padic_topology p),padic_topology p)
              (\x. SND x) [sufficient19] by REWRITE_TAC [CONTINUOUS_MAP_CONST; TOPSPACE_PADIC_TOPOLOGY; IN_UNIV], sufficient20;
              continuous_map
              (prod_topology (padic_topology p) (padic_topology p),
               mtopology (padic_metric p))
              (\x. padic_of_num 0) /\
              continuous_map
              (prod_topology (padic_topology p) (padic_topology p),
               mtopology (padic_metric p))
              (\x. SND x) [sufficient18] by REWRITE_TAC [GSYM padic_topology; CONTINUOUS_MAP_ID], sufficient19;
              continuous_map
              (prod_topology (padic_topology p) (padic_topology p),
               prod_topology (mtopology (padic_metric p))
               (mtopology (padic_metric p)))
              (\z. padic_of_num 0,SND z) [sufficient17] by REWRITE_TAC [CONTINUOUS_MAP_PAIRWISE; o_DEF], sufficient18;
            qed by MATCH_MP_TAC CONTINUOUS_MAP_MDIST_ALT, sufficient17;
            continuous_map
            (prod_topology (padic_topology p) (padic_topology p),euclideanreal)
            (\z.
                 mdist (padic_metric p) (padic_of_num 0,FST z) *
                 mdist (padic_metric p) (padic_of_num 0,SND z)) [sufficient12] by TRY (then_ (MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL) CONJ_TAC), first, second;
          qed by REWRITE_TAC [pdist], sufficient12;
        end;
        thus forall z.
            z IN prational CROSS prational
            ==> pdist p (padic_of_num 0,padic_mul p (FST z) (SND z)) =
                pdist p (padic_of_num 0,FST z) * pdist p (padic_of_num 0,SND z)
        proof
          forall p1 p2.
              rational p1 /\ rational p2
              ==> qnorm (if prime p then p else 2) (&0 - p1 * p2) =
                  qnorm (if prime p then p else 2) (&0 - p1) *
                  qnorm (if prime p then p else 2) (&0 - p2) [sufficient11] by (REWRITE_TAC [REAL_SUB_LZERO; QNORM_NEG] THEN SIMP_TAC [QNORM_MUL]);
          forall p1 p2.
              p1 IN rational /\ p2 IN rational
              ==> mdist (padic_metric p)
                  (padic_of_num 0,
                   padic_mul p (padic_of_rational p1) (padic_of_rational p2)) =
                  mdist (padic_metric p) (padic_of_num 0,padic_of_rational p1) *
                  mdist (padic_metric p) (padic_of_num 0,padic_of_rational p2) [sufficient10] by SIMP_TAC
            [IN; padic_metric; padic_of_num; RATIONAL_CLOSED; PADIC_MUL_OF_RATIONAL], sufficient11;
          forall p1 p2.
              p1 IN prational /\ p2 IN prational
              ==> mdist (padic_metric p) (padic_of_num 0,padic_mul p p1 p2) =
                  mdist (padic_metric p) (padic_of_num 0,p1) *
                  mdist (padic_metric p) (padic_of_num 0,p2) [sufficient9] by REWRITE_TAC [GSYM IMAGE_PADIC_OF_RATIONAL_RATIONAL; FORALL_IN_IMAGE_2], sufficient10;
        qed by REWRITE_TAC [FORALL_PAIR_THM; IN_CROSS; pdist], sufficient9;
      end;
    qed by REWRITE_TAC [HAUSDORFF_SPACE_EUCLIDEANREAL; CONJ_ASSOC], sufficient8;
    forall z.
        z IN
        prod_topology (padic_topology p) (padic_topology p) closure_of
        prational CROSS prational
        ==> pdist p (padic_of_num 0,padic_mul p (FST z) (SND z)) =
            pdist p (padic_of_num 0,FST z) * pdist p (padic_of_num 0,SND z) [sufficient6] by MATCH_MP_TAC FORALL_IN_CLOSURE_OF_EQ, sufficient7;
    forall z.
        z IN
        (padic_topology p closure_of prational) CROSS
        (padic_topology p closure_of prational)
        ==> pdist p (padic_of_num 0,padic_mul p (FST z) (SND z)) =
            pdist p (padic_of_num 0,FST z) * pdist p (padic_of_num 0,SND z) [sufficient5] by REWRITE_TAC [GSYM CLOSURE_OF_CROSS], sufficient6;
    forall z.
        z IN (:padic) CROSS (:padic)
        ==> pdist p (padic_of_num 0,padic_mul p (FST z) (SND z)) =
            pdist p (padic_of_num 0,FST z) * pdist p (padic_of_num 0,SND z) [sufficient4] by REWRITE_TAC [GSYM CLOSURE_OF_PRATIONAL], sufficient5;
    forall z.
        z IN (:padic#padic)
        ==> pdist p (padic_of_num 0,padic_mul p (FST z) (SND z)) =
            pdist p (padic_of_num 0,FST z) * pdist p (padic_of_num 0,SND z) [sufficient3] by REWRITE_TAC [GSYM CROSS_UNIV], sufficient4;
    forall z.
        pdist p (padic_of_num 0,padic_mul p (FST z) (SND z)) =
        pdist p (padic_of_num 0,FST z) * pdist p (padic_of_num 0,SND z) [sufficient2] by ONCE_REWRITE_TAC
      [SET_RULE `(!x. P x) <=> (!x. x IN UNIV ==> P x)`], sufficient3;
  qed by REWRITE_TAC [FORALL_UNPAIR_THM], sufficient2;
qed by REWRITE_TAC [pnorm], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Deduce the existence of multiplicative inverses.                          *)
(* ------------------------------------------------------------------------- *)

let PADIC_ENTIRE = Miz3_inline.prove
 (`!p x y. padic_mul p x y = padic_of_num 0 <=>
          x = padic_of_num 0 \/ y = padic_of_num 0`,
  ("@binding:Examples/padics.ml:1090:4:PADIC_ENTIRE:0", {miz|forall p x y.
    padic_mul p x y = padic_of_num 0 <=>
    x = padic_of_num 0 \/ y = padic_of_num 0 by REWRITE_TAC [GSYM PNORM_EQ_0; PNORM_MUL; REAL_ENTIRE];
|miz}));;

let padic_inv = new_definition
 `padic_inv p x = if x = padic_of_num 0 then padic_of_num 0
                  else @y. padic_mul p x y = padic_of_num 1`;;

let PADIC_INV_0 = Miz3_inline.prove
 (`!p. padic_inv p (padic_of_num 0) = padic_of_num 0`,
  ("@binding:Examples/padics.ml:1099:4:PADIC_INV_0:0", {miz|forall p. padic_inv p (padic_of_num 0) = padic_of_num 0 by REWRITE_TAC [padic_inv];
|miz}));;

let PADIC_MUL_RINV = Miz3_inline.prove
 (`!p x. ~(x = padic_of_num 0)
         ==> padic_mul p x (padic_inv p x) = padic_of_num 1`,
  ("@binding:Examples/padics.ml:1103:4:PADIC_MUL_RINV:0", {miz|forall p x.
    ~(x = padic_of_num 0)
    ==> padic_mul p x (padic_inv p x) = padic_of_num 1
proof
  let p be num;
  let x be padic;
  assume ~(x = padic_of_num 0) [hyp];
  now [sufficient14]
    let q be num->real;
    assume forall n. rational (q n) [hyp2];
    assume limit (padic_topology p) (\n. padic_of_rational (q n)) x sequentially [hyp3];
    thus exists y. padic_mul p x y = padic_of_num 1
    proof
      set e = pnorm p x / &2 [definition];
      pnorm p x / &2 = e [fold] by SYM, definition;
      &0 < e [fact]
      proof
        &0 < pnorm p x / &2 [sufficient66] by (REWRITE_TAC [REAL_HALF; PNORM_POS_LT] THEN ASM_REWRITE_TAC []), hyp, hyp2, hyp3, fold;
      qed by EXPAND_TAC "e", hyp, hyp2, hyp3, fold, sufficient66;
      eventually (\n. ~(q n = &0) /\ e <= pnorm p (padic_of_rational (q n)))
      sequentially [fact2]
      proof
        now [sufficient60]
          let n be num;
          thus (\x'.
               padic_of_rational (q x') IN mspace (padic_metric p) /\
               mdist (padic_metric p) (padic_of_rational (q x'),x) < e / &2)
          n
          ==> (\n. ~(q n = &0) /\ e <= pnorm p (padic_of_rational (q n))) n
          proof
            mdist (padic_metric p) (padic_of_num 0,x) / &2 = e /\
            padic_of_num 0 IN mspace (padic_metric p) /\
            x IN mspace (padic_metric p) [sufficient65] by (REWRITE_TAC [MSPACE_PADIC_METRIC; IN_UNIV; GSYM pdist; GSYM pnorm] THEN ASM_REWRITE_TAC []), hyp, hyp2, hyp3, fold, fact;
            padic_of_rational (q n) IN mspace (padic_metric p) /\
            mdist (padic_metric p) (padic_of_rational (q n),x) < e / &2
            ==> e <=
                mdist (padic_metric p) (padic_of_num 0,padic_of_rational (q n)) [sufficient64] by MATCH_MP_TAC
              (METRIC_ARITH
                 `mdist m (z:padic,x) / &2 = e /\ z IN mspace m /\ x IN mspace m
                  ==> q IN mspace m /\ mdist m (q,x) < e / &2
                      ==> e <= mdist m (z,q)`), sufficient65;
            (q n = &0 ==> ~(e <= &0)) /\
            (padic_of_rational (q n) IN mspace (padic_metric p) /\
             mdist (padic_metric p) (padic_of_rational (q n),x) < e / &2
             ==> e <= pnorm p (padic_of_rational (q n))) [sufficient63] by ASM_REWRITE_TAC [REAL_NOT_LE; pnorm; pdist], hyp, hyp2, hyp3, fold, fact, sufficient64;
            (q n = &0 ==> ~(e <= pnorm p (padic_of_rational (q n)))) /\
            (padic_of_rational (q n) IN mspace (padic_metric p) /\
             mdist (padic_metric p) (padic_of_rational (q n),x) < e / &2
             ==> e <= pnorm p (padic_of_rational (q n))) [sufficient62] by SIMP_TAC [GSYM padic_of_num; PNORM_0], hyp, hyp2, hyp3, fold, fact, sufficient63;
            padic_of_rational (q n) IN mspace (padic_metric p) /\
            mdist (padic_metric p) (padic_of_rational (q n),x) < e / &2
            ==> ~(q n = &0) /\ e <= pnorm p (padic_of_rational (q n)) [sufficient61] by MATCH_MP_TAC
              (TAUT `(q ==> ~r) /\ (p ==> r) ==> p ==> ~q /\ r`), sufficient62;
          qed by REWRITE_TAC [], sufficient61;
        end;
        forall x'.
            (\x'.
                 padic_of_rational (q x') IN mspace (padic_metric p) /\
                 mdist (padic_metric p) (padic_of_rational (q x'),x) < e / &2)
            x'
            ==> (\n. ~(q n = &0) /\ e <= pnorm p (padic_of_rational (q n))) x' [sufficient59] by X_GEN_TAC `n:num`, hyp, hyp2, hyp3, fold, fact, sufficient60;
        eventually
        (\x'.
             padic_of_rational (q x') IN mspace (padic_metric p) /\
             mdist (padic_metric p) (padic_of_rational (q x'),x) < e / &2)
        sequentially
        ==> eventually
            (\n. ~(q n = &0) /\ e <= pnorm p (padic_of_rational (q n)))
            sequentially [sufficient58] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] EVENTUALLY_MONO), sufficient59;
        (&0 < e / &2
         ==> eventually
             (\x'.
                  (\n. padic_of_rational (q n)) x' IN mspace (padic_metric p) /\
                  mdist (padic_metric p) ((\n. padic_of_rational (q n)) x',x) <
                  e / &2)
             sequentially)
        ==> eventually
            (\n. ~(q n = &0) /\ e <= pnorm p (padic_of_rational (q n)))
            sequentially [sufficient57] by ASM_REWRITE_TAC [REAL_HALF], hyp, hyp2, hyp3, fold, fact, sufficient58;
        x IN mspace (padic_metric p) /\
        (forall e.
             &0 < e
             ==> eventually
                 (\x'.
                      (\n. padic_of_rational (q n)) x' IN
                      mspace (padic_metric p) /\
                      mdist (padic_metric p)
                      ((\n. padic_of_rational (q n)) x',x) <
                      e)
                 sequentially)
        ==> eventually
            (\n. ~(q n = &0) /\ e <= pnorm p (padic_of_rational (q n)))
            sequentially [sufficient56] by DISCH_THEN ((o) ((o) MP_TAC (SPEC `e / &2`)) CONJUNCT2), hyp, hyp2, hyp3, fold, fact, sufficient57;
      qed by FIRST_ASSUM
        ((o) ((o) MP_TAC (GEN_REWRITE_RULE I [LIMIT_METRIC]))
           (REWRITE_RULE [padic_topology])), hyp, hyp2, hyp3, fold, fact, sufficient56;
      cauchy_in (padic_metric p) (padic_of_rational o inv o q) [first]
      proof
        now [sufficient19]
          let d be real;
          thus &0 < d
          ==> (exists N.
                   forall n n'.
                       N <= n /\ N <= n'
                       ==> mdist (padic_metric p)
                           ((padic_of_rational o inv o q) n,
                            (padic_of_rational o inv o q) n') <
                           d)
          proof
            assume &0 < d [hyp4];
            (exists N.
                 forall n n'.
                     N <= n /\ N <= n'
                     ==> mdist (padic_metric p)
                         (padic_of_rational (q n),padic_of_rational (q n')) <
                         d * e pow 2)
            ==> (exists N.
                     forall n n'.
                         N <= n /\ N <= n'
                         ==> mdist (padic_metric p)
                             ((padic_of_rational o inv o q) n,
                              (padic_of_rational o inv o q) n') <
                             d) [sufficient23]
            proof
              assume exists N.
                  forall n n'.
                      N <= n /\ N <= n'
                      ==> mdist (padic_metric p)
                          (padic_of_rational (q n),padic_of_rational (q n')) <
                          d * e pow 2 [given2];
              consider N such that forall n n'.
                  N <= n /\ N <= n'
                  ==> mdist (padic_metric p)
                      (padic_of_rational (q n),padic_of_rational (q n')) <
                      d * e pow 2 [given_fact] by MESON_TAC, given2;
              now [sufficient26]
                let M be num;
                thus (forall n.
                     M <= n ==> ~(q n = &0) /\ e <= pnorm p (padic_of_rational (q n)))
                ==> (exists N.
                         forall n n'.
                             N <= n /\ N <= n'
                             ==> mdist (padic_metric p)
                                 ((padic_of_rational o inv o q) n,
                                  (padic_of_rational o inv o q) n') <
                                 d)
                proof
                  assume forall n.
                      M <= n ==> ~(q n = &0) /\ e <= pnorm p (padic_of_rational (q n)) [hyp5];
                  take MAX M N;
                  now [sufficient27]
                    let m n be num;
                    thus MAX M N <= m /\ MAX M N <= n
                    ==> mdist (padic_metric p)
                        ((padic_of_rational o inv o q) m,(padic_of_rational o inv o q) n) <
                        d
                    proof
                      (M <= m /\ N <= m) /\ M <= n /\ N <= n
                      ==> mdist (padic_metric p)
                          ((padic_of_rational o inv o q) m,(padic_of_rational o inv o q) n) <
                          d [sufficient28]
                      proof
                        assume (M <= m /\ N <= m) /\ M <= n /\ N <= n [hyp6];
                        forall x. e <= x ==> &0 < x [first2] by ASM_REAL_ARITH_TAC, hyp, hyp2, hyp3, fold, fact, hyp4, given_fact, hyp5, hyp6;
                        (forall x. e <= x ==> &0 < x)
                        ==> qnorm (if prime p then p else 2) (--(q m - q n)) /
                            pnorm p (padic_of_rational (q m)) /
                            pnorm p (padic_of_rational (q n)) <
                            d [second]
                        proof
                          N <= m /\ N <= n
                          ==> mdist (padic_metric p)
                              (padic_of_rational (q m),padic_of_rational (q n)) <
                              d * e pow 2 [fact3] by SPECL [`m:num`; `n:num`], given_fact;
                          d * e pow 2 <=
                          (d * pnorm p (padic_of_rational (q n))) *
                          pnorm p (padic_of_rational (q m)) [sufficient44] by ASM_SIMP_TAC [GSYM REAL_MUL_ASSOC; REAL_POW_2; REAL_LE_LMUL_EQ; REAL_LE_MUL2; REAL_LT_IMP_LE], hyp, hyp2, hyp3, fold, fact, hyp4, hyp5, hyp6;
                          pnorm p (padic_of_rational (q m - q n)) < d * e pow 2
                          ==> pnorm p (padic_of_rational (q m - q n)) <
                              (d * pnorm p (padic_of_rational (q n))) *
                              pnorm p (padic_of_rational (q m)) [sufficient43] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] REAL_LTE_TRANS), sufficient44;
                          pnorm p
                          (padic_sub p (padic_of_rational (q m)) (padic_of_rational (q n))) <
                          d * e pow 2
                          ==> pnorm p (padic_of_rational (q m - q n)) <
                              (d * pnorm p (padic_of_rational (q n))) *
                              pnorm p (padic_of_rational (q m)) [sufficient42] by ASM_SIMP_TAC [PADIC_SUB_OF_RATIONAL], hyp, hyp2, hyp3, fold, fact, hyp4, hyp5, hyp6, sufficient43;
                          (N <= m /\ N <= n
                           ==> mdist (padic_metric p)
                               (padic_of_rational (q m),padic_of_rational (q n)) <
                               d * e pow 2)
                          ==> pnorm p (padic_of_rational (q m - q n)) <
                              (d * pnorm p (padic_of_rational (q n))) *
                              pnorm p (padic_of_rational (q m)) [sufficient41] by ASM_REWRITE_TAC [GSYM pdist; PDIST_PNORM], hyp, hyp2, hyp3, fold, fact, hyp4, hyp5, hyp6, sufficient42;
                          pnorm p (padic_of_rational (q m - q n)) <
                          (d * pnorm p (padic_of_rational (q n))) *
                          pnorm p (padic_of_rational (q m)) [sufficient40] by MATCH_MP_TAC, sufficient41, fact3;
                          qnorm (if prime p then p else 2) (--(q m - q n)) <
                          (d * pnorm p (padic_of_rational (q n))) *
                          pnorm p (padic_of_rational (q m)) [sufficient39] by ASM_SIMP_TAC
                            [GSYM PNORM_RATIONAL;
                            PNORM_NEG;
                            RATIONAL_CLOSED;
                            GSYM PADIC_NEG_OF_RATIONAL], hyp, hyp2, hyp3, fold, fact, hyp4, given_fact, hyp5, hyp6, sufficient40;
                          (forall x. e <= x ==> &0 < x)
                          ==> qnorm (if prime p then p else 2) (--(q m - q n)) <
                              (d * pnorm p (padic_of_rational (q n))) *
                              pnorm p (padic_of_rational (q m)) [sufficient38] by DISCH_THEN (K ALL_TAC), hyp, hyp2, hyp3, fold, fact, hyp4, given_fact, hyp5, hyp6, sufficient39;
                        qed by ASM_SIMP_TAC [REAL_LT_LDIV_EQ], hyp, hyp2, hyp3, fold, fact, hyp4, given_fact, hyp5, hyp6, sufficient38;
                        qnorm (if prime p then p else 2) (--(q m - q n)) /
                        pnorm p (padic_of_rational (q m)) /
                        pnorm p (padic_of_rational (q n)) <
                        d [sufficient37] by SUBGOAL_THEN `!x. e <= x ==> &0 < x` MP_TAC, hyp, hyp2, hyp3, fold, fact, hyp4, given_fact, hyp5, hyp6, first2, second;
                        (qnorm (if prime p then p else 2) (--(q m - q n)) *
                         inv (pnorm p (padic_of_rational (q m)))) *
                        inv (pnorm p (padic_of_rational (q n))) <
                        d [sufficient36] by REWRITE_TAC [GSYM real_div], sufficient37;
                        qnorm (if prime p then p else 2) (--(q m - q n)) *
                        inv (pnorm p (padic_of_rational (q m))) *
                        inv (pnorm p (padic_of_rational (q n))) <
                        d [sufficient35] by REWRITE_TAC [REAL_MUL_ASSOC], sufficient36;
                        qnorm (if prime p then p else 2) (--(q m - q n)) *
                        inv (qnorm (if prime p then p else 2) (q m)) *
                        inv (qnorm (if prime p then p else 2) (q n)) <
                        d [sufficient34] by ASM_SIMP_TAC [GSYM PNORM_RATIONAL], hyp, hyp2, hyp3, fold, fact, hyp4, given_fact, hyp5, hyp6, sufficient35;
                        pnorm p (padic_of_rational (--(q m - q n))) *
                        pnorm p (padic_of_rational (inv (q m))) *
                        pnorm p (padic_of_rational (inv (q n))) <
                        d [sufficient33] by ASM_SIMP_TAC [PNORM_RATIONAL; RATIONAL_CLOSED; QNORM_INV], hyp, hyp2, hyp3, fold, fact, hyp4, given_fact, hyp5, hyp6, sufficient34;
                        pnorm p
                        (padic_mul p (padic_of_rational (--(q m - q n)))
                        (padic_mul p (padic_of_rational (inv (q m)))
                        (padic_of_rational (inv (q n))))) <
                        d [sufficient32] by REWRITE_TAC [PNORM_MUL], sufficient33;
                        pnorm p (padic_of_rational (--(q m - q n) * inv (q m) * inv (q n))) < d [sufficient31] by ASM_SIMP_TAC [GSYM PADIC_MUL_OF_RATIONAL; RATIONAL_CLOSED], hyp, hyp2, hyp3, fold, fact, hyp4, given_fact, hyp5, hyp6, sufficient32;
                        pnorm p (padic_of_rational (inv (q m) - inv (q n))) < d [sufficient30] by ASM_SIMP_TAC
                          [REAL_FIELD
                             `~(x = &0) /\ ~(y = &0)
                              ==> inv x - inv y = --(x - y) * inv(x) * inv(y)`], hyp, hyp2, hyp3, fold, fact, hyp4, given_fact, hyp5, hyp6, sufficient31;
                        pnorm p
                        (padic_sub p (padic_of_rational (inv (q m)))
                        (padic_of_rational (inv (q n)))) <
                        d [sufficient29] by ASM_SIMP_TAC [PADIC_SUB_OF_RATIONAL; RATIONAL_CLOSED], hyp, hyp2, hyp3, fold, fact, hyp4, given_fact, hyp5, hyp6, sufficient30;
                      qed by REWRITE_TAC [o_THM; GSYM pdist; PDIST_PNORM], sufficient29;
                    qed by REWRITE_TAC [ARITH_RULE `MAX M N <= n <=> M <= n /\ N <= n`], sufficient28;
                  end;
                qed by MAP_EVERY X_GEN_TAC [`m:num`; `n:num`], hyp, hyp2, hyp3, fold, fact, hyp4, given_fact, hyp5, sufficient27;
              end;
              forall N.
                  (forall n.
                       N <= n
                       ==> ~(q n = &0) /\ e <= pnorm p (padic_of_rational (q n)))
                  ==> (exists N.
                           forall n n'.
                               N <= n /\ N <= n'
                               ==> mdist (padic_metric p)
                                   ((padic_of_rational o inv o q) n,
                                    (padic_of_rational o inv o q) n') <
                                   d) [sufficient25] by X_GEN_TAC `M:num`, hyp, hyp2, hyp3, fold, fact, hyp4, given_fact, sufficient26;
              (exists N.
                   forall n.
                       N <= n
                       ==> (\n.
                                ~(q n = &0) /\ e <= pnorm p (padic_of_rational (q n)))
                           n)
              ==> (exists N.
                       forall n n'.
                           N <= n /\ N <= n'
                           ==> mdist (padic_metric p)
                               ((padic_of_rational o inv o q) n,
                                (padic_of_rational o inv o q) n') <
                               d) [sufficient24] by REWRITE_TAC [LEFT_IMP_EXISTS_THM], sufficient25;
            qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [EVENTUALLY_SEQUENTIALLY])), hyp, hyp2, hyp3, fold, fact, fact2, hyp4, given_fact, sufficient24;
            (&0 < d * e pow 2
             ==> (exists N.
                      forall n n'.
                          N <= n /\ N <= n'
                          ==> mdist (padic_metric p)
                              (padic_of_rational (q n),padic_of_rational (q n')) <
                              d * e pow 2))
            ==> (exists N.
                     forall n n'.
                         N <= n /\ N <= n'
                         ==> mdist (padic_metric p)
                             ((padic_of_rational o inv o q) n,
                              (padic_of_rational o inv o q) n') <
                             d) [sufficient22] by ASM_SIMP_TAC [REAL_LT_MUL; REAL_POW_LT], hyp, hyp2, hyp3, fold, fact, fact2, hyp4, sufficient23;
            (forall e.
                 &0 < e
                 ==> (exists N.
                          forall n n'.
                              N <= n /\ N <= n'
                              ==> mdist (padic_metric p)
                                  (padic_of_rational (q n),
                                   padic_of_rational (q n')) <
                                  e))
            ==> (exists N.
                     forall n n'.
                         N <= n /\ N <= n'
                         ==> mdist (padic_metric p)
                             ((padic_of_rational o inv o q) n,
                              (padic_of_rational o inv o q) n') <
                             d) [sufficient21] by DISCH_THEN ((o) MP_TAC (SPEC `(d:real) * e pow 2`)), hyp, hyp2, hyp3, fold, fact, fact2, hyp4, sufficient22;
            ((forall n. (\n. padic_of_rational (q n)) n IN mspace (padic_metric p))
             ==> cauchy_in (padic_metric p) (\n. padic_of_rational (q n)))
            ==> (exists N.
                     forall n n'.
                         N <= n /\ N <= n'
                         ==> mdist (padic_metric p)
                             ((padic_of_rational o inv o q) n,
                              (padic_of_rational o inv o q) n') <
                             d) [sufficient20] by REWRITE_TAC [cauchy_in; MSPACE_PADIC_METRIC; IN_UNIV], sufficient21;
          qed by FIRST_ASSUM
            ((o)
               ((o) MP_TAC
                  (MATCH_MP (REWRITE_RULE [IMP_CONJ_ALT] CONVERGENT_IMP_CAUCHY_IN)))
               (REWRITE_RULE [padic_topology])), hyp, hyp2, hyp3, fold, fact, fact2, hyp4, sufficient20;
        end;
        forall e.
            &0 < e
            ==> (exists N.
                     forall n n'.
                         N <= n /\ N <= n'
                         ==> mdist (padic_metric p)
                             ((padic_of_rational o inv o q) n,
                              (padic_of_rational o inv o q) n') <
                             e) [sufficient18] by X_GEN_TAC `d:real`, hyp, hyp2, hyp3, fold, fact, fact2, sufficient19;
      qed by REWRITE_TAC [cauchy_in; MSPACE_PADIC_METRIC; IN_UNIV], sufficient18;
      (exists x.
           limit (mtopology (padic_metric p)) (padic_of_rational o inv o q) x
           sequentially)
      ==> (exists y. padic_mul p x y = padic_of_num 1) [second2]
      proof
        forall y.
            limit (mtopology (padic_metric p)) (padic_of_rational o inv o q) y
            sequentially
            ==> padic_mul p x y = padic_of_num 1 [sufficient45]
        proof
          let y be padic;
          assume limit (mtopology (padic_metric p)) (padic_of_rational o inv o q) y
          sequentially [hyp7];
          exists m f.
              ~trivial_limit sequentially /\
              limit (mtopology m) f (padic_mul p x y) sequentially /\
              limit (mtopology m) f (padic_of_num 1) sequentially [sufficient46]
          proof
            take padic_metric p;
            take (\(x,y). padic_mul p x y) o
            (\n. padic_of_rational (q n),padic_of_rational (inv (q n)));
            limit (mtopology (padic_metric p))
            ((\(x,y). padic_mul p x y) o
             (\n. padic_of_rational (q n),padic_of_rational (inv (q n))))
            (padic_mul p x y)
            sequentially /\
            limit (mtopology (padic_metric p))
            ((\(x,y). padic_mul p x y) o
             (\n. padic_of_rational (q n),padic_of_rational (inv (q n))))
            (padic_of_num 1)
            sequentially [sufficient47]
            proof
              thus limit (mtopology (padic_metric p))
              ((\(x,y). padic_mul p x y) o
               (\n. padic_of_rational (q n),padic_of_rational (inv (q n))))
              (padic_mul p x y)
              sequentially
              proof
                padic_mul p x y = (\(x,y). padic_mul p x y) (x,y) [first3] by REWRITE_TAC [];
                limit (mtopology (padic_metric p))
                ((\(x,y). padic_mul p x y) o
                 (\n. padic_of_rational (q n),padic_of_rational (inv (q n))))
                ((\(x,y). padic_mul p x y) (x,y))
                sequentially [second3]
                proof
                  exists top.
                      continuous_map (top,mtopology (padic_metric p))
                      (\(x,y). padic_mul p x y) /\
                      limit top
                      (\n. padic_of_rational (q n),padic_of_rational (inv (q n)))
                      (x,y)
                      sequentially [sufficient53]
                  proof
                    take prod_topology (padic_topology p) (padic_topology p);
                    now [sufficient55]
                      assume limit (padic_topology p) (\x. padic_of_rational (inv (q x))) y
                      sequentially [hyp8];
                      thus limit (prod_topology (padic_topology p) (padic_topology p))
                      (\n. padic_of_rational (q n),padic_of_rational (inv (q n)))
                      (x,y)
                      sequentially by ASM_REWRITE_TAC [LIMIT_PAIRWISE; o_DEF], hyp, hyp2, hyp3, fold, fact, fact2, hyp8;
                    end;
                    limit (prod_topology (padic_topology p) (padic_topology p))
                    (\n. padic_of_rational (q n),padic_of_rational (inv (q n)))
                    (x,y)
                    sequentially [sufficient54] by RULE_ASSUM_TAC (REWRITE_RULE [o_DEF; GSYM padic_topology]), hyp, hyp2, hyp3, fold, fact, fact2, hyp7, sufficient55;
                  qed by SIMP_TAC [CONTINUOUS_MAP_PADIC_MULTIPLICATION; GSYM padic_topology], hyp, hyp2, hyp3, fold, fact, fact2, hyp7, sufficient54;
                qed by MATCH_MP_TAC CONTINUOUS_MAP_LIMIT, sufficient53;
              qed by SUBGOAL_THEN
                `padic_mul p x y = (\(x,y). padic_mul p x y) (x,y)`
                SUBST1_TAC, hyp, hyp2, hyp3, fold, fact, fact2, hyp7, first3, second3;
              thus limit (mtopology (padic_metric p))
              ((\(x,y). padic_mul p x y) o
               (\n. padic_of_rational (q n),padic_of_rational (inv (q n))))
              (padic_of_num 1)
              sequentially
              proof
                now [sufficient52]
                  let n be num;
                  thus (\n. ~(q n = &0) /\ e <= pnorm p (padic_of_rational (q n))) n
                  ==> (\x. padic_of_rational (q x * inv (q x)) = padic_of_num 1) n by SIMP_TAC [REAL_MUL_RINV; padic_of_num];
                end;
                forall x.
                    (\n. ~(q n = &0) /\ e <= pnorm p (padic_of_rational (q n))) x
                    ==> (\x. padic_of_rational (q x * inv (q x)) = padic_of_num 1) x [sufficient51] by X_GEN_TAC `n:num`, hyp, hyp2, hyp3, fold, fact, hyp7, sufficient52;
                eventually (\x. padic_of_rational (q x * inv (q x)) = padic_of_num 1)
                sequentially [sufficient50] by FIRST_X_ASSUM
                  ((o) MATCH_MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ_ALT] EVENTUALLY_MONO))), hyp, hyp2, hyp3, fold, fact, fact2, hyp7, sufficient51;
                padic_of_num 1 IN (:padic) /\
                eventually
                (\x.
                     padic_mul p (padic_of_rational (q x))
                     (padic_of_rational (inv (q x))) =
                     padic_of_num 1)
                sequentially [sufficient49] by ASM_SIMP_TAC [IN_UNIV; PADIC_MUL_OF_RATIONAL; RATIONAL_CLOSED], hyp, hyp2, hyp3, fold, fact, fact2, hyp7, sufficient50;
                padic_of_num 1 IN topspace (mtopology (padic_metric p)) /\
                eventually
                (\x.
                     ((\(x,y). padic_mul p x y) o
                      (\n. padic_of_rational (q n),padic_of_rational (inv (q n))))
                     x =
                     padic_of_num 1)
                sequentially [sufficient48] by REWRITE_TAC [o_DEF; GSYM padic_topology; TOPSPACE_PADIC_TOPOLOGY], sufficient49;
              qed by MATCH_MP_TAC LIMIT_EVENTUALLY, sufficient48;
            end;
          qed by REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY], sufficient47;
        qed by MATCH_MP_TAC (ISPEC `sequentially` LIMIT_METRIC_UNIQUE), sufficient46;
      qed by MATCH_MP_TAC MONO_EXISTS, sufficient45;
      (cauchy_in (padic_metric p) (padic_of_rational o inv o q)
       ==> (exists x.
                limit (mtopology (padic_metric p))
                (padic_of_rational o inv o q)
                x
                sequentially))
      ==> (exists y. padic_mul p x y = padic_of_num 1) [sufficient17] by ANTS_TAC, hyp, hyp2, hyp3, fold, fact, fact2, first, second2;
      (forall s.
           cauchy_in (padic_metric p) s
           ==> (exists x.
                    limit (mtopology (padic_metric p)) s x sequentially))
      ==> (exists y. padic_mul p x y = padic_of_num 1) [sufficient16] by DISCH_THEN
        ((o) MP_TAC (SPEC `padic_of_rational o inv o (q:num->real)`)), hyp, hyp2, hyp3, fold, fact, fact2, sufficient17;
      mcomplete (padic_metric p)
      ==> (exists y. padic_mul p x y = padic_of_num 1) [sufficient15] by REWRITE_TAC [mcomplete], sufficient16;
    qed by MP_TAC (SPEC `p:num` MCOMPLETE_PADIC_METRIC), hyp, hyp2, hyp3, fold, fact, fact2, sufficient15;
  end;
  (exists x'.
       (forall n. rational (x' n)) /\
       limit (padic_topology p) (\n. padic_of_rational (x' n)) x
       sequentially)
  ==> (exists y. padic_mul p x y = padic_of_num 1) [sufficient13] by DISCH_THEN (X_CHOOSE_THEN `q:num->real` STRIP_ASSUME_TAC), hyp, sufficient14;
  (exists x' f.
       (f = (\n. padic_of_rational (x' n)) /\
        (forall n. x' n IN rational)) /\
       limit (padic_topology p) f x sequentially)
  ==> (exists y. padic_mul p x y = padic_of_num 1) [sufficient12] by REWRITE_TAC [GSYM CONJ_ASSOC; UNWIND_THM2; IN], sufficient13;
  (exists f x'.
       (f = (\n. padic_of_rational (x' n)) /\
        (forall n. x' n IN rational)) /\
       limit (padic_topology p) f x sequentially)
  ==> (exists y. padic_mul p x y = padic_of_num 1) [sufficient11] by ONCE_REWRITE_TAC [SWAP_EXISTS_THM], sufficient12;
  (exists f.
       (exists x.
            f = (\n. padic_of_rational (x n)) /\
            (forall n. x n IN rational)) /\
       limit (padic_topology p) f x sequentially)
  ==> (exists y. padic_mul p x y = padic_of_num 1) [sufficient10] by REWRITE_TAC [LEFT_AND_EXISTS_THM], sufficient11;
  (exists f.
       (exists x.
            (forall n. f n = padic_of_rational (x n)) /\
            (forall n. x n IN rational)) /\
       limit (padic_topology p) f x sequentially)
  ==> (exists y. padic_mul p x y = padic_of_num 1) [sufficient9] by ONCE_REWRITE_TAC [GSYM FUN_EQ_THM], sufficient10;
  (exists f.
       (forall n. exists x. f n = padic_of_rational x /\ x IN rational) /\
       limit (padic_topology p) f x sequentially)
  ==> (exists y. padic_mul p x y = padic_of_num 1) [sufficient8] by REWRITE_TAC [SKOLEM_THM; FORALL_AND_THM], sufficient9;
  (exists f.
       (forall n. f n IN IMAGE padic_of_rational rational) /\
       limit (padic_topology p) f x sequentially)
  ==> (exists y. padic_mul p x y = padic_of_num 1) [sufficient7] by REWRITE_TAC [IN_IMAGE], sufficient8;
  (forall x.
       exists f.
           (forall n. f n IN IMAGE padic_of_rational rational) /\
           limit (padic_topology p) f x sequentially)
  ==> (exists y. padic_mul p x y = padic_of_num 1) [sufficient6] by DISCH_THEN ((o) MP_TAC (SPEC `x:padic`)), hyp, sufficient7;
  (forall x.
       exists f.
           (forall n. f n IN prational) /\
           limit (padic_topology p) f x sequentially)
  ==> (exists y. padic_mul p x y = padic_of_num 1) [sufficient5] by REWRITE_TAC [GSYM IMAGE_PADIC_OF_RATIONAL_RATIONAL], sufficient6;
  (:padic) =
  {x | exists f.
           (forall n. f n IN prational) /\
           limit (padic_topology p) f x sequentially}
  ==> (exists y. padic_mul p x y = padic_of_num 1) [sufficient4] by REWRITE_TAC [EXTENSION; IN_UNIV; IN_ELIM_THM], sufficient5;
  mtopology (padic_metric p) closure_of prational =
  {x | x IN mspace (padic_metric p) /\
       (exists f.
            (forall n. f n IN prational INTER mspace (padic_metric p)) /\
            limit (mtopology (padic_metric p)) f x sequentially)}
  ==> (exists y. padic_mul p x y = padic_of_num 1) [sufficient3] by REWRITE_TAC
    [CLOSURE_OF_PRATIONAL;
    MSPACE_PADIC_METRIC;
    GSYM padic_topology;
    INTER_UNIV;
    IN_UNIV], sufficient4;
  exists y. padic_mul p x y = padic_of_num 1 [sufficient2] by MP_TAC
    (ISPECL [`padic_metric p`; `prational`]
       CLOSURE_OF_SEQUENTIALLY), hyp, sufficient3;
  padic_mul p x (@y. padic_mul p x y = padic_of_num 1) = padic_of_num 1 [sufficient] by CONV_TAC SELECT_CONV, hyp, sufficient2;
qed by ASM_REWRITE_TAC [padic_inv], hyp, sufficient;
|miz}));;

let PADIC_MUL_LINV = Miz3_inline.prove
 (`!p x. ~(x = padic_of_num 0)
         ==> padic_mul p (padic_inv p x) x = padic_of_num 1`,
  ("@binding:Examples/padics.ml:1201:4:PADIC_MUL_LINV:0", {miz|forall p x.
    ~(x = padic_of_num 0)
    ==> padic_mul p (padic_inv p x) x = padic_of_num 1 by (ONCE_REWRITE_TAC [PADIC_MUL_SYM] THEN REWRITE_TAC [PADIC_MUL_RINV]);
|miz}));;

let PNORM_INV = Miz3_inline.prove
 (`!p x. pnorm p (padic_inv p x) = inv(pnorm p x)`,
  ("@binding:Examples/padics.ml:1206:4:PNORM_INV:0", {miz|forall p x. pnorm p (padic_inv p x) = inv (pnorm p x)
proof
  let p be num;
  let x be padic;
  cases;
  suppose x = padic_of_num 0 [case_hyp];
  qed by ASM_REWRITE_TAC [REAL_INV_0; PADIC_INV_0; PNORM_0], case_hyp;
  suppose ~(x = padic_of_num 0) [case_hyp2];
    pnorm p (padic_inv p x) * pnorm p x = &1 [sufficient] by ASM_SIMP_TAC [GSYM PNORM_MUL; PADIC_MUL_LINV; PNORM_1], case_hyp2;
  qed by MATCH_MP_TAC (REAL_FIELD `x * y = &1 ==> x = inv y`), sufficient;
end;
|miz}));;

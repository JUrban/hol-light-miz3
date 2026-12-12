(* ========================================================================= *)
(* Brunn-Minkowski theorem and related results.                              *)
(* ========================================================================= *)

needs "Multivariate/realanalysis.ml";;

(* ------------------------------------------------------------------------- *)
(* First, the special case of a box.                                         *)
(* ------------------------------------------------------------------------- *)

let BRUNN_MINKOWSKI_INTERVAL = Miz3_inline.prove
 (`!a b c d:real^N.
    ~(interval[a,b] = {}) /\ ~(interval[c,d] = {})
    ==> root (dimindex(:N))
             (measure {x + y | x IN interval[a,b] /\ y IN interval[c,d]})
        >= root (dimindex(:N)) (measure(interval[a,b])) +
           root (dimindex(:N)) (measure(interval[c,d]))`,
  ("@binding:Examples/brunn_minkowski.ml:11:4:BRUNN_MINKOWSKI_INTERVAL:0", {miz|!(a:real^N) b c d. (~(interval [a,b] = {}) /\ ~(interval [c,d] = {})
==> root (dimindex (:N))
    (measure {x + y | x IN interval [a,b] /\ y IN interval [c,d]}) >=
    root (dimindex (:N)) (measure (interval [a,b])) +
    root (dimindex (:N)) (measure (interval [c,d])))
proof
  let a b c d be real^N;
  assume ~(interval [a,b] = {}) /\ ~(interval [c,d] = {}) [hyp];
  ~(interval [a,b] = {}) [part] by MESON_TAC, hyp;
  ~(interval [c,d] = {}) [part2] by MESON_TAC, hyp;
  now [sufficient2]
    assume forall i. 1 <= i /\ i <= dimindex (:N) ==> a$i <= b$i [hyp2];
    assume forall i. 1 <= i /\ i <= dimindex (:N) ==> c$i <= d$i [hyp3];
    thus root (dimindex (:N)) (measure (interval [a,b])) +
    root (dimindex (:N)) (measure (interval [c,d])) <=
    root (dimindex (:N)) (measure (interval [a + c,b + d]))
    proof
      cases;
      suppose measure (interval [a,b]) = &0 [case_hyp];
        forall i.
            1 <= i /\ i <= dimindex (:N)
            ==> &0 <= (\i. d$i - c$i) i /\
                (\i. d$i - c$i) i <= (\i. (b$i + d$i) - (a$i + c$i)) i [sufficient5]
        proof
          let i be num;
          assume 1 <= i /\ i <= dimindex (:N) [hyp4];
          (1 <= i /\ i <= dimindex (:N) ==> a$i <= b$i)
          ==> (1 <= i /\ i <= dimindex (:N) ==> c$i <= d$i)
          ==> &0 <= (\i. d$i - c$i) i /\
              (\i. d$i - c$i) i <= (\i. (b$i + d$i) - (a$i + c$i)) i [sufficient6] by (ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC), case_hyp, hyp4;
        qed by REPEAT (FIRST_X_ASSUM ((o) MP_TAC (SPEC `i:num`))), hyp2, hyp3, case_hyp, hyp4, sufficient6;
        product (1..dimindex (:N)) (\i. d$i - c$i) <=
        product (1..dimindex (:N)) (\i. (b$i + d$i) - (a$i + c$i)) [sufficient4] by MATCH_MP_TAC PRODUCT_LE_NUMSEG, sufficient5;
        measure (interval [c,d]) <= measure (interval [a + c,b + d]) [sufficient3] by ASM_SIMP_TAC
          [MEASURE_INTERVAL;
          CONTENT_CLOSED_INTERVAL;
          VECTOR_ADD_COMPONENT;
          REAL_ARITH `a <= b /\ c <= d ==> a + c <= b + d`], hyp2, hyp3, case_hyp, sufficient4;
      qed by ASM_SIMP_TAC
        [ROOT_0;
        DIMINDEX_GE_1;
        LE_1;
        REAL_ADD_LID;
        ROOT_MONO_LE_EQ;
        MEASURE_POS_LE;
        MEASURABLE_INTERVAL], hyp2, hyp3, case_hyp, sufficient3;
      suppose ~(measure (interval [a,b]) = &0) [case_hyp2];
        (forall i. 1 <= i /\ i <= dimindex (:N) ==> a$i < b$i)
        ==> root (dimindex (:N)) (measure (interval [a,b])) +
            root (dimindex (:N)) (measure (interval [c,d])) <=
            root (dimindex (:N)) (measure (interval [a + c,b + d])) [sufficient9]
        proof
          assume forall i. 1 <= i /\ i <= dimindex (:N) ==> a$i < b$i [hyp5];
          cases;
          suppose measure (interval [c,d]) = &0 [case_hyp3];
            forall i.
                1 <= i /\ i <= dimindex (:N)
                ==> &0 <= (\i. b$i - a$i) i /\
                    (\i. b$i - a$i) i <= (\i. (b$i + d$i) - (a$i + c$i)) i [sufficient12]
            proof
              let i be num;
              assume 1 <= i /\ i <= dimindex (:N) [hyp6];
              (1 <= i /\ i <= dimindex (:N) ==> a$i <= b$i)
              ==> (1 <= i /\ i <= dimindex (:N) ==> c$i <= d$i)
              ==> (1 <= i /\ i <= dimindex (:N) ==> a$i < b$i)
              ==> &0 <= (\i. b$i - a$i) i /\
                  (\i. b$i - a$i) i <= (\i. (b$i + d$i) - (a$i + c$i)) i [sufficient13] by (ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC), case_hyp3, hyp6;
            qed by REPEAT (FIRST_X_ASSUM ((o) MP_TAC (SPEC `i:num`))), hyp2, hyp3, hyp5, case_hyp3, hyp6, sufficient13;
            product (1..dimindex (:N)) (\i. b$i - a$i) <=
            product (1..dimindex (:N)) (\i. (b$i + d$i) - (a$i + c$i)) [sufficient11] by MATCH_MP_TAC PRODUCT_LE_NUMSEG, sufficient12;
            measure (interval [a,b]) <= measure (interval [a + c,b + d]) [sufficient10] by ASM_SIMP_TAC
              [MEASURE_INTERVAL;
              CONTENT_CLOSED_INTERVAL;
              VECTOR_ADD_COMPONENT;
              REAL_ARITH `a <= b /\ c <= d ==> a + c <= b + d`], hyp2, hyp3, hyp5, case_hyp3, sufficient11;
          qed by ASM_SIMP_TAC
            [ROOT_0;
            DIMINDEX_GE_1;
            LE_1;
            REAL_ADD_RID;
            ROOT_MONO_LE_EQ;
            MEASURE_POS_LE;
            MEASURABLE_INTERVAL], hyp2, hyp3, hyp5, case_hyp3, sufficient10;
          suppose ~(measure (interval [c,d]) = &0) [case_hyp4];
            (forall i. 1 <= i /\ i <= dimindex (:N) ==> c$i < d$i)
            ==> root (dimindex (:N)) (measure (interval [a,b])) +
                root (dimindex (:N)) (measure (interval [c,d])) <=
                root (dimindex (:N)) (measure (interval [a + c,b + d])) [sufficient16]
            proof
              assume forall i. 1 <= i /\ i <= dimindex (:N) ==> c$i < d$i [hyp7];
              &0 <
              root (dimindex (:N))
              (product (1..dimindex (:N)) (\i. (b$i + d$i) - (a$i + c$i))) [first]
              proof
                &0 < product (1..dimindex (:N)) (\i. (b$i + d$i) - (a$i + c$i)) [sufficient20] by ASM_SIMP_TAC
                  [GSYM REAL_LE_LDIV_EQ;
                  PRODUCT_POS_LT_NUMSEG;
                  IN_NUMSEG;
                  REAL_ARITH `a < b /\ c < d ==> &0 < (b + d) - (a + c)`;
                  DIMINDEX_GE_1;
                  LE_1], hyp5, hyp7;
              qed by MATCH_MP_TAC ROOT_POS_LT, sufficient20;
              ((root (dimindex (:N)) (product (1..dimindex (:N)) (\i. b$i - a$i)) +
                root (dimindex (:N)) (product (1..dimindex (:N)) (\i. d$i - c$i))) /
               root (dimindex (:N))
               (product (1..dimindex (:N)) (\i. (b$i + d$i) - (a$i + c$i))) <=
               &1 <=>
               root (dimindex (:N)) (product (1..dimindex (:N)) (\i. b$i - a$i)) +
               root (dimindex (:N)) (product (1..dimindex (:N)) (\i. d$i - c$i)) <=
               &1 *
               root (dimindex (:N))
               (product (1..dimindex (:N)) (\i. (b$i + d$i) - (a$i + c$i))))
              ==> root (dimindex (:N)) (product (1..dimindex (:N)) (\i. b$i - a$i)) +
                  root (dimindex (:N)) (product (1..dimindex (:N)) (\i. d$i - c$i)) <=
                  &1 *
                  root (dimindex (:N))
                  (product (1..dimindex (:N)) (\i. (b$i + d$i) - (a$i + c$i))) [second]
              proof
                exists y.
                    root (dimindex (:N))
                    (product (1..dimindex (:N))
                    (\x. (b$x - a$x) / ((b$x + d$x) - (a$x + c$x)))) +
                    root (dimindex (:N))
                    (product (1..dimindex (:N))
                    (\x. (d$x - c$x) / ((b$x + d$x) - (a$x + c$x)))) <=
                    y /\
                    y <= &1 [sufficient26]
                proof
                  take sum (1..dimindex (:N)) (\i. (b$i - a$i) / ((b$i + d$i) - (a$i + c$i))) /
                  &(dimindex (:N)) +
                  sum (1..dimindex (:N)) (\i. (d$i - c$i) / ((b$i + d$i) - (a$i + c$i))) /
                  &(dimindex (:N));
                  thus root (dimindex (:N))
                  (product (1..dimindex (:N))
                  (\x. (b$x - a$x) / ((b$x + d$x) - (a$x + c$x)))) +
                  root (dimindex (:N))
                  (product (1..dimindex (:N))
                  (\x. (d$x - c$x) / ((b$x + d$x) - (a$x + c$x)))) <=
                  sum (1..dimindex (:N)) (\i. (b$i - a$i) / ((b$i + d$i) - (a$i + c$i))) /
                  &(dimindex (:N)) +
                  sum (1..dimindex (:N)) (\i. (d$i - c$i) / ((b$i + d$i) - (a$i + c$i))) /
                  &(dimindex (:N))
                  proof
                    root (dimindex (:N))
                    (product (1..dimindex (:N))
                    (\x. (b$x - a$x) / ((b$x + d$x) - (a$x + c$x)))) <=
                    sum (1..dimindex (:N)) (\i. (b$i - a$i) / ((b$i + d$i) - (a$i + c$i))) /
                    &(dimindex (:N)) /\
                    root (dimindex (:N))
                    (product (1..dimindex (:N))
                    (\x. (d$x - c$x) / ((b$x + d$x) - (a$x + c$x)))) <=
                    sum (1..dimindex (:N)) (\i. (d$i - c$i) / ((b$i + d$i) - (a$i + c$i))) /
                    &(dimindex (:N)) [sufficient31]
                    proof
                      thus root (dimindex (:N))
                      (product (1..dimindex (:N))
                      (\x. (b$x - a$x) / ((b$x + d$x) - (a$x + c$x)))) <=
                      sum (1..dimindex (:N)) (\i. (b$i - a$i) / ((b$i + d$i) - (a$i + c$i))) /
                      &(dimindex (:N))
                      proof
                        forall p.
                            1 <= p /\ p <= dimindex (:N)
                            ==> &0 <= (\i. (b$i - a$i) / ((b$i + d$i) - (a$i + c$i))) p [first3]
                        proof
                          now [sufficient40]
                            let i be num;
                            thus 1 <= i /\ i <= dimindex (:N)
                            ==> &0 <= (\i. (b$i - a$i) / ((b$i + d$i) - (a$i + c$i))) i
                            proof
                              assume 1 <= i /\ i <= dimindex (:N) [hyp10];
                              (1 <= i /\ i <= dimindex (:N) ==> a$i <= b$i)
                              ==> (1 <= i /\ i <= dimindex (:N) ==> c$i <= d$i)
                              ==> (1 <= i /\ i <= dimindex (:N) ==> a$i < b$i)
                              ==> (1 <= i /\ i <= dimindex (:N) ==> c$i < d$i)
                              ==> &0 <= b$i - a$i /\ &0 <= (b$i + d$i) - (a$i + c$i) [sufficient43] by (ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC), hyp10;
                              &0 <= b$i - a$i /\ &0 <= (b$i + d$i) - (a$i + c$i) [sufficient42] by REPEAT (FIRST_X_ASSUM ((o) MP_TAC (SPEC `i:num`))), hyp2, hyp3, hyp5, hyp7, hyp10, sufficient43;
                              &0 <= (b$i - a$i) / ((b$i + d$i) - (a$i + c$i)) [sufficient41] by MATCH_MP_TAC REAL_LE_DIV, sufficient42;
                            qed by REWRITE_TAC [REAL_SUB_LE], sufficient41;
                          end;
                        qed by X_GEN_TAC `i:num`, hyp2, hyp3, hyp5, hyp7, sufficient40;
                        forall i.
                            1 <= i /\ i <= dimindex (:N)
                            ==> &0 <= (b$i - a$i) / ((b$i + d$i) - (a$i + c$i)) [second3]
                        proof
                          let i be num;
                          assume 1 <= i /\ i <= dimindex (:N) [hyp11];
                          (1 <= i /\ i <= dimindex (:N) ==> a$i <= b$i)
                          ==> (1 <= i /\ i <= dimindex (:N) ==> c$i <= d$i)
                          ==> (1 <= i /\ i <= dimindex (:N) ==> a$i < b$i)
                          ==> (1 <= i /\ i <= dimindex (:N) ==> c$i < d$i)
                          ==> &0 <= b$i - a$i /\ &0 <= (b$i + d$i) - (a$i + c$i) [sufficient45] by (ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC), hyp11;
                          &0 <= b$i - a$i /\ &0 <= (b$i + d$i) - (a$i + c$i) [sufficient44] by REPEAT (FIRST_X_ASSUM ((o) MP_TAC (SPEC `i:num`))), hyp2, hyp3, hyp5, hyp7, hyp11, sufficient45;
                        qed by MATCH_MP_TAC REAL_LE_DIV, sufficient44;
                        (~(dimindex (:N) = 0) /\
                         &0 <=
                         sum (1..dimindex (:N)) (\i. (b$i - a$i) / ((b$i + d$i) - (a$i + c$i))) /
                         &(dimindex (:N))
                         ==> (root (dimindex (:N))
                              (product (1..dimindex (:N))
                              (\x. (b$x - a$x) / ((b$x + d$x) - (a$x + c$x)))) <=
                              sum (1..dimindex (:N))
                              (\i. (b$i - a$i) / ((b$i + d$i) - (a$i + c$i))) /
                              &(dimindex (:N)) <=>
                              product (1..dimindex (:N))
                              (\x. (b$x - a$x) / ((b$x + d$x) - (a$x + c$x))) <=
                              (sum (1..dimindex (:N))
                               (\i. (b$i - a$i) / ((b$i + d$i) - (a$i + c$i))) /
                               &(dimindex (:N))) pow
                              dimindex (:N)))
                        ==> root (dimindex (:N))
                            (product (1..dimindex (:N))
                            (\x. (b$x - a$x) / ((b$x + d$x) - (a$x + c$x)))) <=
                            sum (1..dimindex (:N))
                            (\i. (b$i - a$i) / ((b$i + d$i) - (a$i + c$i))) /
                            &(dimindex (:N)) [sufficient39] by thenl_ ANTS_TAC
                          [then_
                             (SIMP_TAC
                                [REAL_OF_NUM_LT;
                                REAL_OF_NUM_EQ;
                                DIMINDEX_GE_1;
                                LE_1;
                                REAL_LE_RDIV_EQ;
                                REAL_MUL_LZERO]) (MATCH_MP_TAC SUM_POS_LE_NUMSEG);
                          then_ (then_ (DISCH_THEN SUBST1_TAC) (MATCH_MP_TAC AGM))
                            (SIMP_TAC [HAS_SIZE_NUMSEG_1; DIMINDEX_GE_1; LE_1; IN_NUMSEG])], hyp2, hyp3, hyp5, hyp7, first3, second3;
                      qed by W ((o) ((o) MP_TAC (PART_MATCH ((o) lhand rand) REAL_ROOT_LE)) snd), hyp2, hyp3, hyp5, hyp7, sufficient39;
                      thus root (dimindex (:N))
                      (product (1..dimindex (:N))
                      (\x. (d$x - c$x) / ((b$x + d$x) - (a$x + c$x)))) <=
                      sum (1..dimindex (:N)) (\i. (d$i - c$i) / ((b$i + d$i) - (a$i + c$i))) /
                      &(dimindex (:N))
                      proof
                        forall p.
                            1 <= p /\ p <= dimindex (:N)
                            ==> &0 <= (\i. (d$i - c$i) / ((b$i + d$i) - (a$i + c$i))) p [first2]
                        proof
                          now [sufficient33]
                            let i be num;
                            thus 1 <= i /\ i <= dimindex (:N)
                            ==> &0 <= (\i. (d$i - c$i) / ((b$i + d$i) - (a$i + c$i))) i
                            proof
                              assume 1 <= i /\ i <= dimindex (:N) [hyp8];
                              (1 <= i /\ i <= dimindex (:N) ==> a$i <= b$i)
                              ==> (1 <= i /\ i <= dimindex (:N) ==> c$i <= d$i)
                              ==> (1 <= i /\ i <= dimindex (:N) ==> a$i < b$i)
                              ==> (1 <= i /\ i <= dimindex (:N) ==> c$i < d$i)
                              ==> &0 <= d$i - c$i /\ &0 <= (b$i + d$i) - (a$i + c$i) [sufficient36] by (ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC), hyp8;
                              &0 <= d$i - c$i /\ &0 <= (b$i + d$i) - (a$i + c$i) [sufficient35] by REPEAT (FIRST_X_ASSUM ((o) MP_TAC (SPEC `i:num`))), hyp2, hyp3, hyp5, hyp7, hyp8, sufficient36;
                              &0 <= (d$i - c$i) / ((b$i + d$i) - (a$i + c$i)) [sufficient34] by MATCH_MP_TAC REAL_LE_DIV, sufficient35;
                            qed by REWRITE_TAC [REAL_SUB_LE], sufficient34;
                          end;
                        qed by X_GEN_TAC `i:num`, hyp2, hyp3, hyp5, hyp7, sufficient33;
                        forall i.
                            1 <= i /\ i <= dimindex (:N)
                            ==> &0 <= (d$i - c$i) / ((b$i + d$i) - (a$i + c$i)) [second2]
                        proof
                          let i be num;
                          assume 1 <= i /\ i <= dimindex (:N) [hyp9];
                          (1 <= i /\ i <= dimindex (:N) ==> a$i <= b$i)
                          ==> (1 <= i /\ i <= dimindex (:N) ==> c$i <= d$i)
                          ==> (1 <= i /\ i <= dimindex (:N) ==> a$i < b$i)
                          ==> (1 <= i /\ i <= dimindex (:N) ==> c$i < d$i)
                          ==> &0 <= d$i - c$i /\ &0 <= (b$i + d$i) - (a$i + c$i) [sufficient38] by (ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC), hyp9;
                          &0 <= d$i - c$i /\ &0 <= (b$i + d$i) - (a$i + c$i) [sufficient37] by REPEAT (FIRST_X_ASSUM ((o) MP_TAC (SPEC `i:num`))), hyp2, hyp3, hyp5, hyp7, hyp9, sufficient38;
                        qed by MATCH_MP_TAC REAL_LE_DIV, sufficient37;
                        (~(dimindex (:N) = 0) /\
                         &0 <=
                         sum (1..dimindex (:N)) (\i. (d$i - c$i) / ((b$i + d$i) - (a$i + c$i))) /
                         &(dimindex (:N))
                         ==> (root (dimindex (:N))
                              (product (1..dimindex (:N))
                              (\x. (d$x - c$x) / ((b$x + d$x) - (a$x + c$x)))) <=
                              sum (1..dimindex (:N))
                              (\i. (d$i - c$i) / ((b$i + d$i) - (a$i + c$i))) /
                              &(dimindex (:N)) <=>
                              product (1..dimindex (:N))
                              (\x. (d$x - c$x) / ((b$x + d$x) - (a$x + c$x))) <=
                              (sum (1..dimindex (:N))
                               (\i. (d$i - c$i) / ((b$i + d$i) - (a$i + c$i))) /
                               &(dimindex (:N))) pow
                              dimindex (:N)))
                        ==> root (dimindex (:N))
                            (product (1..dimindex (:N))
                            (\x. (d$x - c$x) / ((b$x + d$x) - (a$x + c$x)))) <=
                            sum (1..dimindex (:N))
                            (\i. (d$i - c$i) / ((b$i + d$i) - (a$i + c$i))) /
                            &(dimindex (:N)) [sufficient32] by thenl_ ANTS_TAC
                          [then_
                             (SIMP_TAC
                                [REAL_OF_NUM_LT;
                                REAL_OF_NUM_EQ;
                                DIMINDEX_GE_1;
                                LE_1;
                                REAL_LE_RDIV_EQ;
                                REAL_MUL_LZERO]) (MATCH_MP_TAC SUM_POS_LE_NUMSEG);
                          then_ (then_ (DISCH_THEN SUBST1_TAC) (MATCH_MP_TAC AGM))
                            (SIMP_TAC [HAS_SIZE_NUMSEG_1; DIMINDEX_GE_1; LE_1; IN_NUMSEG])], hyp2, hyp3, hyp5, hyp7, first2, second2;
                      qed by W ((o) ((o) MP_TAC (PART_MATCH ((o) lhand rand) REAL_ROOT_LE)) snd), hyp2, hyp3, hyp5, hyp7, sufficient32;
                    end;
                  qed by MATCH_MP_TAC REAL_LE_ADD2, sufficient31;
                  thus sum (1..dimindex (:N)) (\i. (b$i - a$i) / ((b$i + d$i) - (a$i + c$i))) /
                  &(dimindex (:N)) +
                  sum (1..dimindex (:N)) (\i. (d$i - c$i) / ((b$i + d$i) - (a$i + c$i))) /
                  &(dimindex (:N)) <=
                  &1
                  proof
                    (&(dimindex (:N)) * &1) * inv (&(dimindex (:N))) <= &1 [sufficient30] by ASM_SIMP_TAC
                      [REAL_MUL_RID;
                      REAL_MUL_RINV;
                      REAL_LE_REFL;
                      REAL_OF_NUM_EQ;
                      DIMINDEX_NONZERO];
                    sum (1..dimindex (:N)) (\i. &1) * inv (&(dimindex (:N))) <= &1 [sufficient29] by REWRITE_TAC [SUM_CONST_NUMSEG; ADD_SUB], sufficient30;
                    sum (1..dimindex (:N))
                    (\i.
                         (b$i - a$i) * inv ((b$i + d$i) - (a$i + c$i)) +
                         (d$i - c$i) * inv ((b$i + d$i) - (a$i + c$i))) *
                    inv (&(dimindex (:N))) <=
                    &1 [sufficient28] by ASM_SIMP_TAC
                      [REAL_FIELD
                         `a < b /\ c < d
                           ==> (b - a) * inv((b + d) - (a + c)) +
                               (d - c) * inv((b + d) - (a + c)) = &1`], hyp2, hyp3, hyp5, hyp7, sufficient29;
                    (sum (1..dimindex (:N))
                     (\i. (b$i - a$i) * inv ((b$i + d$i) - (a$i + c$i))) +
                     sum (1..dimindex (:N))
                     (\i. (d$i - c$i) * inv ((b$i + d$i) - (a$i + c$i)))) *
                    inv (&(dimindex (:N))) <=
                    &1 [sufficient27] by REWRITE_TAC [GSYM SUM_ADD_NUMSEG], sufficient28;
                  qed by REWRITE_TAC [real_div; GSYM REAL_ADD_RDISTRIB], sufficient27;
                end;
                root (dimindex (:N))
                (product (1..dimindex (:N))
                (\x. (b$x - a$x) / ((b$x + d$x) - (a$x + c$x)))) +
                root (dimindex (:N))
                (product (1..dimindex (:N))
                (\x. (d$x - c$x) / ((b$x + d$x) - (a$x + c$x)))) <=
                &1 [sufficient25] by MATCH_MP_TAC REAL_LE_TRANS, sufficient26;
                root (dimindex (:N))
                (product (1..dimindex (:N)) (\i. b$i - a$i) /
                 product (1..dimindex (:N)) (\i. (b$i + d$i) - (a$i + c$i))) +
                root (dimindex (:N))
                (product (1..dimindex (:N)) (\i. d$i - c$i) /
                 product (1..dimindex (:N)) (\i. (b$i + d$i) - (a$i + c$i))) <=
                &1 [sufficient24] by REWRITE_TAC [GSYM PRODUCT_DIV_NUMSEG], sufficient25;
                root (dimindex (:N)) (product (1..dimindex (:N)) (\i. b$i - a$i)) /
                root (dimindex (:N))
                (product (1..dimindex (:N)) (\i. (b$i + d$i) - (a$i + c$i))) +
                root (dimindex (:N)) (product (1..dimindex (:N)) (\i. d$i - c$i)) /
                root (dimindex (:N))
                (product (1..dimindex (:N)) (\i. (b$i + d$i) - (a$i + c$i))) <=
                &1 [sufficient23] by REWRITE_TAC [GSYM REAL_ROOT_DIV], sufficient24;
                root (dimindex (:N)) (product (1..dimindex (:N)) (\i. b$i - a$i)) *
                inv
                (root (dimindex (:N))
                (product (1..dimindex (:N)) (\i. (b$i + d$i) - (a$i + c$i)))) +
                root (dimindex (:N)) (product (1..dimindex (:N)) (\i. d$i - c$i)) *
                inv
                (root (dimindex (:N))
                (product (1..dimindex (:N)) (\i. (b$i + d$i) - (a$i + c$i)))) <=
                &1 [sufficient22] by REWRITE_TAC [GSYM real_div], sufficient23;
                (root (dimindex (:N)) (product (1..dimindex (:N)) (\i. b$i - a$i)) +
                 root (dimindex (:N)) (product (1..dimindex (:N)) (\i. d$i - c$i))) /
                root (dimindex (:N))
                (product (1..dimindex (:N)) (\i. (b$i + d$i) - (a$i + c$i))) <=
                &1 [sufficient21] by REWRITE_TAC [real_div; REAL_ADD_RDISTRIB], sufficient22;
              qed by DISCH_THEN ((o) SUBST1_TAC SYM), hyp2, hyp3, hyp5, hyp7, sufficient21;
              (&0 <
               root (dimindex (:N))
               (product (1..dimindex (:N)) (\i. (b$i + d$i) - (a$i + c$i)))
               ==> ((root (dimindex (:N))
                     (product (1..dimindex (:N)) (\i. b$i - a$i)) +
                     root (dimindex (:N))
                     (product (1..dimindex (:N)) (\i. d$i - c$i))) /
                    root (dimindex (:N))
                    (product (1..dimindex (:N)) (\i. (b$i + d$i) - (a$i + c$i))) <=
                    &1 <=>
                    root (dimindex (:N)) (product (1..dimindex (:N)) (\i. b$i - a$i)) +
                    root (dimindex (:N)) (product (1..dimindex (:N)) (\i. d$i - c$i)) <=
                    &1 *
                    root (dimindex (:N))
                    (product (1..dimindex (:N)) (\i. (b$i + d$i) - (a$i + c$i)))))
              ==> root (dimindex (:N)) (product (1..dimindex (:N)) (\i. b$i - a$i)) +
                  root (dimindex (:N)) (product (1..dimindex (:N)) (\i. d$i - c$i)) <=
                  &1 *
                  root (dimindex (:N))
                  (product (1..dimindex (:N)) (\i. (b$i + d$i) - (a$i + c$i))) [sufficient19] by ANTS_TAC, hyp2, hyp3, hyp5, hyp7, first, second;
              root (dimindex (:N)) (product (1..dimindex (:N)) (\i. b$i - a$i)) +
              root (dimindex (:N)) (product (1..dimindex (:N)) (\i. d$i - c$i)) <=
              &1 *
              root (dimindex (:N))
              (product (1..dimindex (:N)) (\i. (b$i + d$i) - (a$i + c$i))) [sufficient18] by W ((o) ((o) MP_TAC (PART_MATCH ((o) rand rand) REAL_LE_LDIV_EQ)) snd), hyp2, hyp3, hyp5, hyp7, sufficient19;
              root (dimindex (:N)) (product (1..dimindex (:N)) (\i. b$i - a$i)) +
              root (dimindex (:N)) (product (1..dimindex (:N)) (\i. d$i - c$i)) <=
              root (dimindex (:N))
              (product (1..dimindex (:N)) (\i. (b$i + d$i) - (a$i + c$i))) [sufficient17] by GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID], hyp2, hyp3, hyp5, hyp7, sufficient18;
            qed by ASM_SIMP_TAC
              [MEASURE_INTERVAL;
              CONTENT_CLOSED_INTERVAL;
              VECTOR_ADD_COMPONENT;
              REAL_ARITH `a <= b /\ c <= d ==> a + c <= b + d`], hyp2, hyp3, hyp5, hyp7, sufficient17;
            ~negligible (interval [c,d])
            ==> root (dimindex (:N)) (measure (interval [a,b])) +
                root (dimindex (:N)) (measure (interval [c,d])) <=
                root (dimindex (:N)) (measure (interval [a + c,b + d])) [sufficient15] by REWRITE_TAC [NEGLIGIBLE_INTERVAL; INTERVAL_NE_EMPTY], sufficient16;
            ~(measure (interval [c,d]) = &0)
            ==> root (dimindex (:N)) (measure (interval [a,b])) +
                root (dimindex (:N)) (measure (interval [c,d])) <=
                root (dimindex (:N)) (measure (interval [a + c,b + d])) [sufficient14] by SIMP_TAC [MEASURABLE_MEASURE_EQ_0; MEASURABLE_INTERVAL], hyp2, hyp3, hyp5, sufficient15;
          qed by MATCH_MP_TAC, sufficient14, case_hyp4;
        end;
        ~negligible (interval [a,b])
        ==> root (dimindex (:N)) (measure (interval [a,b])) +
            root (dimindex (:N)) (measure (interval [c,d])) <=
            root (dimindex (:N)) (measure (interval [a + c,b + d])) [sufficient8] by REWRITE_TAC [NEGLIGIBLE_INTERVAL; INTERVAL_NE_EMPTY], sufficient9;
        ~(measure (interval [a,b]) = &0)
        ==> root (dimindex (:N)) (measure (interval [a,b])) +
            root (dimindex (:N)) (measure (interval [c,d])) <=
            root (dimindex (:N)) (measure (interval [a + c,b + d])) [sufficient7] by SIMP_TAC [MEASURABLE_MEASURE_EQ_0; MEASURABLE_INTERVAL], hyp2, hyp3, sufficient8;
      qed by MATCH_MP_TAC, sufficient7, case_hyp2;
    end;
  end;
  root (dimindex (:N)) (measure (interval [a,b])) +
  root (dimindex (:N)) (measure (interval [c,d])) <=
  root (dimindex (:N)) (measure (interval [a + c,b + d])) [sufficient] by RULE_ASSUM_TAC (REWRITE_RULE [INTERVAL_NE_EMPTY]), part, part2, sufficient2;
qed by ASM_SIMP_TAC [SUMS_INTERVALS; real_ge], part, part2, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now for a finite union of boxes.                                          *)
(* ------------------------------------------------------------------------- *)

let BRUNN_MINKOWSKI_ELEMENTARY = Miz3_inline.prove
 (`!s t:real^N->bool.
    (s = {} <=> t = {}) /\ (?d. d division_of s) /\ (?d. d division_of t)
    ==> root (dimindex(:N)) (measure {x + y | x IN s /\ y IN t})
        >= root (dimindex(:N)) (measure s) + root (dimindex(:N)) (measure t)`,
  ("@binding:Examples/brunn_minkowski.ml:94:4:BRUNN_MINKOWSKI_ELEMENTARY:0", {miz|(!(s :real^N->bool).
 !t.
     (s = {}) = t = {} /\
     (?d. d division_of s) /\
     (?d. d division_of t)
     ==> real_ge
         (root (dimindex (:N))
         (measure {vector_add x y | x IN s /\ y IN t}))
         (real_add (root (dimindex (:N)) (measure s))
         (root (dimindex (:N)) (measure t)))) [1]
proof
  !d1 d2 (s :real^N->bool) t.
      ((s :real^N->bool) = {}) = t = {} /\
      d1 division_of (s :real^N->bool) /\
      d2 division_of t
      ==> real_ge
          (root (dimindex (:N))
          (measure {vector_add x y | x IN (s :real^N->bool) /\ y IN t}))
          (real_add (root (dimindex (:N)) (measure (s :real^N->bool)))
          (root (dimindex (:N)) (measure t))) [2]
  proof
    let d1 d2 be (real^N->bool)->bool;
    let s t be real^N->bool;
    t = {}
    ==> (s = {}) = t = {} /\ d1 division_of s /\ d2 division_of t
    ==> real_ge
    (root (dimindex (:N)) (measure {vector_add x y | x IN s /\ y IN t}))
    (real_add (root (dimindex (:N)) (measure s))
    (root (dimindex (:N)) (measure t))) [3]
    proof
      assume t = {} [4];
      d2 division_of {}
      ==> d1 division_of s
      ==> s = {}
      ==> real_ge (real_of_num 0)
          (real_add (real_of_num 0) (real_of_num 0)) [5]
      proof
        assume d2 division_of {} [6];
        assume d1 division_of s [7];
        assume s = {} [8];
      qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REAL_ARITH_TAC),4,8,7,6;
      s = {} /\ d1 division_of s /\ d2 division_of {}
      ==> real_ge (real_of_num 0)
          (real_add (real_of_num 0) (real_of_num 0)) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),4,5;
      s = ({} :real^N->bool) /\
      d1 division_of s /\
      d2 division_of ({} :real^N->bool)
      ==> real_ge (root (dimindex (:N)) (measure ({} :real^N->bool)))
          (real_add (root (dimindex (:N)) (measure ({} :real^N->bool)))
          (root (dimindex (:N)) (measure ({} :real^N->bool)))) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [MEASURE_EMPTY; ROOT_0; DIMINDEX_NONZERO]),4,9;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [NOT_IN_EMPTY; SET_RULE (parse_term "{f x y |x,y| F} = {}")]),4,10;
    ~(t = {})
    ==> (s = {}) = t = {} /\ d1 division_of s /\ d2 division_of t
    ==> real_ge
    (root (dimindex (:N)) (measure {vector_add x y | x IN s /\ y IN t}))
    (real_add (root (dimindex (:N)) (measure s))
    (root (dimindex (:N)) (measure t))) [11]
    proof
      assume ~(t = {}) [12];
      !n.
          CARD d1 + CARD d2 = n
          ==> ~(s = {}) /\
              ~(t = {}) /\
              d1 division_of s /\
              d2 division_of t
          ==> real_ge
              (root (dimindex (:N))
              (measure {vector_add x y | x IN s /\ y IN t}))
              (real_add (root (dimindex (:N)) (measure s))
              (root (dimindex (:N)) (measure t))) [13]
      proof
        let n be num;
        !n.
            (!m.
                 m < n
                 ==> (!(d1 :(real^N->bool)->bool).
                      !d2 s t.
                          CARD d1 + CARD d2 = m /\
                          ~(s = {}) /\
                          ~(t = {}) /\
                          d1 division_of s /\
                          d2 division_of t
                          ==> real_ge
                              (root (dimindex (:N))
                              (measure
                              {vector_add x y | x IN s /\ y IN t}))
                              (real_add
                               (root (dimindex (:N)) (measure s))
                              (root (dimindex (:N)) (measure t)))))
            ==> (!(d1 :(real^N->bool)->bool).
                 !d2 s t.
                     CARD d1 + CARD d2 = n /\
                     ~(s = {}) /\
                     ~(t = {}) /\
                     d1 division_of s /\
                     d2 division_of t
                     ==> real_ge
                         (root (dimindex (:N))
                         (measure {vector_add x y | x IN s /\ y IN t}))
                         (real_add (root (dimindex (:N)) (measure s))
                         (root (dimindex (:N)) (measure t)))) [14]
        proof
          let n be num;
          (!(d1 :(real^N->bool)->bool).
           !d2 s t.
               CARD d1 + CARD d2 < n /\
               ~(s = {}) /\
               ~(t = {}) /\
               d1 division_of s /\
               d2 division_of t
               ==> real_ge
                   (root (dimindex (:N))
                   (measure {vector_add x y | x IN s /\ y IN t}))
                   (real_add (root (dimindex (:N)) (measure s))
                   (root (dimindex (:N)) (measure t))))
          ==> (!(d1 :(real^N->bool)->bool).
               !d2 s t.
                   CARD d1 + CARD d2 = n /\
                   ~(s = {}) /\
                   ~(t = {}) /\
                   d1 division_of s /\
                   d2 division_of t
                   ==> real_ge
                       (root (dimindex (:N))
                       (measure {vector_add x y | x IN s /\ y IN t}))
                       (real_add (root (dimindex (:N)) (measure s))
                       (root (dimindex (:N)) (measure t)))) [15]
          proof
            assume !(d1 :(real^N->bool)->bool) d2 s t.
                       CARD (d1 :(real^N->bool)->bool) + CARD d2 < n /\
                       ~(s = {}) /\
                       ~(t = {}) /\
                       (d1 :(real^N->bool)->bool) division_of s /\
                       d2 division_of t
                       ==> real_ge
                           (root (dimindex (:N))
                           (measure
                           {vector_add x y | x IN s /\ y IN t}))
                           (real_add (root (dimindex (:N)) (measure s))
                           (root (dimindex (:N)) (measure t))) [16];
            !d2 (d1 :(real^N->bool)->bool) t s.
                (CARD (d1 :(real^N->bool)->bool) + CARD d2 = n /\
                 ~(s = {}) /\
                 ~(t = {}) /\
                 (d1 :(real^N->bool)->bool) division_of s /\
                 d2 division_of t
                 ==> real_ge
                     (root (dimindex (:N))
                     (measure {vector_add x y | x IN s /\ y IN t}))
                     (real_add (root (dimindex (:N)) (measure s))
                     (root (dimindex (:N)) (measure t))))
                ==> CARD d2 + CARD (d1 :(real^N->bool)->bool) = n /\
                    ~(t = {}) /\
                    ~(s = {}) /\
                    d2 division_of t /\
                    (d1 :(real^N->bool)->bool) division_of s
                ==> real_ge
                    (root (dimindex (:N))
                    (measure {vector_add x y | x IN t /\ y IN s}))
                    (real_add (root (dimindex (:N)) (measure t))
                    (root (dimindex (:N)) (measure s))) [17]
            proof
              let d2 d1 be (real^N->bool)->bool;
              let t s be real^N->bool;
              CARD d2 + CARD d1 = n /\
              ~(t = {}) /\
              ~(s = {}) /\
              d2 division_of t /\
              d1 division_of s
              ==> CARD d1 + CARD d2 = n /\
                  ~(s = {}) /\
                  ~(t = {}) /\
                  d1 division_of s /\
                  d2 division_of t [18]
                by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [ADD_SYM; CONJ_ACI]),16;
              !x.
                  (?x' y. (x' IN s /\ y IN t) /\ x = vector_add x' y) =
                  (?x' y. (x' IN t /\ y IN s) /\ x = vector_add x' y) [19]
                by MIZ3_HOL_CONTEXT [""] (MESON_TAC [VECTOR_ADD_SYM]),16;
              {vector_add x y | x IN s /\ y IN t} =
              {vector_add x y | x IN t /\ y IN s} [20]
                by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM]),16,19;
              measure {vector_add x y | x IN s /\ y IN t} =
              measure {vector_add x y | x IN t /\ y IN s} [21]
                by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),16,20;
              root (dimindex (:N))
              (measure {vector_add x y | x IN s /\ y IN t}) =
              root (dimindex (:N))
              (measure {vector_add x y | x IN t /\ y IN s}) [22]
                by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),16,21;
              real_ge
              (root (dimindex (:N))
              (measure {vector_add x y | x IN s /\ y IN t}))
              (real_add (root (dimindex (:N)) (measure s))
              (root (dimindex (:N)) (measure t)))
              ==> real_ge
                  (root (dimindex (:N))
                  (measure {vector_add x y | x IN t /\ y IN s}))
                  (real_add (root (dimindex (:N)) (measure t))
                  (root (dimindex (:N)) (measure s))) [23]
                by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "x = y ==> x >= a + b ==> y >= b + a"))),16,22;
              (CARD d2 + CARD d1 = n /\
               ~(t = {}) /\
               ~(s = {}) /\
               d2 division_of t /\
               d1 division_of s
               ==> CARD d1 + CARD d2 = n /\
                   ~(s = {}) /\
                   ~(t = {}) /\
                   d1 division_of s /\
                   d2 division_of t) /\
              (real_ge
               (root (dimindex (:N))
               (measure {vector_add x y | x IN s /\ y IN t}))
               (real_add (root (dimindex (:N)) (measure s))
               (root (dimindex (:N)) (measure t)))
               ==> real_ge
                   (root (dimindex (:N))
                   (measure {vector_add x y | x IN t /\ y IN s}))
                   (real_add (root (dimindex (:N)) (measure t))
                   (root (dimindex (:N)) (measure s)))) [24]
                by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),16,18,23;
            qed
              by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_IMP),16,24;
            (!(d1 :(real^N->bool)->bool).
             !d2 s t.
                 (CARD d1 + CARD d2 = n /\
                  ~(s = {}) /\
                  ~(t = {}) /\
                  d1 division_of s /\
                  d2 division_of t
                  ==> real_ge
                      (root (dimindex (:N))
                      (measure {vector_add x y | x IN s /\ y IN t}))
                      (real_add (root (dimindex (:N)) (measure s))
                      (root (dimindex (:N)) (measure t))))
                 ==> CARD d2 + CARD d1 = n /\
                     ~(t = {}) /\
                     ~(s = {}) /\
                     d2 division_of t /\
                     d1 division_of s
                 ==> real_ge
                     (root (dimindex (:N))
                     (measure {vector_add x y | x IN t /\ y IN s}))
                     (real_add (root (dimindex (:N)) (measure t))
                     (root (dimindex (:N)) (measure s)))) [25]
              by MIZ3_HOL_BRANCHES [""] 1 (REPEAT GEN_TAC),16,17;
            (!(d1 :(real^N->bool)->bool).
             !d2 s t.
                 ~(2 <= CARD d1) /\ ~(2 <= CARD d2)
                 ==> CARD d1 + CARD d2 = n /\
                     ~(s = {}) /\
                     ~(t = {}) /\
                     d1 division_of s /\
                     d2 division_of t
                 ==> real_ge
                     (root (dimindex (:N))
                     (measure {vector_add x y | x IN s /\ y IN t}))
                     (real_add (root (dimindex (:N)) (measure s))
                     (root (dimindex (:N)) (measure t)))) [26]
            proof
              let d1 d2 be (real^N->bool)->bool;
              let s t be real^N->bool;
              FINITE d1 /\ FINITE d2
              ==> ~(2 <= CARD d1) /\ ~(2 <= CARD d2)
              ==> CARD d1 + CARD d2 = n /\
                  ~(s = {}) /\
                  ~(t = {}) /\
                  d1 division_of s /\
                  d2 division_of t
              ==> real_ge
                  (root (dimindex (:N))
                  (measure {vector_add x y | x IN s /\ y IN t}))
                  (real_add (root (dimindex (:N)) (measure s))
                  (root (dimindex (:N)) (measure t))) [27]
              proof
                assume FINITE d1 /\ FINITE d2 [28];
                d1 = {}
                ==> (d1 = {} \/ CARD d1 = 1) /\
                    (d2 = {} \/ CARD d2 = 1)
                ==> CARD d1 + CARD d2 = n /\
                    ~(s = {}) /\
                    ~(t = {}) /\
                    d1 division_of s /\
                    d2 division_of t
                ==> real_ge
                    (root (dimindex (:N))
                    (measure {vector_add x y | x IN s /\ y IN t}))
                    (real_add (root (dimindex (:N)) (measure s))
                    (root (dimindex (:N)) (measure t))) [29]
                proof
                  assume d1 = {} [30];
                  d2 = ({} :(real^N->bool)->bool) \/ CARD d2 = 1
                  ==> CARD ({} :(real^N->bool)->bool) + CARD d2 = n /\
                      ~(s = {}) /\
                      ~(t = {}) /\
                      s = {} /\
                      d2 division_of t
                  ==> real_ge
                      (root (dimindex (:N))
                      (measure {vector_add x y | x IN s /\ y IN t}))
                      (real_add (root (dimindex (:N)) (measure s))
                      (root (dimindex (:N)) (measure t))) [31]
                    by MIZ3_HOL_CONTEXT [""; ""; ""] (MESON_TAC []),16,28,30;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [EMPTY_DIVISION_OF]),16,28,30,31;
                ~(d1 = {})
                ==> (d1 = {} \/ CARD d1 = 1) /\
                    (d2 = {} \/ CARD d2 = 1)
                ==> CARD d1 + CARD d2 = n /\
                    ~(s = {}) /\
                    ~(t = {}) /\
                    d1 division_of s /\
                    d2 division_of t
                ==> real_ge
                    (root (dimindex (:N))
                    (measure {vector_add x y | x IN s /\ y IN t}))
                    (real_add (root (dimindex (:N)) (measure s))
                    (root (dimindex (:N)) (measure t))) [32]
                proof
                  assume ~(d1 = {}) [33];
                  d2 = {}
                  ==> (d1 = {} \/ CARD d1 = 1) /\
                      (d2 = {} \/ CARD d2 = 1)
                  ==> CARD d1 + CARD d2 = n /\
                      ~(s = {}) /\
                      ~(t = {}) /\
                      d1 division_of s /\
                      d2 division_of t
                  ==> real_ge
                      (root (dimindex (:N))
                      (measure {vector_add x y | x IN s /\ y IN t}))
                      (real_add (root (dimindex (:N)) (measure s))
                      (root (dimindex (:N)) (measure t))) [34]
                  proof
                    assume d2 = {} [35];
                    CARD d1 = 1
                    ==> CARD d1 + CARD ({} :(real^N->bool)->bool) = n /\
                        ~(s = {}) /\
                        ~(t = {}) /\
                        d1 division_of s /\
                        t = {}
                    ==> real_ge
                        (root (dimindex (:N))
                        (measure {vector_add x y | x IN s /\ y IN t}))
                        (real_add (root (dimindex (:N)) (measure s))
                        (root (dimindex (:N)) (measure t))) [36]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (MESON_TAC []),16,28,33,35;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [EMPTY_DIVISION_OF]),16,28,33,35,36;
                  ~(d2 = {})
                  ==> (d1 = {} \/ CARD d1 = 1) /\
                      (d2 = {} \/ CARD d2 = 1)
                  ==> CARD d1 + CARD d2 = n /\
                      ~(s = {}) /\
                      ~(t = {}) /\
                      d1 division_of s /\
                      d2 division_of t
                  ==> real_ge
                      (root (dimindex (:N))
                      (measure {vector_add x y | x IN s /\ y IN t}))
                      (real_add (root (dimindex (:N)) (measure s))
                      (root (dimindex (:N)) (measure t))) [37]
                  proof
                    assume ~(d2 = {}) [38];
                    CARD d2 = 1
                    ==> CARD d1 = 1
                    ==> CARD d1 + CARD d2 = n /\
                        ~(s = {}) /\
                        ~(t = {}) /\
                        d1 division_of s /\
                        d2 division_of t
                    ==> real_ge
                        (root (dimindex (:N))
                        (measure {vector_add x y | x IN s /\ y IN t}))
                        (real_add (root (dimindex (:N)) (measure s))
                        (root (dimindex (:N)) (measure t))) [39]
                    proof
                      assume CARD d2 = 1 [40];
                      assume CARD d1 = 1 [41];
                      d1 HAS_SIZE 1 /\ d2 HAS_SIZE 1 [42]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [HAS_SIZE]),16,28,33,38,41,40;
                      !u v.
                          CARD {v} = 1
                          ==> CARD {u} = 1
                          ==> ~({v} = {})
                          ==> ~({u} = {})
                          ==> FINITE {u} /\ FINITE {v}
                          ==> CARD {u} + CARD {v} = n /\
                              ~(s = {}) /\
                              ~(t = {}) /\
                              {u} division_of s /\
                              {v} division_of t
                          ==> real_ge
                              (root (dimindex (:N))
                              (measure
                              {vector_add x y | x IN s /\ y IN t}))
                              (real_add
                               (root (dimindex (:N)) (measure s))
                              (root (dimindex (:N)) (measure t))) [43]
                      proof
                        let u v be real^N->bool;
                        assume CARD {v} = 1 [44];
                        assume CARD {u} = 1 [45];
                        assume ~({v} = {}) [46];
                        assume ~({u} = {}) [47];
                        assume FINITE {u} /\ FINITE {v} [48];
                        {v} division_of t
                        ==> {u} division_of s
                        ==> ~(t = {})
                        ==> ~(s = {})
                        ==> CARD {u} + CARD {v} = n
                        ==> real_ge
                            (root (dimindex (:N))
                            (measure
                            {vector_add x y | x IN s /\ y IN t}))
                            (real_add
                             (root (dimindex (:N)) (measure s))
                            (root (dimindex (:N)) (measure t))) [49]
                        proof
                          assume {v} division_of t [50];
                          assume {u} division_of s [51];
                          assume ~(t = {}) [52];
                          assume ~(s = {}) [53];
                          assume CARD {u} + CARD {v} = n [54];
                          FINITE {v} /\
                          (!k.
                               k = v
                               ==> k SUBSET t /\
                                   ~(k = {}) /\
                                   (?(a :real^N).
                                    ?b. k = closed_interval [a,b])) /\
                          (!k1 k2.
                               k1 = v /\ k2 = v /\ ~(k1 = k2)
                               ==> interior k1 INTER interior k2 = {}) /\
                          v = t
                          ==> FINITE {u} /\
                              (!k.
                                   k = u
                                   ==> k SUBSET s /\
                                       ~(k = {}) /\
                                       (?(a :real^N).
                                        ?b. k = closed_interval [a,b])) /\
                              (!k1 k2.
                                   k1 = u /\ k2 = u /\ ~(k1 = k2)
                                   ==> interior k1 INTER interior k2 =
                                       {}) /\
                              u = s
                          ==> ~(t = {})
                          ==> ~(s = {})
                          ==> CARD {u} + CARD {v} = n
                          ==> CARD {v} = 1
                          ==> CARD {u} = 1
                          ==> ~({v} = {})
                          ==> ~({u} = {})
                          ==> FINITE {u} /\ FINITE {v}
                          ==> (!d1 d2 s t.
                                   CARD d1 + CARD d2 < n /\
                                   ~(s = {}) /\
                                   ~(t = {}) /\
                                   (FINITE d1 /\
                                    (!k.
                                         k IN d1
                                         ==> k SUBSET s /\
                                             ~(k = {}) /\
                                             (?(a :real^N).
                                              ?b.
                                                  k =
                                                  closed_interval [a,b])) /\
                                    (!k1 k2.
                                         k1 IN d1 /\
                                         k2 IN d1 /\
                                         ~(k1 = k2)
                                         ==> interior k1 INTER
                                             interior k2 =
                                             {}) /\
                                    UNIONS d1 = s) /\
                                   FINITE d2 /\
                                   (!k.
                                        k IN d2
                                        ==> k SUBSET t /\
                                            ~(k = {}) /\
                                            (?(a :real^N).
                                             ?b.
                                                 k =
                                                 closed_interval [a,b])) /\
                                   (!k1 k2.
                                        k1 IN d2 /\
                                        k2 IN d2 /\
                                        ~(k1 = k2)
                                        ==> interior k1 INTER
                                            interior k2 =
                                            {}) /\
                                   UNIONS d2 = t
                                   ==> real_ge
                                       (root (dimindex (:N))
                                       (measure
                                       {vector_add x y | x IN s /\
                                                         y IN t}))
                                       (real_add
                                        (root (dimindex (:N))
                                        (measure s))
                                       (root (dimindex (:N))
                                       (measure t))))
                          ==> real_ge
                              (root (dimindex (:N))
                              (measure
                              {vector_add x y | x IN s /\ y IN t}))
                              (real_add
                               (root (dimindex (:N)) (measure s))
                              (root (dimindex (:N)) (measure t))) [55]
                          proof
                            assume FINITE {v} /\
                                   (!k.
                                        k = v
                                        ==> k SUBSET t /\
                                            ~(k = {}) /\
                                            (?a b.
                                                 k =
                                                 closed_interval [a,b])) /\
                                   (!k1 k2.
                                        k1 = v /\ k2 = v /\ ~(k1 = k2)
                                        ==> interior k1 INTER
                                            interior k2 =
                                            {}) /\
                                   v = t [56];
                            assume FINITE {u} /\
                                   (!k.
                                        k = u
                                        ==> k SUBSET s /\
                                            ~(k = {}) /\
                                            (?a b.
                                                 k =
                                                 closed_interval [a,b])) /\
                                   (!k1 k2.
                                        k1 = u /\ k2 = u /\ ~(k1 = k2)
                                        ==> interior k1 INTER
                                            interior k2 =
                                            {}) /\
                                   u = s [57];
                            assume ~(t = {}) [58];
                            assume ~(s = {}) [59];
                            assume CARD {u} + CARD {v} = n [60];
                            assume CARD {v} = 1 [61];
                            assume CARD {u} = 1 [62];
                            assume ~({v} = {}) [63];
                            assume ~({u} = {}) [64];
                            assume FINITE {u} /\ FINITE {v} [65];
                            assume (!(d1 :(real^N->bool)->bool).
                                    !d2 s t.
                                        CARD d1 + CARD d2 < n /\
                                        ~(s = {}) /\
                                        ~(t = {}) /\
                                        (FINITE d1 /\
                                         (!k.
                                              k IN d1
                                              ==> k SUBSET s /\
                                                  ~(k = {}) /\
                                                  (?a b.
                                                       k =
                                                       closed_interval
                                                       [a,b])) /\
                                         (!k1 k2.
                                              k1 IN d1 /\
                                              k2 IN d1 /\
                                              ~(k1 = k2)
                                              ==> interior k1 INTER
                                                  interior k2 =
                                                  {}) /\
                                         UNIONS d1 = s) /\
                                        FINITE d2 /\
                                        (!k.
                                             k IN d2
                                             ==> k SUBSET t /\
                                                 ~(k = {}) /\
                                                 (?a b.
                                                      k =
                                                      closed_interval
                                                      [a,b])) /\
                                        (!k1 k2.
                                             k1 IN d2 /\
                                             k2 IN d2 /\
                                             ~(k1 = k2)
                                             ==> interior k1 INTER
                                                 interior k2 =
                                                 {}) /\
                                        UNIONS d2 = t
                                        ==> real_ge
                                            (root (dimindex (:N))
                                            (measure
                                            {vector_add x y | x IN s /\
                                                              y IN t}))
                                            (real_add
                                             (root (dimindex (:N))
                                             (measure s))
                                            (root (dimindex (:N))
                                            (measure t)))) [66];
                            ~(v = {})
                            ==> ~(u = {})
                            ==> (!k.
                                     k = u
                                     ==> k SUBSET u /\
                                         ~(k = {}) /\
                                         (?a b.
                                              k = closed_interval [a,b]))
                            ==> (!k.
                                     k = v
                                     ==> k SUBSET v /\
                                         ~(k = {}) /\
                                         (?a b.
                                              k = closed_interval [a,b]))
                            ==> real_ge
                                (root (dimindex (:N))
                                (measure
                                {vector_add x y | x IN u /\ y IN v}))
                                (real_add
                                 (root (dimindex (:N)) (measure u))
                                (root (dimindex (:N)) (measure v))) [67]
                            proof
                              assume ~(v = {}) [68];
                              assume ~(u = {}) [69];
                              !a' b' a b.
                                  v = closed_interval [a',b']
                                  ==> v SUBSET v
                                  ==> u = closed_interval [a,b]
                                  ==> u SUBSET u
                                  ==> real_ge
                                      (root (dimindex (:N))
                                      (measure
                                      {vector_add x y | x IN u /\
                                                        y IN v}))
                                      (real_add
                                       (root (dimindex (:N))
                                       (measure u))
                                      (root (dimindex (:N))
                                      (measure v))) [70]
                              proof
                                let a' b' a b be real^N;
                                assume (v = closed_interval [a',b']) [71];
                                assume v SUBSET v [72];
                                assume (u = closed_interval [a,b]) [73];
                                assume u SUBSET u [74];
                                ~(closed_interval [a,b] = {}) /\
                                ~(closed_interval [a',b'] = {}) [75]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),66,65,64,63,62,61,60,69,68,74,73,72,71;
                                real_ge
                                (root (dimindex (:N))
                                (measure
                                {vector_add x y | x IN
                                                  closed_interval [a,b] /\
                                                  y IN
                                                  closed_interval
                                                  [a',b']}))
                                (real_add
                                 (root (dimindex (:N))
                                 (measure (closed_interval [a,b])))
                                (root (dimindex (:N))
                                (measure (closed_interval [a',b'])))) [76]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC BRUNN_MINKOWSKI_INTERVAL),66,65,64,63,62,61,60,69,68,74,73,72,71,75;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),66,65,64,63,62,61,60,69,68,74,73,72,71,76;
                              u SUBSET u /\
                              ~(u = {}) /\
                              (?a b. u = closed_interval [a,b])
                              ==> v SUBSET v /\
                                  ~(v = {}) /\
                                  (?a b. v = closed_interval [a,b])
                              ==> real_ge
                                  (root (dimindex (:N))
                                  (measure
                                  {vector_add x y | x IN u /\ y IN v}))
                                  (real_add
                                   (root (dimindex (:N)) (measure u))
                                  (root (dimindex (:N)) (measure v))) [77]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),66,65,64,63,62,61,60,69,68,70;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_UNWIND_THM2]),66,65,64,63,62,61,60,69,68,77;
                          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) (CONJUNCTS_THEN2 MP_TAC ((o) ((o) SUBST_ALL_TAC SYM) CONJUNCT2))
        CONJUNCT2))),66,65,64,63,62,61,60,59,58,57,56,67;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [division_of; UNIONS_1; IN_SING])),16,48,47,46,45,44,54,53,52,51,50,55;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),16,48,47,46,45,44,49;
                      (?a. d1 = {a}) /\ (?a. d2 = {a})
                      ==> CARD d1 + CARD d2 = n /\
                          ~(s = {}) /\
                          ~(t = {}) /\
                          d1 division_of s /\
                          d2 division_of t
                      ==> real_ge
                          (root (dimindex (:N))
                          (measure {vector_add x y | x IN s /\ y IN t}))
                          (real_add (root (dimindex (:N)) (measure s))
                          (root (dimindex (:N)) (measure t))) [78]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2
     (X_CHOOSE_THEN (parse_term "u:real^N->bool") SUBST_ALL_TAC)
     (X_CHOOSE_THEN (parse_term "v:real^N->bool") SUBST_ALL_TAC))),16,28,33,38,41,40,43;
                      d1 HAS_SIZE 1 /\ d2 HAS_SIZE 1
                      ==> CARD d1 + CARD d2 = n /\
                          ~(s = {}) /\
                          ~(t = {}) /\
                          d1 division_of s /\
                          d2 division_of t
                      ==> real_ge
                          (root (dimindex (:N))
                          (measure {vector_add x y | x IN s /\ y IN t}))
                          (real_add (root (dimindex (:N)) (measure s))
                          (root (dimindex (:N)) (measure t))) [79]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (CONV_TAC (LAND_CONV (BINOP_CONV HAS_SIZE_CONV))),16,28,33,38,41,40,78;
                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(d1:(real^N->bool)->bool) HAS_SIZE 1 /\\\n      (d2:(real^N->bool)->bool) HAS_SIZE 1")
  MP_TAC),16,28,33,38,41,40,42,79;
                    CARD d1 = 1 /\ CARD d2 = 1
                    ==> CARD d1 + CARD d2 = n /\
                        ~(s = {}) /\
                        ~(t = {}) /\
                        d1 division_of s /\
                        d2 division_of t
                    ==> real_ge
                        (root (dimindex (:N))
                        (measure {vector_add x y | x IN s /\ y IN t}))
                        (real_add (root (dimindex (:N)) (measure s))
                        (root (dimindex (:N)) (measure t))) [80]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),16,28,33,38,39;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),16,28,33,38,80;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "d2:(real^N->bool)->bool = {}")),16,28,33,34,37;
                (d1 = {} \/ CARD d1 = 1) /\ (d2 = {} \/ CARD d2 = 1)
                ==> CARD d1 + CARD d2 = n /\
                    ~(s = {}) /\
                    ~(t = {}) /\
                    d1 division_of s /\
                    d2 division_of t
                ==> real_ge
                    (root (dimindex (:N))
                    (measure {vector_add x y | x IN s /\ y IN t}))
                    (real_add (root (dimindex (:N)) (measure s))
                    (root (dimindex (:N)) (measure t))) [81]
                  by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "d1:(real^N->bool)->bool = {}")),16,28,29,32;
              qed
                by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC
  [CARD_EQ_0; ARITH_RULE (parse_term "~(2 <= n) <=> n = 0 \\/ n = 1")]),16,28,81;
              ~(FINITE d1 /\ FINITE d2)
              ==> ~(2 <= CARD d1) /\ ~(2 <= CARD d2)
              ==> CARD d1 + CARD d2 = n /\
                  ~(s = {}) /\
                  ~(t = {}) /\
                  d1 division_of s /\
                  d2 division_of t
              ==> real_ge
                  (root (dimindex (:N))
                  (measure {vector_add x y | x IN s /\ y IN t}))
                  (real_add (root (dimindex (:N)) (measure s))
                  (root (dimindex (:N)) (measure t))) [82]
              proof
                assume ~(FINITE d1 /\ FINITE d2) [83];
                ~(2 <= CARD d1) /\ ~(2 <= CARD d2)
                ==> CARD d1 + CARD d2 = n /\
                    ~(s = {}) /\
                    ~(t = {}) /\
                    (FINITE d1 /\
                     (!k.
                          k IN d1
                          ==> k SUBSET s /\
                              ~(k = {}) /\
                              (?a b. k = closed_interval [a,b])) /\
                     (!k1 k2.
                          k1 IN d1 /\ k2 IN d1 /\ ~(k1 = k2)
                          ==> interior k1 INTER interior k2 = {}) /\
                     UNIONS d1 = s) /\
                    FINITE d2 /\
                    (!k.
                         k IN d2
                         ==> k SUBSET t /\
                             ~(k = {}) /\
                             (?a b. k = closed_interval [a,b])) /\
                    (!k1 k2.
                         k1 IN d2 /\ k2 IN d2 /\ ~(k1 = k2)
                         ==> interior k1 INTER interior k2 = {}) /\
                    UNIONS d2 = t
                ==> real_ge
                    (root (dimindex (:N))
                    (measure {vector_add x y | x IN s /\ y IN t}))
                    (real_add (root (dimindex (:N)) (measure s))
                    (root (dimindex (:N)) (measure t))) [84]
                  by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),16,83;
              qed
                by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [division_of]),16,83,84;
            qed
              by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC
  (parse_term
     "FINITE(d1:(real^N->bool)->bool) /\\\n                   FINITE(d2:(real^N->bool)->bool)")),16,27,82;
            !d1 (d2 :(real^N->bool)->bool) s t.
                (d2 :(real^N->bool)->bool) division_of t
                ==> d1 division_of s
                ==> ~(t = {})
                ==> ~(s = {})
                ==> CARD d1 + CARD (d2 :(real^N->bool)->bool) = n
                ==> negligible s
                ==> real_ge
                    (root (dimindex (:N))
                    (measure {vector_add x y | x IN s /\ y IN t}))
                    (real_add (root (dimindex (:N)) (measure s))
                    (root (dimindex (:N)) (measure t))) [85]
            proof
              let d1 d2 be (real^N->bool)->bool;
              let s t be real^N->bool;
              assume d2 division_of t [86];
              assume d1 division_of s [87];
              assume ~(t = {}) [88];
              assume ~(s = {}) [89];
              assume CARD d1 + CARD d2 = n [90];
              assume negligible s [91];
              measure s = (real_of_num 0) [92]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [MEASURE_EQ_0]),16,91,90,89,88,87,86;
              ?a. a IN s [93]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),16,91,90,89,88,87,86;
              !a.
                  a IN s
                  ==> real_le (measure t)
                      (measure {vector_add x y | x IN s /\ y IN t}) [94]
              proof
                let a be real^N;
                assume a IN s [95];
                real_le (measure t)
                (measure (IMAGE (\x. vector_add a x) t)) [96]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [MEASURE_TRANSLATION; REAL_LE_REFL]),16,91,90,89,88,87,86,95;
                measurable t [97]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MEASURABLE_ELEMENTARY]),16,91,90,89,88,87,86,95;
                compact s /\ compact t [98]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ELEMENTARY_COMPACT]),16,91,90,89,88,87,86,95;
                compact {vector_add x y | x IN s /\ y IN t} [99]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COMPACT_SUMS),16,91,90,89,88,87,86,95,98;
                measurable {vector_add x y | x IN s /\ y IN t} [100]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MEASURABLE_COMPACT),16,91,90,89,88,87,86,95,99;
                !x.
                    x IN t
                    ==> (?x' y.
                             (x' IN s /\ y IN t) /\
                             vector_add a x = vector_add x' y) [101]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),16,91,90,89,88,87,86,95;
                measurable {vector_add x y | x IN s /\ y IN t} /\
                (!x.
                     x IN t
                     ==> (?x' y.
                              (x' IN s /\ y IN t) /\
                              vector_add a x = vector_add x' y)) [102]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),16,91,90,89,88,87,86,95,100,101;
                measurable {vector_add x y | x IN s /\ y IN t} /\
                IMAGE (\x. vector_add a x) t SUBSET
                {vector_add x y | x IN s /\ y IN t} [103]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM]),16,91,90,89,88,87,86,95,102;
                measurable t /\
                measurable {vector_add x y | x IN s /\ y IN t} /\
                IMAGE (\x. vector_add a x) t SUBSET
                {vector_add x y | x IN s /\ y IN t} [104]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),16,91,90,89,88,87,86,95,97,103;
                measurable (IMAGE (\x. vector_add a x) t) /\
                measurable {vector_add x y | x IN s /\ y IN t} /\
                IMAGE (\x. vector_add a x) t SUBSET
                {vector_add x y | x IN s /\ y IN t} [105]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MEASURABLE_TRANSLATION_EQ]),16,91,90,89,88,87,86,95,104;
                real_le (measure (IMAGE (\x. vector_add a x) t))
                (measure {vector_add x y | x IN s /\ y IN t}) [106]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MEASURE_SUBSET),16,91,90,89,88,87,86,95,105;
                real_le (measure t)
                (measure (IMAGE (\x. vector_add a x) t)) /\
                real_le (measure (IMAGE (\x. vector_add a x) t))
                (measure {vector_add x y | x IN s /\ y IN t}) [107]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),16,91,90,89,88,87,86,95,96,106;
                ?y.
                    real_le (measure t) y /\
                    real_le y
                    (measure {vector_add x y | x IN s /\ y IN t}) [108]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "measure(IMAGE (\\x:real^N. a + x) t)")),16,91,90,89,88,87,86,95,107;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),16,91,90,89,88,87,86,95,108;
              real_le (measure t)
              (measure {vector_add x y | x IN s /\ y IN t}) [109]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?a:real^N. a IN s") STRIP_ASSUME_TAC),16,91,90,89,88,87,86,93,94;
              real_le (root (dimindex (:N)) (measure t))
              (root (dimindex (:N))
              (measure {vector_add x y | x IN s /\ y IN t})) [110]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ROOT_MONO_LE),16,91,90,89,88,87,86,109;
              real_ge
              (root (dimindex (:N))
              (measure {vector_add x y | x IN s /\ y IN t}))
              (real_add (root (dimindex (:N)) (real_of_num 0))
              (root (dimindex (:N)) (measure t))) [111]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [ROOT_0; DIMINDEX_NONZERO; REAL_ADD_LID; real_ge]),16,91,90,89,88,87,86,110;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "measure(s:real^N->bool) = &0") SUBST1_TAC),16,91,90,89,88,87,86,92,111;
            !d1 d2 (s :real^N->bool) t.
                negligible (s :real^N->bool)
                ==> CARD d1 + CARD d2 = n /\
                    ~((s :real^N->bool) = {}) /\
                    ~(t = {}) /\
                    d1 division_of (s :real^N->bool) /\
                    d2 division_of t
                ==> real_ge
                    (root (dimindex (:N))
                    (measure
                    {vector_add x y | x IN (s :real^N->bool) /\ y IN t}))
                    (real_add
                     (root (dimindex (:N)) (measure (s :real^N->bool)))
                    (root (dimindex (:N)) (measure t))) [112]
              by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),16,85;
            !i j s t k d1 (d2 :(real^N->bool)->bool).
                (d2 :(real^N->bool)->bool) division_of t
                ==> d1 division_of s
                ==> ~negligible t
                ==> ~negligible s
                ==> ~(t = {})
                ==> ~(s = {})
                ==> real_div
                    (measure
                    (t INTER {x | real_ge (x$k) (real_of_num 0)}))
                    (measure t) =
                    real_div
                    (measure
                    (s INTER {x | real_ge (x$k) (real_of_num 0)}))
                    (measure s)
                ==> real_div
                    (measure
                    (t INTER {x | real_le (x$k) (real_of_num 0)}))
                    (measure t) =
                    real_div
                    (measure
                    (s INTER {x | real_le (x$k) (real_of_num 0)}))
                    (measure s)
                ==> ~negligible j
                ==> j SUBSET {x | real_ge (x$k) (real_of_num 0)}
                ==> j IN d1
                ==> ~negligible i
                ==> i SUBSET {x | real_le (x$k) (real_of_num 0)}
                ==> i IN d1
                ==> ~(i = j)
                ==> k <= dimindex (:N)
                ==> 1 <= k
                ==> CARD d1 + CARD (d2 :(real^N->bool)->bool) = n
                ==> real_ge
                    (root (dimindex (:N))
                    (measure {vector_add x y | x IN s /\ y IN t}))
                    (real_add (root (dimindex (:N)) (measure s))
                    (root (dimindex (:N)) (measure t))) [113]
            proof
              let i j s t be real^N->bool;
              let k be num;
              let d1 d2 be (real^N->bool)->bool;
              assume d2 division_of t [114];
              assume d1 division_of s [115];
              assume ~negligible t [116];
              assume ~negligible s [117];
              assume ~(t = {}) [118];
              assume ~(s = {}) [119];
              assume real_div
                     (measure
                     (t INTER {x | real_ge (x$k) (real_of_num 0)}))
                     (measure t) =
                     real_div
                     (measure
                     (s INTER {x | real_ge (x$k) (real_of_num 0)}))
                     (measure s) [120];
              assume real_div
                     (measure
                     (t INTER {x | real_le (x$k) (real_of_num 0)}))
                     (measure t) =
                     real_div
                     (measure
                     (s INTER {x | real_le (x$k) (real_of_num 0)}))
                     (measure s) [121];
              assume ~negligible j [122];
              assume j SUBSET {x | real_ge (x$k) (real_of_num 0)} [123];
              assume j IN d1 [124];
              assume ~negligible i [125];
              assume i SUBSET {x | real_le (x$k) (real_of_num 0)} [126];
              assume i IN d1 [127];
              assume ~(i = j) [128];
              assume k <= dimindex (:N) [129];
              assume 1 <= k [130];
              assume CARD d1 + CARD d2 = n [131];
              measurable s /\ measurable t [132]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MEASURABLE_ELEMENTARY]),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114;
              measurable t
              ==> measurable s
              ==> real_le
                  (real_add (root (dimindex (:N)) (measure s))
                  (root (dimindex (:N)) (measure t)))
                  (root (dimindex (:N))
                  (measure {vector_add x y | x IN s /\ y IN t})) [133]
              proof
                assume measurable t [134];
                assume measurable s [135];
                compact s /\ compact t [136]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ELEMENTARY_COMPACT]),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134;
                compact {vector_add x y | x IN s /\ y IN t} [137]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COMPACT_SUMS),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,136;
                measurable {vector_add x y | x IN s /\ y IN t} [138]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MEASURABLE_COMPACT),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,137;
                measurable {vector_add x y | x IN s /\ y IN t}
                ==> real_le
                    (real_add (root (dimindex (:N)) (measure s))
                    (root (dimindex (:N)) (measure t)))
                    (root (dimindex (:N))
                    (measure {vector_add x y | x IN s /\ y IN t})) [139]
                proof
                  assume measurable {vector_add x y | x IN s /\ y IN t} [140];
                  real_lt (real_of_num 0) (measure s) /\
                  real_lt (real_of_num 0) (measure t) [141]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MEASURABLE_MEASURE_POS_LT]),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140;
                  real_lt (real_of_num 0) (measure t)
                  ==> real_lt (real_of_num 0) (measure s)
                  ==> real_le
                      (real_add (root (dimindex (:N)) (measure s))
                      (root (dimindex (:N)) (measure t)))
                      (root (dimindex (:N))
                      (measure {vector_add x y | x IN s /\ y IN t})) [142]
                  proof
                    assume real_lt (real_of_num 0) (measure t) [143];
                    assume real_lt (real_of_num 0) (measure s) [144];
                    FINITE d1 /\ FINITE d2 [145]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DIVISION_OF_FINITE]),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143;
                    FINITE d2
                    ==> FINITE d1
                    ==> real_le
                        (real_add (root (dimindex (:N)) (measure s))
                        (root (dimindex (:N)) (measure t)))
                        (root (dimindex (:N))
                        (measure {vector_add x y | x IN s /\ y IN t})) [146]
                    proof
                      assume FINITE d2 [147];
                      assume FINITE d1 [148];
                      !dl.
                          {l INTER {x | real_le (x$k) (real_of_num 0)} | l | 
                          l IN d1 DELETE j /\
                          ~(l INTER {x | real_le (x$k) (real_of_num 0)} =
                            {})} =
                          dl
                          ==> real_le
                              (real_pow
                               (real_add
                                (root (dimindex (:N)) (measure s))
                               (root (dimindex (:N)) (measure t)))
                              (dimindex (:N)))
                              (measure
                              {vector_add x y | x IN s /\ y IN t}) [149]
                      proof
                        let dl be (real^N->bool)->bool;
                        assume {l INTER
                                {x | real_le (x$k) (real_of_num 0)} | l | 
                               l IN d1 DELETE j /\
                               ~(l INTER
                                 {x | real_le (x$k) (real_of_num 0)} =
                                 {})} =
                               dl [150];
                        !dr.
                            {l INTER
                             {x | real_ge (x$k) (real_of_num 0)} | l | 
                            l IN d1 DELETE i /\
                            ~(l INTER
                              {x | real_ge (x$k) (real_of_num 0)} =
                              {})} =
                            dr
                            ==> real_le
                                (real_pow
                                 (real_add
                                  (root (dimindex (:N)) (measure s))
                                 (root (dimindex (:N)) (measure t)))
                                (dimindex (:N)))
                                (measure
                                {vector_add x y | x IN s /\ y IN t}) [151]
                        proof
                          let dr be (real^N->bool)->bool;
                          assume {l INTER
                                  {x | real_ge (x$k) (real_of_num 0)} | l | 
                                 l IN d1 DELETE i /\
                                 ~(l INTER
                                   {x | real_ge (x$k) (real_of_num 0)} =
                                   {})} =
                                 dr [152];
                          FINITE d1 /\
                          (!k.
                               k IN d1
                               ==> k SUBSET s /\
                                   ~(k = {}) /\
                                   (?a b. k = closed_interval [a,b])) /\
                          (!k1 k2.
                               k1 IN d1 /\ k2 IN d1 /\ ~(k1 = k2)
                               ==> interior k1 INTER interior k2 = {}) /\
                          UNIONS d1 = s
                          ==> i SUBSET s [153]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),16,131,130,129,128,127,126,124,123,122,121,120,119,118,117,116,114,135,134,140,144,143,148,147,150,152;
                          d1 division_of s ==> i SUBSET s [154]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [division_of]),16,131,130,129,128,127,126,124,123,122,121,120,119,118,117,116,114,135,134,140,144,143,148,147,150,152,153;
                          i SUBSET s [155]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "d1 division_of (s:real^N->bool)")),16,131,130,129,128,127,126,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,154;
                          i SUBSET
                          s INTER {x | real_le (x$k) (real_of_num 0)} [156]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SUBSET_INTER]),16,131,130,129,128,127,126,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,155;
                          negligible
                          (s INTER {x | real_le (x$k) (real_of_num 0)})
                          ==> negligible i [157]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] NEGLIGIBLE_SUBSET)),16,131,130,129,128,127,126,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,156;
                          ~negligible i
                          ==> ~negligible
                               (s INTER
                                {x | real_le (x$k) (real_of_num 0)}) [158]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONTRAPOS_THM]),16,131,130,129,128,127,126,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,157;
                          ~negligible
                           (s INTER
                            {x | real_le (x$k) (real_of_num 0)}) [159]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~negligible(i:real^N->bool)")),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,158;
                          FINITE d1 /\
                          (!k.
                               k IN d1
                               ==> k SUBSET s /\
                                   ~(k = {}) /\
                                   (?a b. k = closed_interval [a,b])) /\
                          (!k1 k2.
                               k1 IN d1 /\ k2 IN d1 /\ ~(k1 = k2)
                               ==> interior k1 INTER interior k2 = {}) /\
                          UNIONS d1 = s
                          ==> j SUBSET s [160]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),16,131,130,129,128,127,126,125,124,123,121,120,119,118,117,116,114,135,134,140,144,143,148,147,150,152;
                          d1 division_of s ==> j SUBSET s [161]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [division_of]),16,131,130,129,128,127,126,125,124,123,121,120,119,118,117,116,114,135,134,140,144,143,148,147,150,152,160;
                          j SUBSET s [162]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "d1 division_of (s:real^N->bool)")),16,131,130,129,128,127,126,125,124,123,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,161;
                          j SUBSET
                          s INTER {x | real_ge (x$k) (real_of_num 0)} [163]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SUBSET_INTER]),16,131,130,129,128,127,126,125,124,123,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,162;
                          negligible
                          (s INTER {x | real_ge (x$k) (real_of_num 0)})
                          ==> negligible j [164]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] NEGLIGIBLE_SUBSET)),16,131,130,129,128,127,126,125,124,123,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,163;
                          ~negligible j
                          ==> ~negligible
                               (s INTER
                                {x | real_ge (x$k) (real_of_num 0)}) [165]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONTRAPOS_THM]),16,131,130,129,128,127,126,125,124,123,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,164;
                          ~negligible
                           (s INTER
                            {x | real_ge (x$k) (real_of_num 0)}) [166]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~negligible(j:real^N->bool)")),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,165;
                          ~negligible
                           (s INTER
                            {x | real_le (x$k) (real_of_num 0)}) /\
                          ~negligible
                           (s INTER
                            {x | real_ge (x$k) (real_of_num 0)}) [167]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,159,166;
                          real_lt (real_of_num 0)
                          (measure
                          (s INTER {x | real_le (x$k) (real_of_num 0)})) /\
                          real_lt (real_of_num 0)
                          (measure
                          (s INTER {x | real_ge (x$k) (real_of_num 0)})) [168]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [MEASURABLE_MEASURE_POS_LT;
  MEASURABLE_INTER_HALFSPACE_LE;
  MEASURABLE_INTER_HALFSPACE_GE]),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,167;
                          real_lt (real_of_num 0)
                          (measure
                          (s INTER {x | real_ge (x$k) (real_of_num 0)}))
                          ==> real_lt (real_of_num 0)
                              (measure
                              (s INTER
                               {x | real_le (x$k) (real_of_num 0)}))
                          ==> real_le
                              (real_pow
                               (real_add
                                (root (dimindex (:N)) (measure s))
                               (root (dimindex (:N)) (measure t)))
                              (dimindex (:N)))
                              (real_add
                               (measure
                               {vector_add x y | x IN UNIONS dl /\
                                                 y IN
                                                 t INTER
                                                 {x | real_le (x$k)
                                                      (real_of_num 0)}})
                              (measure
                              {vector_add x y | x IN UNIONS dr /\
                                                y IN
                                                t INTER
                                                {x | real_ge (x$k)
                                                     (real_of_num 0)}})) [169]
                          proof
                            assume real_lt (real_of_num 0)
                                   (measure
                                   (s INTER
                                    {x | real_ge (x$k) (real_of_num 0)})) [170];
                            assume real_lt (real_of_num 0)
                                   (measure
                                   (s INTER
                                    {x | real_le (x$k) (real_of_num 0)})) [171];
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)})
                                 (d1 DELETE i) /\
                                 ~(t = {})} SUBSET
                            IMAGE
                            (\l.
                                 l INTER
                                 {x | real_ge (x$k) (real_of_num 0)})
                            (d1 DELETE i) [172]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SET_TAC []),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170;
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)})
                                 (d1 DELETE i) /\
                                 ~(t = {})} SUBSET
                            IMAGE
                            (\l.
                                 l INTER
                                 {x | real_ge (x$k) (real_of_num 0)})
                            (d1 DELETE i) /\
                            FINITE
                            (IMAGE
                             (\l.
                                  l INTER
                                  {x | real_ge (x$k) (real_of_num 0)})
                            (d1 DELETE i)) [173]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_IMAGE; FINITE_DELETE]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,172;
                            CARD
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)})
                                 (d1 DELETE i) /\
                                 ~(t = {})} <=
                            CARD
                            (IMAGE
                             (\l.
                                  l INTER
                                  {x | real_ge (x$k) (real_of_num 0)})
                            (d1 DELETE i)) [174]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_SUBSET),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,173;
                            CARD
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)})
                                 (d1 DELETE i) /\
                                 ~(t = {})} <=
                            CARD
                            (IMAGE
                             (\l.
                                  l INTER
                                  {x | real_ge (x$k) (real_of_num 0)})
                            (d1 DELETE i)) /\
                            CARD
                            (IMAGE
                             (\l.
                                  l INTER
                                  {x | real_ge (x$k) (real_of_num 0)})
                            (d1 DELETE i)) <=
                            CARD (d1 DELETE i) [175]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CARD_IMAGE_LE; FINITE_DELETE]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,174;
                            CARD
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)})
                                 (d1 DELETE i) /\
                                 ~(t = {})} <=
                            CARD (d1 DELETE i) [176]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE
     (parse_term
        "CARD {x | x IN IMAGE f s /\\ P x} <= CARD(IMAGE f s) /\\\n        CARD(IMAGE f s) <= CARD s\n        ==> CARD {x | x IN IMAGE f s /\\ P x} <= CARD s"))),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,175;
                            d1 DELETE i PSUBSET d1 /\ FINITE d1 [177]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170;
                            CARD (d1 DELETE i) < CARD d1 [178]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_PSUBSET),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,177;
                            CARD
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)})
                                 (d1 DELETE i) /\
                                 ~(t = {})} <=
                            CARD (d1 DELETE i) /\
                            CARD (d1 DELETE i) < CARD d1 [179]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,176,178;
                            ?n.
                                CARD
                                {t | t IN
                                     IMAGE
                                     (\l.
                                          l INTER
                                          {x | real_ge (x$k)
                                               (real_of_num 0)})
                                     (d1 DELETE i) /\
                                     ~(t = {})} <=
                                n /\
                                n < CARD d1 [180]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "CARD(d1 DELETE (i:real^N->bool))")),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,179;
                            CARD
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)})
                                 (d1 DELETE i) /\
                                 ~(t = {})} <
                            CARD d1 [181]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LET_TRANS),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,180;
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)})
                                 d2 /\
                                 ~(t = {})} SUBSET
                            IMAGE
                            (\l.
                                 l INTER
                                 {x | real_ge (x$k) (real_of_num 0)})
                            d2 [182]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SET_TAC []),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170;
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)})
                                 d2 /\
                                 ~(t = {})} SUBSET
                            IMAGE
                            (\l.
                                 l INTER
                                 {x | real_ge (x$k) (real_of_num 0)})
                            d2 /\
                            FINITE
                            (IMAGE
                             (\l.
                                  l INTER
                                  {x | real_ge (x$k) (real_of_num 0)})
                            d2) [183]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_IMAGE; FINITE_DELETE]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,182;
                            CARD
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)})
                                 d2 /\
                                 ~(t = {})} <=
                            CARD
                            (IMAGE
                             (\l.
                                  l INTER
                                  {x | real_ge (x$k) (real_of_num 0)})
                            d2) [184]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_SUBSET),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,183;
                            CARD
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)})
                                 d2 /\
                                 ~(t = {})} <=
                            CARD
                            (IMAGE
                             (\l.
                                  l INTER
                                  {x | real_ge (x$k) (real_of_num 0)})
                            d2) /\
                            CARD
                            (IMAGE
                             (\l.
                                  l INTER
                                  {x | real_ge (x$k) (real_of_num 0)})
                            d2) <=
                            CARD d2 [185]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CARD_IMAGE_LE; FINITE_DELETE]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,184;
                            CARD
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)})
                                 d2 /\
                                 ~(t = {})} <=
                            CARD d2 [186]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE
     (parse_term
        "CARD {x | x IN IMAGE f s /\\ P x} <= CARD(IMAGE f s) /\\\n        CARD(IMAGE f s) <= CARD s\n        ==> CARD {x | x IN IMAGE f s /\\ P x} <= CARD s"))),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,185;
                            CARD
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)})
                                 (d1 DELETE i) /\
                                 ~(t = {})} <
                            CARD d1 /\
                            CARD
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)})
                                 d2 /\
                                 ~(t = {})} <=
                            CARD d2 [187]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,181,186;
                            CARD
                            {l INTER
                             {x | real_ge (x$k) (real_of_num 0)} | l | 
                            l IN d1 DELETE i /\
                            ~(l INTER
                              {x | real_ge (x$k) (real_of_num 0)} =
                              {})} <
                            CARD d1 /\
                            CARD
                            {l INTER
                             {x | real_ge (x$k) (real_of_num 0)} | l | 
                            l IN d2 /\
                            ~(l INTER
                              {x | real_ge (x$k) (real_of_num 0)} =
                              {})} <=
                            CARD d2 [188]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [SET_RULE
     (parse_term
        "{f x |x| x IN s /\\ ~(f x = a)} =\n                                     {t | t IN IMAGE f s /\\ ~(t = a)}")]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,187;
                            CARD dr < CARD d1 /\
                            CARD
                            {l INTER
                             {x | real_ge (x$k) (real_of_num 0)} | l | 
                            l IN d2 /\
                            ~(l INTER
                              {x | real_ge (x$k) (real_of_num 0)} =
                              {})} <=
                            CARD d2 [189]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["dl"; "dr"]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,188;
                            CARD dr +
                            CARD
                            {l INTER
                             {x | real_ge (x$k) (real_of_num 0)} | l | 
                            l IN d2 /\
                            ~(l INTER
                              {x | real_ge (x$k) (real_of_num 0)} =
                              {})} <
                            CARD d1 + CARD d2 [190]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LTE_ADD2),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,189;
                            CARD dr +
                            CARD
                            {l INTER
                             {x | real_ge (x$k) (real_of_num 0)} | l | 
                            l IN d2 /\
                            ~(l INTER
                              {x | real_ge (x$k) (real_of_num 0)} =
                              {})} <
                            n [191]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "n"),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,190;
                            j INTER {x | real_ge (x$k) (real_of_num 0)} =
                            j INTER {x | real_ge (x$k) (real_of_num 0)} /\
                            j IN d1 /\
                            ~(j = i) [192]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170;
                            ?x.
                                j INTER
                                {x | real_ge (x$k) (real_of_num 0)} =
                                x INTER
                                {x | real_ge (x$k) (real_of_num 0)} /\
                                x IN d1 /\
                                ~(x = i) [193]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "j:real^N->bool")),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,192;
                            ~(j = {}) [194]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [division_of]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170;
                            ~(j = {}) /\
                            j SUBSET
                            {x | real_ge (x$k) (real_of_num 0)} [195]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,194;
                            ~(j INTER
                              {x | real_ge (x$k) (real_of_num 0)} =
                              {}) [196]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE (parse_term "~(s = {}) /\\ s SUBSET t ==> ~(s INTER t = {})"))),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,195;
                            (?x.
                                 j INTER
                                 {x | real_ge (x$k) (real_of_num 0)} =
                                 x INTER
                                 {x | real_ge (x$k) (real_of_num 0)} /\
                                 x IN d1 /\
                                 ~(x = i)) /\
                            ~(j INTER
                              {x | real_ge (x$k) (real_of_num 0)} =
                              {}) [197]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,193,196;
                            j INTER {x | real_ge (x$k) (real_of_num 0)} IN
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)})
                                 (d1 DELETE i) /\
                                 ~(t = {})} /\
                            ~(j INTER
                              {x | real_ge (x$k) (real_of_num 0)} =
                              {}) [198]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; IN_IMAGE; IN_DELETE; GSYM CONJ_ASSOC]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,197;
                            j INTER {x | real_ge (x$k) (real_of_num 0)} IN
                            {l INTER
                             {x | real_ge (x$k) (real_of_num 0)} | l | 
                            l IN d1 DELETE i /\
                            ~(l INTER
                              {x | real_ge (x$k) (real_of_num 0)} =
                              {})} /\
                            ~(j INTER
                              {x | real_ge (x$k) (real_of_num 0)} =
                              {}) [199]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [SET_RULE
     (parse_term
        "{f x |x| x IN s /\\ ~(f x = a)} =\n                                     {t | t IN IMAGE f s /\\ ~(t = a)}")]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,198;
                            j INTER {x | real_ge (x$k) (real_of_num 0)} IN
                            dr /\
                            ~(j INTER
                              {x | real_ge (x$k) (real_of_num 0)} =
                              {}) [200]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["dl"; "dr"]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,199;
                            ?x.
                                j INTER
                                {x | real_ge (x$k) (real_of_num 0)} IN
                                dr /\
                                x IN
                                j INTER
                                {x | real_ge (x$k) (real_of_num 0)} [201]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_EXISTS_AND_THM; MEMBER_NOT_EMPTY]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,200;
                            ?t x. t IN dr /\ x IN t [202]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "j INTER {x:real^N | x$k >= &0}")),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,201;
                            ?x t. t IN dr /\ x IN t [203]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SWAP_EXISTS_THM]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,202;
                            ~(UNIONS dr = {}) [204]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM MEMBER_NOT_EMPTY; IN_UNIONS]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,203;
                            t INTER {x | real_ge (x$k) (real_of_num 0)} =
                            {}
                            ==> F [205]
                            proof
                              assume t INTER
                                     {x | real_ge (x$k) (real_of_num 0)} =
                                     {} [206];
                              ~(measure
                                (s INTER
                                 {x | real_ge (x$k) (real_of_num 0)}) =
                                (real_of_num 0)) [207]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [REAL_LT_IMP_NZ]),131,130,129,128,127,126,125,124,123,122,121,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,206;
                              ~((real_of_num 0) =
                                measure
                                (s INTER
                                 {x | real_ge (x$k) (real_of_num 0)})) [208]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (RAND_CONV SYM_CONV)),131,130,129,128,127,126,125,124,123,122,121,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,206,207;
                              ~(real_mul
                                (real_div (real_of_num 0) (measure t))
                                (measure s) =
                                measure
                                (s INTER
                                 {x | real_ge (x$k) (real_of_num 0)})) [209]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_div; REAL_MUL_LZERO]),131,130,129,128,127,126,125,124,123,122,121,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,206,208;
                              real_div
                              (measure
                              (t INTER
                               {x | real_ge (x$k) (real_of_num 0)}))
                              (measure t) =
                              real_div
                              (measure
                              (s INTER
                               {x | real_ge (x$k) (real_of_num 0)}))
                              (measure s)
                              ==> F [210]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [MEASURE_EMPTY; REAL_EQ_RDIV_EQ]),131,130,129,128,127,126,125,124,123,122,121,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,206,209;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "measure (t INTER {x:real^N | x$k >= &0}) / measure t =\n                   measure (s INTER {x:real^N | x$k >= &0}) / measure s")),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,206,210;
                            ~(t INTER
                              {x | real_ge (x$k) (real_of_num 0)} =
                              {}) [211]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,205;
                            !a b.
                                closed_interval [a,b] IN d1
                                ==> ~(closed_interval [a,b] = i)
                                ==> ~(closed_interval [a,b] INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)} =
                                      {})
                                ==> closed_interval [a,b] INTER
                                    {x | real_ge (x$k) (real_of_num 0)} SUBSET
                                    UNIONS
                                    {t | t IN
                                         IMAGE
                                         (\l.
                                              l INTER
                                              {x | real_ge (x$k)
                                                   (real_of_num 0)})
                                         (d1 DELETE i) /\
                                         ~(t = {})} /\
                                    ~(closed_interval [a,b] INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)} =
                                      {}) /\
                                    (?a' b'.
                                         closed_interval [a,b] INTER
                                         {x | real_ge (x$k)
                                              (real_of_num 0)} =
                                         closed_interval [a',b']) [212]
                            proof
                              let a b be real^N;
                              ~(closed_interval [a,b] INTER
                                {x | real_ge (x$k) (real_of_num 0)} =
                                {})
                              ==> ~(closed_interval [a,b] = i)
                              ==> closed_interval [a,b] IN d1
                              ==> closed_interval [a,b] INTER
                                  {x | real_ge (x$k) (real_of_num 0)} SUBSET
                                  UNIONS
                                  {t | t IN
                                       IMAGE
                                       (\l.
                                            l INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)})
                                       (d1 DELETE i) /\
                                       ~(t = {})} /\
                                  ~(closed_interval [a,b] INTER
                                    {x | real_ge (x$k) (real_of_num 0)} =
                                    {}) /\
                                  (?a' b'.
                                       closed_interval [a,b] INTER
                                       {x | real_ge (x$k)
                                            (real_of_num 0)} =
                                       closed_interval [a',b']) [213]
                              proof
                                assume ~(closed_interval [a,b] INTER
                                         {x | real_ge (x$k)
                                              (real_of_num 0)} =
                                         {}) [214];
                                assume ~(closed_interval [a,b] = i) [215];
                                assume closed_interval [a,b] IN d1 [216];
                                closed_interval [a,b] INTER
                                {x | real_ge (x$k) (real_of_num 0)} IN
                                {t | t IN
                                     IMAGE
                                     (\l.
                                          l INTER
                                          {x | real_ge (x$k)
                                               (real_of_num 0)})
                                     (d1 DELETE i) /\
                                     ~(t = {})} [217]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,216,215,214;
                                closed_interval [a,b] INTER
                                {x | real_ge (x$k) (real_of_num 0)} SUBSET
                                UNIONS
                                {t | t IN
                                     IMAGE
                                     (\l.
                                          l INTER
                                          {x | real_ge (x$k)
                                               (real_of_num 0)})
                                     (d1 DELETE i) /\
                                     ~(t = {})} [218]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (SET_RULE (parse_term "x IN s ==> x SUBSET UNIONS s"))),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,216,215,214,217;
                                (?a' b'.
                                    closed_interval
                                    [(lambda i.
                                          if i = k
                                          then real_max (a$k)
                                               (real_of_num 0)
                                          else a$i),
                                     b] =
                                    closed_interval [a',b']) [219]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,216,215,214;
                                (?a' b'.
                                    closed_interval [a,b] INTER
                                    {x | real_ge (x$k) (real_of_num 0)} =
                                    closed_interval [a',b']) [220]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [INTERVAL_SPLIT]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,216,215,214,219;
                                closed_interval [a,b] INTER
                                {x | real_ge (x$k) (real_of_num 0)} SUBSET
                                UNIONS
                                {t | t IN
                                     IMAGE
                                     (\l.
                                          l INTER
                                          {x | real_ge (x$k)
                                               (real_of_num 0)})
                                     (d1 DELETE i) /\
                                     ~(t = {})} /\
                                (?a' b'.
                                     closed_interval [a,b] INTER
                                     {x | real_ge (x$k) (real_of_num 0)} =
                                     closed_interval [a',b']) [221]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,216,215,214,218,220;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,216,215,214,221;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT DISCH_TAC),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,213;
                            !x.
                                x IN d1
                                ==> ~(x = i)
                                ==> ~(x INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)} =
                                      {})
                                ==> x INTER
                                    {x | real_ge (x$k) (real_of_num 0)} SUBSET
                                    UNIONS
                                    {t | t IN
                                         IMAGE
                                         (\l.
                                              l INTER
                                              {x | real_ge (x$k)
                                                   (real_of_num 0)})
                                         (d1 DELETE i) /\
                                         ~(t = {})} /\
                                    ~(x INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)} =
                                      {}) /\
                                    (?a b.
                                         x INTER
                                         {x | real_ge (x$k)
                                              (real_of_num 0)} =
                                         closed_interval [a,b]) [222]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM (fun th -> GEN_REWRITE_TAC I [MATCH_MP FORALL_IN_DIVISION th])),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,212;
                            !x x'.
                                ~(x INTER
                                  {x | real_ge (x$k) (real_of_num 0)} =
                                  x' INTER
                                  {x | real_ge (x$k) (real_of_num 0)})
                                ==> ~(x' INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)} =
                                      {})
                                ==> ~(x' = i)
                                ==> x' IN d1
                                ==> ~(x INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)} =
                                      {})
                                ==> ~(x = i)
                                ==> x IN d1
                                ==> interior
                                    (x INTER
                                     {x | real_ge (x$k) (real_of_num 0)}) INTER
                                    interior
                                    (x' INTER
                                     {x | real_ge (x$k) (real_of_num 0)}) =
                                    {} [223]
                            proof
                              let x x' be real^N->bool;
                              assume ~(x INTER
                                       {x | real_ge (x$k)
                                            (real_of_num 0)} =
                                       x' INTER
                                       {x | real_ge (x$k)
                                            (real_of_num 0)}) [224];
                              assume ~(x' INTER
                                       {x | real_ge (x$k)
                                            (real_of_num 0)} =
                                       {}) [225];
                              assume ~(x' = i) [226];
                              assume x' IN d1 [227];
                              assume ~(x INTER
                                       {x | real_ge (x$k)
                                            (real_of_num 0)} =
                                       {}) [228];
                              assume ~(x = i) [229];
                              assume x IN d1 [230];
                              interior x INTER interior x' = {} [231]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [division_of]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,230,229,228,227,226,225,224;
                              interior x INTER interior x' = {} /\
                              interior
                              (x INTER
                               {x | real_ge (x$k) (real_of_num 0)}) SUBSET
                              interior x /\
                              interior
                              (x' INTER
                               {x | real_ge (x$k) (real_of_num 0)}) SUBSET
                              interior x' [232]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [SUBSET_INTERIOR; INTER_SUBSET]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,230,229,228,227,226,225,224,231;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE
     (parse_term
        "interior(s) INTER interior(s') = {} /\\\n          interior(s INTER t) SUBSET interior s /\\\n          interior(s' INTER t) SUBSET interior s'\n          ==> interior(s INTER t) INTER interior(s' INTER t) = {}"))),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,230,229,228,227,226,225,224,232;
                            !x.
                                x IN d1 /\ ~(x = i)
                                ==> ~(x INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)} =
                                      {})
                                ==> (!x'.
                                         x' IN d1 /\ ~(x' = i)
                                         ==> ~(x' INTER
                                               {x | real_ge (x$k)
                                                    (real_of_num 0)} =
                                               {})
                                         ==> ~(x INTER
                                               {x | real_ge (x$k)
                                                    (real_of_num 0)} =
                                               x' INTER
                                               {x | real_ge (x$k)
                                                    (real_of_num 0)})
                                         ==> interior
                                             (x INTER
                                              {x | real_ge (x$k)
                                                   (real_of_num 0)}) INTER
                                             interior
                                             (x' INTER
                                              {x | real_ge (x$k)
                                                   (real_of_num 0)}) =
                                             {}) [233]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,223;
                            (!x.
                                 x IN d1
                                 ==> ~(x = i)
                                 ==> ~(x INTER
                                       {x | real_ge (x$k)
                                            (real_of_num 0)} =
                                       {})
                                 ==> x INTER
                                     {x | real_ge (x$k) (real_of_num 0)} SUBSET
                                     UNIONS
                                     {t | t IN
                                          IMAGE
                                          (\l.
                                               l INTER
                                               {x | real_ge (x$k)
                                                    (real_of_num 0)})
                                          (d1 DELETE i) /\
                                          ~(t = {})} /\
                                     ~(x INTER
                                       {x | real_ge (x$k)
                                            (real_of_num 0)} =
                                       {}) /\
                                     (?a b.
                                          x INTER
                                          {x | real_ge (x$k)
                                               (real_of_num 0)} =
                                          closed_interval [a,b])) /\
                            (!x.
                                 x IN d1 /\ ~(x = i)
                                 ==> ~(x INTER
                                       {x | real_ge (x$k)
                                            (real_of_num 0)} =
                                       {})
                                 ==> (!x'.
                                          x' IN d1 /\ ~(x' = i)
                                          ==> ~(x' INTER
                                                {x | real_ge (x$k)
                                                     (real_of_num 0)} =
                                                {})
                                          ==> ~(x INTER
                                                {x | real_ge (x$k)
                                                     (real_of_num 0)} =
                                                x' INTER
                                                {x | real_ge (x$k)
                                                     (real_of_num 0)})
                                          ==> interior
                                              (x INTER
                                               {x | real_ge (x$k)
                                                    (real_of_num 0)}) INTER
                                              interior
                                              (x' INTER
                                               {x | real_ge (x$k)
                                                    (real_of_num 0)}) =
                                              {})) [234]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,222,233;
                            (!x.
                                 x IN d1
                                 ==> ~(x = i)
                                 ==> ~(x INTER
                                       {x | real_ge (x$k)
                                            (real_of_num 0)} =
                                       {})
                                 ==> x INTER
                                     {x | real_ge (x$k) (real_of_num 0)} SUBSET
                                     UNIONS
                                     {t | t IN
                                          IMAGE
                                          (\l.
                                               l INTER
                                               {x | real_ge (x$k)
                                                    (real_of_num 0)})
                                          (d1 DELETE i) /\
                                          ~(t = {})} /\
                                     ~(x INTER
                                       {x | real_ge (x$k)
                                            (real_of_num 0)} =
                                       {}) /\
                                     (?a b.
                                          x INTER
                                          {x | real_ge (x$k)
                                               (real_of_num 0)} =
                                          closed_interval [a,b])) /\
                            (!k1 k2.
                                 k1 IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)})
                                 (d1 DELETE i)
                                 ==> ~(k1 = {})
                                 ==> k2 IN
                                     IMAGE
                                     (\l.
                                          l INTER
                                          {x | real_ge (x$k)
                                               (real_of_num 0)})
                                     (d1 DELETE i)
                                 ==> ~(k2 = {})
                                 ==> ~(k1 = k2)
                                 ==> interior k1 INTER interior k2 = {}) [235]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE; IN_DELETE]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,234;
                            (!k'.
                                 k' IN
                                 {t | t IN
                                      IMAGE
                                      (\l.
                                           l INTER
                                           {x | real_ge (x$k)
                                                (real_of_num 0)})
                                      (d1 DELETE i) /\
                                      ~(t = {})}
                                 ==> k' SUBSET
                                     UNIONS
                                     {t | t IN
                                          IMAGE
                                          (\l.
                                               l INTER
                                               {x | real_ge (x$k)
                                                    (real_of_num 0)})
                                          (d1 DELETE i) /\
                                          ~(t = {})} /\
                                     ~(k' = {}) /\
                                     (?a b. k' = closed_interval [a,b])) /\
                            (!k1 k2.
                                 k1 IN
                                 {t | t IN
                                      IMAGE
                                      (\l.
                                           l INTER
                                           {x | real_ge (x$k)
                                                (real_of_num 0)})
                                      (d1 DELETE i) /\
                                      ~(t = {})} /\
                                 k2 IN
                                 {t | t IN
                                      IMAGE
                                      (\l.
                                           l INTER
                                           {x | real_ge (x$k)
                                                (real_of_num 0)})
                                      (d1 DELETE i) /\
                                      ~(t = {})} /\
                                 ~(k1 = k2)
                                 ==> interior k1 INTER interior k2 = {}) [236]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; IMP_CONJ; FORALL_IN_IMAGE; IN_DELETE]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,235;
                            FINITE
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)})
                                 (d1 DELETE i) /\
                                 ~(t = {})} /\
                            (!k'.
                                 k' IN
                                 {t | t IN
                                      IMAGE
                                      (\l.
                                           l INTER
                                           {x | real_ge (x$k)
                                                (real_of_num 0)})
                                      (d1 DELETE i) /\
                                      ~(t = {})}
                                 ==> k' SUBSET
                                     UNIONS
                                     {t | t IN
                                          IMAGE
                                          (\l.
                                               l INTER
                                               {x | real_ge (x$k)
                                                    (real_of_num 0)})
                                          (d1 DELETE i) /\
                                          ~(t = {})} /\
                                     ~(k' = {}) /\
                                     (?a b. k' = closed_interval [a,b])) /\
                            (!k1 k2.
                                 k1 IN
                                 {t | t IN
                                      IMAGE
                                      (\l.
                                           l INTER
                                           {x | real_ge (x$k)
                                                (real_of_num 0)})
                                      (d1 DELETE i) /\
                                      ~(t = {})} /\
                                 k2 IN
                                 {t | t IN
                                      IMAGE
                                      (\l.
                                           l INTER
                                           {x | real_ge (x$k)
                                                (real_of_num 0)})
                                      (d1 DELETE i) /\
                                      ~(t = {})} /\
                                 ~(k1 = k2)
                                 ==> interior k1 INTER interior k2 = {}) [237]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_RESTRICT; FINITE_IMAGE; FINITE_DELETE]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,236;
                            FINITE
                            {l INTER
                             {x | real_ge (x$k) (real_of_num 0)} | l | 
                            l IN d1 DELETE i /\
                            ~(l INTER
                              {x | real_ge (x$k) (real_of_num 0)} =
                              {})} /\
                            (!k'.
                                 k' IN
                                 {l INTER
                                  {x | real_ge (x$k) (real_of_num 0)} | l | 
                                 l IN d1 DELETE i /\
                                 ~(l INTER
                                   {x | real_ge (x$k) (real_of_num 0)} =
                                   {})}
                                 ==> k' SUBSET
                                     UNIONS
                                     {l INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)} | l | 
                                     l IN d1 DELETE i /\
                                     ~(l INTER
                                       {x | real_ge (x$k)
                                            (real_of_num 0)} =
                                       {})} /\
                                     ~(k' = {}) /\
                                     (?a b. k' = closed_interval [a,b])) /\
                            (!k1 k2.
                                 k1 IN
                                 {l INTER
                                  {x | real_ge (x$k) (real_of_num 0)} | l | 
                                 l IN d1 DELETE i /\
                                 ~(l INTER
                                   {x | real_ge (x$k) (real_of_num 0)} =
                                   {})} /\
                                 k2 IN
                                 {l INTER
                                  {x | real_ge (x$k) (real_of_num 0)} | l | 
                                 l IN d1 DELETE i /\
                                 ~(l INTER
                                   {x | real_ge (x$k) (real_of_num 0)} =
                                   {})} /\
                                 ~(k1 = k2)
                                 ==> interior k1 INTER interior k2 = {}) [238]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [SET_RULE
     (parse_term
        "{f x |x| x IN s /\\ ~(f x = a)} =\n                                     {t | t IN IMAGE f s /\\ ~(t = a)}")]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,237;
                            FINITE dr /\
                            (!k.
                                 k IN dr
                                 ==> k SUBSET UNIONS dr /\
                                     ~(k = {}) /\
                                     (?a b. k = closed_interval [a,b])) /\
                            (!k1 k2.
                                 k1 IN dr /\ k2 IN dr /\ ~(k1 = k2)
                                 ==> interior k1 INTER interior k2 = {}) [239]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["dl"; "dr"]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,238;
                            dr division_of UNIONS dr [240]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [division_of]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,239;
                            !a b.
                                closed_interval [a,b] IN d2
                                ==> ~(closed_interval [a,b] INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)} =
                                      {})
                                ==> closed_interval [a,b] INTER
                                    {x | real_ge (x$k) (real_of_num 0)} SUBSET
                                    t INTER
                                    {x | real_ge (x$k) (real_of_num 0)} /\
                                    ~(closed_interval [a,b] INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)} =
                                      {}) /\
                                    (?a' b'.
                                         closed_interval [a,b] INTER
                                         {x | real_ge (x$k)
                                              (real_of_num 0)} =
                                         closed_interval [a',b']) [241]
                            proof
                              let a b be real^N;
                              ~(closed_interval [a,b] INTER
                                {x | real_ge (x$k) (real_of_num 0)} =
                                {})
                              ==> closed_interval [a,b] IN d2
                              ==> closed_interval [a,b] INTER
                                  {x | real_ge (x$k) (real_of_num 0)} SUBSET
                                  t INTER
                                  {x | real_ge (x$k) (real_of_num 0)} /\
                                  ~(closed_interval [a,b] INTER
                                    {x | real_ge (x$k) (real_of_num 0)} =
                                    {}) /\
                                  (?a' b'.
                                       closed_interval [a,b] INTER
                                       {x | real_ge (x$k)
                                            (real_of_num 0)} =
                                       closed_interval [a',b']) [242]
                              proof
                                assume ~(closed_interval [a,b] INTER
                                         {x | real_ge (x$k)
                                              (real_of_num 0)} =
                                         {}) [243];
                                assume closed_interval [a,b] IN d2 [244];
                                ~(closed_interval [a,b] INTER
                                  {x | real_ge (x$k) (real_of_num 0)} =
                                  {})
                                ==> closed_interval [a,b] IN d2
                                ==> real_lt (real_of_num 0)
                                    (measure
                                    (s INTER
                                     {x | real_ge (x$k) (real_of_num 0)}))
                                ==> real_lt (real_of_num 0)
                                    (measure
                                    (s INTER
                                     {x | real_le (x$k) (real_of_num 0)}))
                                ==> {l INTER
                                     {x | real_ge (x$k) (real_of_num 0)} | l | 
                                    l IN d1 DELETE i /\
                                    ~(l INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)} =
                                      {})} =
                                    dr
                                ==> {l INTER
                                     {x | real_le (x$k) (real_of_num 0)} | l | 
                                    l IN d1 DELETE j /\
                                    ~(l INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)} =
                                      {})} =
                                    dl
                                ==> FINITE d2
                                ==> FINITE d1
                                ==> real_lt (real_of_num 0) (measure t)
                                ==> real_lt (real_of_num 0) (measure s)
                                ==> measurable
                                    {vector_add x y | x IN s /\ y IN t}
                                ==> measurable t
                                ==> measurable s
                                ==> FINITE d2 /\
                                    (!k.
                                         k IN d2
                                         ==> k SUBSET t /\
                                             ~(k = {}) /\
                                             (?a b.
                                                  k =
                                                  closed_interval [a,b])) /\
                                    (!k1 k2.
                                         k1 IN d2 /\
                                         k2 IN d2 /\
                                         ~(k1 = k2)
                                         ==> interior k1 INTER
                                             interior k2 =
                                             {}) /\
                                    UNIONS d2 = t
                                ==> FINITE d1 /\
                                    (!k.
                                         k IN d1
                                         ==> k SUBSET s /\
                                             ~(k = {}) /\
                                             (?a b.
                                                  k =
                                                  closed_interval [a,b])) /\
                                    (!k1 k2.
                                         k1 IN d1 /\
                                         k2 IN d1 /\
                                         ~(k1 = k2)
                                         ==> interior k1 INTER
                                             interior k2 =
                                             {}) /\
                                    UNIONS d1 = s
                                ==> closed_interval [a,b] SUBSET t [245]
                                proof
                                  assume ~(closed_interval [a,b] INTER
                                           {x | real_ge (x$k)
                                                (real_of_num 0)} =
                                           {}) [246];
                                  assume closed_interval [a,b] IN d2 [247];
                                  assume real_lt (real_of_num 0)
                                         (measure
                                         (s INTER
                                          {x | real_ge (x$k)
                                               (real_of_num 0)})) [248];
                                  assume real_lt (real_of_num 0)
                                         (measure
                                         (s INTER
                                          {x | real_le (x$k)
                                               (real_of_num 0)})) [249];
                                  assume {l INTER
                                          {x | real_ge (x$k)
                                               (real_of_num 0)} | l | 
                                         l IN d1 DELETE i /\
                                         ~(l INTER
                                           {x | real_ge (x$k)
                                                (real_of_num 0)} =
                                           {})} =
                                         dr [250];
                                  assume {l INTER
                                          {x | real_le (x$k)
                                               (real_of_num 0)} | l | 
                                         l IN d1 DELETE j /\
                                         ~(l INTER
                                           {x | real_le (x$k)
                                                (real_of_num 0)} =
                                           {})} =
                                         dl [251];
                                  assume FINITE d2 [252];
                                  assume FINITE d1 [253];
                                  assume real_lt (real_of_num 0)
                                         (measure t) [254];
                                  assume real_lt (real_of_num 0)
                                         (measure s) [255];
                                  assume measurable
                                         {vector_add x y | x IN s /\
                                                           y IN t} [256];
                                  assume measurable t [257];
                                  assume measurable s [258];
                                  assume FINITE d2 /\
                                         (!k.
                                              k IN d2
                                              ==> k SUBSET t /\
                                                  ~(k = {}) /\
                                                  (?a b.
                                                       k =
                                                       closed_interval
                                                       [a,b])) /\
                                         (!k1 k2.
                                              k1 IN d2 /\
                                              k2 IN d2 /\
                                              ~(k1 = k2)
                                              ==> interior k1 INTER
                                                  interior k2 =
                                                  {}) /\
                                         UNIONS d2 = t [259];
                                  assume FINITE d1 /\
                                         (!k.
                                              k IN d1
                                              ==> k SUBSET s /\
                                                  ~(k = {}) /\
                                                  (?a b.
                                                       k =
                                                       closed_interval
                                                       [a,b])) /\
                                         (!k1 k2.
                                              k1 IN d1 /\
                                              k2 IN d1 /\
                                              ~(k1 = k2)
                                              ==> interior k1 INTER
                                                  interior k2 =
                                                  {}) /\
                                         UNIONS d1 = s [260];
                                qed
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,260,259,258,257,256,255,254,253,252,251,250,249,248,247,246;
                                closed_interval [a,b] SUBSET t [261]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [division_of])),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,244,243,245;
                                closed_interval [a,b] INTER
                                {x | real_ge (x$k) (real_of_num 0)} SUBSET
                                t INTER
                                {x | real_ge (x$k) (real_of_num 0)} [262]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE (parse_term "s SUBSET t ==> s INTER u SUBSET t INTER u"))),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,244,243,261;
                                (?a' b'.
                                    closed_interval
                                    [(lambda i.
                                          if i = k
                                          then real_max (a$k)
                                               (real_of_num 0)
                                          else a$i),
                                     b] =
                                    closed_interval [a',b']) [263]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,244,243;
                                (?a' b'.
                                    closed_interval [a,b] INTER
                                    {x | real_ge (x$k) (real_of_num 0)} =
                                    closed_interval [a',b']) [264]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [INTERVAL_SPLIT]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,244,243,263;
                                closed_interval [a,b] INTER
                                {x | real_ge (x$k) (real_of_num 0)} SUBSET
                                t INTER
                                {x | real_ge (x$k) (real_of_num 0)} /\
                                (?a' b'.
                                     closed_interval [a,b] INTER
                                     {x | real_ge (x$k) (real_of_num 0)} =
                                     closed_interval [a',b']) [265]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,244,243,262,264;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,244,243,265;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT DISCH_TAC),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,242;
                            !x.
                                x IN d2
                                ==> ~(x INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)} =
                                      {})
                                ==> x INTER
                                    {x | real_ge (x$k) (real_of_num 0)} SUBSET
                                    t INTER
                                    {x | real_ge (x$k) (real_of_num 0)} /\
                                    ~(x INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)} =
                                      {}) /\
                                    (?a b.
                                         x INTER
                                         {x | real_ge (x$k)
                                              (real_of_num 0)} =
                                         closed_interval [a,b]) [266]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM (fun th -> GEN_REWRITE_TAC I [MATCH_MP FORALL_IN_DIVISION th])),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,241;
                            !x x'.
                                ~(x INTER
                                  {x | real_ge (x$k) (real_of_num 0)} =
                                  x' INTER
                                  {x | real_ge (x$k) (real_of_num 0)})
                                ==> ~(x' INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)} =
                                      {})
                                ==> x' IN d2
                                ==> ~(x INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)} =
                                      {})
                                ==> x IN d2
                                ==> interior
                                    (x INTER
                                     {x | real_ge (x$k) (real_of_num 0)}) INTER
                                    interior
                                    (x' INTER
                                     {x | real_ge (x$k) (real_of_num 0)}) =
                                    {} [267]
                            proof
                              let x x' be real^N->bool;
                              assume ~(x INTER
                                       {x | real_ge (x$k)
                                            (real_of_num 0)} =
                                       x' INTER
                                       {x | real_ge (x$k)
                                            (real_of_num 0)}) [268];
                              assume ~(x' INTER
                                       {x | real_ge (x$k)
                                            (real_of_num 0)} =
                                       {}) [269];
                              assume x' IN d2 [270];
                              assume ~(x INTER
                                       {x | real_ge (x$k)
                                            (real_of_num 0)} =
                                       {}) [271];
                              assume x IN d2 [272];
                              interior x INTER interior x' = {} [273]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [division_of]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,272,271,270,269,268;
                              interior x INTER interior x' = {} /\
                              interior
                              (x INTER
                               {x | real_ge (x$k) (real_of_num 0)}) SUBSET
                              interior x /\
                              interior
                              (x' INTER
                               {x | real_ge (x$k) (real_of_num 0)}) SUBSET
                              interior x' [274]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [SUBSET_INTERIOR; INTER_SUBSET]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,272,271,270,269,268,273;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE
     (parse_term
        "interior(s) INTER interior(s') = {} /\\\n          interior(s INTER t) SUBSET interior s /\\\n          interior(s' INTER t) SUBSET interior s'\n          ==> interior(s INTER t) INTER interior(s' INTER t) = {}"))),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,272,271,270,269,268,274;
                            !x.
                                x IN d2
                                ==> ~(x INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)} =
                                      {})
                                ==> (!x'.
                                         x' IN d2
                                         ==> ~(x' INTER
                                               {x | real_ge (x$k)
                                                    (real_of_num 0)} =
                                               {})
                                         ==> ~(x INTER
                                               {x | real_ge (x$k)
                                                    (real_of_num 0)} =
                                               x' INTER
                                               {x | real_ge (x$k)
                                                    (real_of_num 0)})
                                         ==> interior
                                             (x INTER
                                              {x | real_ge (x$k)
                                                   (real_of_num 0)}) INTER
                                             interior
                                             (x' INTER
                                              {x | real_ge (x$k)
                                                   (real_of_num 0)}) =
                                             {}) [275]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,267;
                            UNIONS d2 = t [276]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [division_of]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170;
                            (INTER) (UNIONS d2) = (INTER) t [277]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,276;
                            UNIONS d2 INTER
                            {x | real_ge (x$k) (real_of_num 0)} =
                            t INTER {x | real_ge (x$k) (real_of_num 0)} [278]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_THM_TAC),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,277;
                            UNIONS
                            (IMAGE
                             (\l.
                                  l INTER
                                  {x | real_ge (x$k) (real_of_num 0)})
                            d2) =
                            t INTER {x | real_ge (x$k) (real_of_num 0)} [279]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM SIMPLE_IMAGE; GSYM INTER_UNIONS]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,278;
                            UNIONS
                            ({} INSERT
                             IMAGE
                             (\l.
                                  l INTER
                                  {x | real_ge (x$k) (real_of_num 0)})
                             d2) =
                            t INTER {x | real_ge (x$k) (real_of_num 0)} [280]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [UNIONS_INSERT; UNION_EMPTY]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,279;
                            UNIONS
                            ({} INSERT
                             (IMAGE
                              (\l.
                                   l INTER
                                   {x | real_ge (x$k) (real_of_num 0)})
                              d2 DELETE
                              {})) =
                            t INTER {x | real_ge (x$k) (real_of_num 0)} [281]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SET_RULE (parse_term "x INSERT (s DELETE x) = x INSERT s")]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,280;
                            {} UNION
                            UNIONS
                            (IMAGE
                             (\l.
                                  l INTER
                                  {x | real_ge (x$k) (real_of_num 0)})
                             d2 DELETE
                             {}) =
                            t INTER {x | real_ge (x$k) (real_of_num 0)} [282]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM UNIONS_INSERT]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,281;
                            UNIONS
                            (IMAGE
                             (\l.
                                  l INTER
                                  {x | real_ge (x$k) (real_of_num 0)})
                             d2 DELETE
                             {}) =
                            t INTER {x | real_ge (x$k) (real_of_num 0)} [283]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [SET_RULE (parse_term "s = {} UNION s")]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,282;
                            UNIONS
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)})
                                 d2 /\
                                 ~(t = {})} =
                            t INTER {x | real_ge (x$k) (real_of_num 0)} [284]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SET_RULE (parse_term "{x | x IN s /\\ ~(x = a)} = s DELETE a")]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,283;
                            (!x.
                                 x IN d2
                                 ==> ~(x INTER
                                       {x | real_ge (x$k)
                                            (real_of_num 0)} =
                                       {})
                                 ==> x INTER
                                     {x | real_ge (x$k) (real_of_num 0)} SUBSET
                                     t INTER
                                     {x | real_ge (x$k) (real_of_num 0)} /\
                                     ~(x INTER
                                       {x | real_ge (x$k)
                                            (real_of_num 0)} =
                                       {}) /\
                                     (?a b.
                                          x INTER
                                          {x | real_ge (x$k)
                                               (real_of_num 0)} =
                                          closed_interval [a,b])) /\
                            (!x.
                                 x IN d2
                                 ==> ~(x INTER
                                       {x | real_ge (x$k)
                                            (real_of_num 0)} =
                                       {})
                                 ==> (!x'.
                                          x' IN d2
                                          ==> ~(x' INTER
                                                {x | real_ge (x$k)
                                                     (real_of_num 0)} =
                                                {})
                                          ==> ~(x INTER
                                                {x | real_ge (x$k)
                                                     (real_of_num 0)} =
                                                x' INTER
                                                {x | real_ge (x$k)
                                                     (real_of_num 0)})
                                          ==> interior
                                              (x INTER
                                               {x | real_ge (x$k)
                                                    (real_of_num 0)}) INTER
                                              interior
                                              (x' INTER
                                               {x | real_ge (x$k)
                                                    (real_of_num 0)}) =
                                              {})) /\
                            UNIONS
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)})
                                 d2 /\
                                 ~(t = {})} =
                            t INTER {x | real_ge (x$k) (real_of_num 0)} [285]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,266,275,284;
                            (!x.
                                 x IN d2
                                 ==> ~(x INTER
                                       {x | real_ge (x$k)
                                            (real_of_num 0)} =
                                       {})
                                 ==> x INTER
                                     {x | real_ge (x$k) (real_of_num 0)} SUBSET
                                     t INTER
                                     {x | real_ge (x$k) (real_of_num 0)} /\
                                     ~(x INTER
                                       {x | real_ge (x$k)
                                            (real_of_num 0)} =
                                       {}) /\
                                     (?a b.
                                          x INTER
                                          {x | real_ge (x$k)
                                               (real_of_num 0)} =
                                          closed_interval [a,b])) /\
                            (!k1 k2.
                                 k1 IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)})
                                 d2
                                 ==> ~(k1 = {})
                                 ==> k2 IN
                                     IMAGE
                                     (\l.
                                          l INTER
                                          {x | real_ge (x$k)
                                               (real_of_num 0)})
                                     d2
                                 ==> ~(k2 = {})
                                 ==> ~(k1 = k2)
                                 ==> interior k1 INTER interior k2 = {}) /\
                            UNIONS
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)})
                                 d2 /\
                                 ~(t = {})} =
                            t INTER {x | real_ge (x$k) (real_of_num 0)} [286]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE; IN_DELETE]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,285;
                            (!k'.
                                 k' IN
                                 {t | t IN
                                      IMAGE
                                      (\l.
                                           l INTER
                                           {x | real_ge (x$k)
                                                (real_of_num 0)})
                                      d2 /\
                                      ~(t = {})}
                                 ==> k' SUBSET
                                     t INTER
                                     {x | real_ge (x$k) (real_of_num 0)} /\
                                     ~(k' = {}) /\
                                     (?a b. k' = closed_interval [a,b])) /\
                            (!k1 k2.
                                 k1 IN
                                 {t | t IN
                                      IMAGE
                                      (\l.
                                           l INTER
                                           {x | real_ge (x$k)
                                                (real_of_num 0)})
                                      d2 /\
                                      ~(t = {})} /\
                                 k2 IN
                                 {t | t IN
                                      IMAGE
                                      (\l.
                                           l INTER
                                           {x | real_ge (x$k)
                                                (real_of_num 0)})
                                      d2 /\
                                      ~(t = {})} /\
                                 ~(k1 = k2)
                                 ==> interior k1 INTER interior k2 = {}) /\
                            UNIONS
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)})
                                 d2 /\
                                 ~(t = {})} =
                            t INTER {x | real_ge (x$k) (real_of_num 0)} [287]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; IMP_CONJ; FORALL_IN_IMAGE; IN_DELETE]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,286;
                            FINITE
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)})
                                 d2 /\
                                 ~(t = {})} /\
                            (!k'.
                                 k' IN
                                 {t | t IN
                                      IMAGE
                                      (\l.
                                           l INTER
                                           {x | real_ge (x$k)
                                                (real_of_num 0)})
                                      d2 /\
                                      ~(t = {})}
                                 ==> k' SUBSET
                                     t INTER
                                     {x | real_ge (x$k) (real_of_num 0)} /\
                                     ~(k' = {}) /\
                                     (?a b. k' = closed_interval [a,b])) /\
                            (!k1 k2.
                                 k1 IN
                                 {t | t IN
                                      IMAGE
                                      (\l.
                                           l INTER
                                           {x | real_ge (x$k)
                                                (real_of_num 0)})
                                      d2 /\
                                      ~(t = {})} /\
                                 k2 IN
                                 {t | t IN
                                      IMAGE
                                      (\l.
                                           l INTER
                                           {x | real_ge (x$k)
                                                (real_of_num 0)})
                                      d2 /\
                                      ~(t = {})} /\
                                 ~(k1 = k2)
                                 ==> interior k1 INTER interior k2 = {}) /\
                            UNIONS
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)})
                                 d2 /\
                                 ~(t = {})} =
                            t INTER {x | real_ge (x$k) (real_of_num 0)} [288]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_RESTRICT; FINITE_IMAGE; FINITE_DELETE]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,287;
                            FINITE
                            {l INTER
                             {x | real_ge (x$k) (real_of_num 0)} | l | 
                            l IN d2 /\
                            ~(l INTER
                              {x | real_ge (x$k) (real_of_num 0)} =
                              {})} /\
                            (!k'.
                                 k' IN
                                 {l INTER
                                  {x | real_ge (x$k) (real_of_num 0)} | l | 
                                 l IN d2 /\
                                 ~(l INTER
                                   {x | real_ge (x$k) (real_of_num 0)} =
                                   {})}
                                 ==> k' SUBSET
                                     t INTER
                                     {x | real_ge (x$k) (real_of_num 0)} /\
                                     ~(k' = {}) /\
                                     (?a b. k' = closed_interval [a,b])) /\
                            (!k1 k2.
                                 k1 IN
                                 {l INTER
                                  {x | real_ge (x$k) (real_of_num 0)} | l | 
                                 l IN d2 /\
                                 ~(l INTER
                                   {x | real_ge (x$k) (real_of_num 0)} =
                                   {})} /\
                                 k2 IN
                                 {l INTER
                                  {x | real_ge (x$k) (real_of_num 0)} | l | 
                                 l IN d2 /\
                                 ~(l INTER
                                   {x | real_ge (x$k) (real_of_num 0)} =
                                   {})} /\
                                 ~(k1 = k2)
                                 ==> interior k1 INTER interior k2 = {}) /\
                            UNIONS
                            {l INTER
                             {x | real_ge (x$k) (real_of_num 0)} | l | 
                            l IN d2 /\
                            ~(l INTER
                              {x | real_ge (x$k) (real_of_num 0)} =
                              {})} =
                            t INTER {x | real_ge (x$k) (real_of_num 0)} [289]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [SET_RULE
     (parse_term
        "{f x |x| x IN s /\\ ~(f x = a)} =\n                                     {t | t IN IMAGE f s /\\ ~(t = a)}")]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,288;
                            {l INTER
                             {x | real_ge (x$k) (real_of_num 0)} | l | 
                            l IN d2 /\
                            ~(l INTER
                              {x | real_ge (x$k) (real_of_num 0)} =
                              {})} division_of
                            t INTER {x | real_ge (x$k) (real_of_num 0)} [290]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [division_of]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,289;
                            CARD dr +
                            CARD
                            {l INTER
                             {x | real_ge (x$k) (real_of_num 0)} | l | 
                            l IN d2 /\
                            ~(l INTER
                              {x | real_ge (x$k) (real_of_num 0)} =
                              {})} <
                            n /\
                            ~(UNIONS dr = {}) /\
                            ~(t INTER
                              {x | real_ge (x$k) (real_of_num 0)} =
                              {}) /\
                            dr division_of UNIONS dr /\
                            {l INTER
                             {x | real_ge (x$k) (real_of_num 0)} | l | 
                            l IN d2 /\
                            ~(l INTER
                              {x | real_ge (x$k) (real_of_num 0)} =
                              {})} division_of
                            t INTER {x | real_ge (x$k) (real_of_num 0)} [291]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 5 (REPEAT CONJ_TAC),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,191,204,211,240,290;
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)})
                                 (d1 DELETE j) /\
                                 ~(t = {})} SUBSET
                            IMAGE
                            (\l.
                                 l INTER
                                 {x | real_le (x$k) (real_of_num 0)})
                            (d1 DELETE j) [292]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SET_TAC []),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170;
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)})
                                 (d1 DELETE j) /\
                                 ~(t = {})} SUBSET
                            IMAGE
                            (\l.
                                 l INTER
                                 {x | real_le (x$k) (real_of_num 0)})
                            (d1 DELETE j) /\
                            FINITE
                            (IMAGE
                             (\l.
                                  l INTER
                                  {x | real_le (x$k) (real_of_num 0)})
                            (d1 DELETE j)) [293]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_IMAGE; FINITE_DELETE]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,292;
                            CARD
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)})
                                 (d1 DELETE j) /\
                                 ~(t = {})} <=
                            CARD
                            (IMAGE
                             (\l.
                                  l INTER
                                  {x | real_le (x$k) (real_of_num 0)})
                            (d1 DELETE j)) [294]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_SUBSET),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,293;
                            CARD
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)})
                                 (d1 DELETE j) /\
                                 ~(t = {})} <=
                            CARD
                            (IMAGE
                             (\l.
                                  l INTER
                                  {x | real_le (x$k) (real_of_num 0)})
                            (d1 DELETE j)) /\
                            CARD
                            (IMAGE
                             (\l.
                                  l INTER
                                  {x | real_le (x$k) (real_of_num 0)})
                            (d1 DELETE j)) <=
                            CARD (d1 DELETE j) [295]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CARD_IMAGE_LE; FINITE_DELETE]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,294;
                            CARD
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)})
                                 (d1 DELETE j) /\
                                 ~(t = {})} <=
                            CARD (d1 DELETE j) [296]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE
     (parse_term
        "CARD {x | x IN IMAGE f s /\\ P x} <= CARD(IMAGE f s) /\\\n        CARD(IMAGE f s) <= CARD s\n        ==> CARD {x | x IN IMAGE f s /\\ P x} <= CARD s"))),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,295;
                            d1 DELETE j PSUBSET d1 /\ FINITE d1 [297]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170;
                            CARD (d1 DELETE j) < CARD d1 [298]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_PSUBSET),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,297;
                            CARD
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)})
                                 (d1 DELETE j) /\
                                 ~(t = {})} <=
                            CARD (d1 DELETE j) /\
                            CARD (d1 DELETE j) < CARD d1 [299]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,296,298;
                            ?n.
                                CARD
                                {t | t IN
                                     IMAGE
                                     (\l.
                                          l INTER
                                          {x | real_le (x$k)
                                               (real_of_num 0)})
                                     (d1 DELETE j) /\
                                     ~(t = {})} <=
                                n /\
                                n < CARD d1 [300]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "CARD(d1 DELETE (j:real^N->bool))")),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,299;
                            CARD
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)})
                                 (d1 DELETE j) /\
                                 ~(t = {})} <
                            CARD d1 [301]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LET_TRANS),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,300;
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)})
                                 d2 /\
                                 ~(t = {})} SUBSET
                            IMAGE
                            (\l.
                                 l INTER
                                 {x | real_le (x$k) (real_of_num 0)})
                            d2 [302]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SET_TAC []),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170;
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)})
                                 d2 /\
                                 ~(t = {})} SUBSET
                            IMAGE
                            (\l.
                                 l INTER
                                 {x | real_le (x$k) (real_of_num 0)})
                            d2 /\
                            FINITE
                            (IMAGE
                             (\l.
                                  l INTER
                                  {x | real_le (x$k) (real_of_num 0)})
                            d2) [303]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_IMAGE; FINITE_DELETE]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,302;
                            CARD
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)})
                                 d2 /\
                                 ~(t = {})} <=
                            CARD
                            (IMAGE
                             (\l.
                                  l INTER
                                  {x | real_le (x$k) (real_of_num 0)})
                            d2) [304]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_SUBSET),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,303;
                            CARD
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)})
                                 d2 /\
                                 ~(t = {})} <=
                            CARD
                            (IMAGE
                             (\l.
                                  l INTER
                                  {x | real_le (x$k) (real_of_num 0)})
                            d2) /\
                            CARD
                            (IMAGE
                             (\l.
                                  l INTER
                                  {x | real_le (x$k) (real_of_num 0)})
                            d2) <=
                            CARD d2 [305]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CARD_IMAGE_LE; FINITE_DELETE]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,304;
                            CARD
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)})
                                 d2 /\
                                 ~(t = {})} <=
                            CARD d2 [306]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE
     (parse_term
        "CARD {x | x IN IMAGE f s /\\ P x} <= CARD(IMAGE f s) /\\\n        CARD(IMAGE f s) <= CARD s\n        ==> CARD {x | x IN IMAGE f s /\\ P x} <= CARD s"))),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,305;
                            CARD
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)})
                                 (d1 DELETE j) /\
                                 ~(t = {})} <
                            CARD d1 /\
                            CARD
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)})
                                 d2 /\
                                 ~(t = {})} <=
                            CARD d2 [307]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,301,306;
                            CARD
                            {l INTER
                             {x | real_le (x$k) (real_of_num 0)} | l | 
                            l IN d1 DELETE j /\
                            ~(l INTER
                              {x | real_le (x$k) (real_of_num 0)} =
                              {})} <
                            CARD d1 /\
                            CARD
                            {l INTER
                             {x | real_le (x$k) (real_of_num 0)} | l | 
                            l IN d2 /\
                            ~(l INTER
                              {x | real_le (x$k) (real_of_num 0)} =
                              {})} <=
                            CARD d2 [308]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [SET_RULE
     (parse_term
        "{f x |x| x IN s /\\ ~(f x = a)} =\n                                     {t | t IN IMAGE f s /\\ ~(t = a)}")]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,307;
                            CARD dl < CARD d1 /\
                            CARD
                            {l INTER
                             {x | real_le (x$k) (real_of_num 0)} | l | 
                            l IN d2 /\
                            ~(l INTER
                              {x | real_le (x$k) (real_of_num 0)} =
                              {})} <=
                            CARD d2 [309]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["dl"; "dr"]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,308;
                            CARD dl +
                            CARD
                            {l INTER
                             {x | real_le (x$k) (real_of_num 0)} | l | 
                            l IN d2 /\
                            ~(l INTER
                              {x | real_le (x$k) (real_of_num 0)} =
                              {})} <
                            CARD d1 + CARD d2 [310]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LTE_ADD2),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,309;
                            CARD dl +
                            CARD
                            {l INTER
                             {x | real_le (x$k) (real_of_num 0)} | l | 
                            l IN d2 /\
                            ~(l INTER
                              {x | real_le (x$k) (real_of_num 0)} =
                              {})} <
                            n [311]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "n"),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,310;
                            i INTER {x | real_le (x$k) (real_of_num 0)} =
                            i INTER {x | real_le (x$k) (real_of_num 0)} /\
                            i IN d1 /\
                            ~(i = j) [312]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170;
                            ?x.
                                i INTER
                                {x | real_le (x$k) (real_of_num 0)} =
                                x INTER
                                {x | real_le (x$k) (real_of_num 0)} /\
                                x IN d1 /\
                                ~(x = j) [313]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "i:real^N->bool")),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,312;
                            ~(i = {}) [314]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [division_of]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170;
                            ~(i = {}) /\
                            i SUBSET
                            {x | real_le (x$k) (real_of_num 0)} [315]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,314;
                            ~(i INTER
                              {x | real_le (x$k) (real_of_num 0)} =
                              {}) [316]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE (parse_term "~(s = {}) /\\ s SUBSET t ==> ~(s INTER t = {})"))),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,315;
                            (?x.
                                 i INTER
                                 {x | real_le (x$k) (real_of_num 0)} =
                                 x INTER
                                 {x | real_le (x$k) (real_of_num 0)} /\
                                 x IN d1 /\
                                 ~(x = j)) /\
                            ~(i INTER
                              {x | real_le (x$k) (real_of_num 0)} =
                              {}) [317]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,313,316;
                            i INTER {x | real_le (x$k) (real_of_num 0)} IN
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)})
                                 (d1 DELETE j) /\
                                 ~(t = {})} /\
                            ~(i INTER
                              {x | real_le (x$k) (real_of_num 0)} =
                              {}) [318]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; IN_IMAGE; IN_DELETE; GSYM CONJ_ASSOC]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,317;
                            i INTER {x | real_le (x$k) (real_of_num 0)} IN
                            {l INTER
                             {x | real_le (x$k) (real_of_num 0)} | l | 
                            l IN d1 DELETE j /\
                            ~(l INTER
                              {x | real_le (x$k) (real_of_num 0)} =
                              {})} /\
                            ~(i INTER
                              {x | real_le (x$k) (real_of_num 0)} =
                              {}) [319]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [SET_RULE
     (parse_term
        "{f x |x| x IN s /\\ ~(f x = a)} =\n                                     {t | t IN IMAGE f s /\\ ~(t = a)}")]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,318;
                            i INTER {x | real_le (x$k) (real_of_num 0)} IN
                            dl /\
                            ~(i INTER
                              {x | real_le (x$k) (real_of_num 0)} =
                              {}) [320]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["dl"; "dr"]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,319;
                            ?x.
                                i INTER
                                {x | real_le (x$k) (real_of_num 0)} IN
                                dl /\
                                x IN
                                i INTER
                                {x | real_le (x$k) (real_of_num 0)} [321]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_EXISTS_AND_THM; MEMBER_NOT_EMPTY]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,320;
                            ?t x. t IN dl /\ x IN t [322]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "i INTER {x:real^N | x$k <= &0}")),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,321;
                            ?x t. t IN dl /\ x IN t [323]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SWAP_EXISTS_THM]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,322;
                            ~(UNIONS dl = {}) [324]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM MEMBER_NOT_EMPTY; IN_UNIONS]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,323;
                            t INTER {x | real_le (x$k) (real_of_num 0)} =
                            {}
                            ==> F [325]
                            proof
                              assume t INTER
                                     {x | real_le (x$k) (real_of_num 0)} =
                                     {} [326];
                              ~(measure
                                (s INTER
                                 {x | real_le (x$k) (real_of_num 0)}) =
                                (real_of_num 0)) [327]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [REAL_LT_IMP_NZ]),131,130,129,128,127,126,125,124,123,122,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,326;
                              ~((real_of_num 0) =
                                measure
                                (s INTER
                                 {x | real_le (x$k) (real_of_num 0)})) [328]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (RAND_CONV SYM_CONV)),131,130,129,128,127,126,125,124,123,122,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,326,327;
                              ~(real_mul
                                (real_div (real_of_num 0) (measure t))
                                (measure s) =
                                measure
                                (s INTER
                                 {x | real_le (x$k) (real_of_num 0)})) [329]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_div; REAL_MUL_LZERO]),131,130,129,128,127,126,125,124,123,122,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,326,328;
                              real_div
                              (measure
                              (t INTER
                               {x | real_le (x$k) (real_of_num 0)}))
                              (measure t) =
                              real_div
                              (measure
                              (s INTER
                               {x | real_le (x$k) (real_of_num 0)}))
                              (measure s)
                              ==> F [330]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [MEASURE_EMPTY; REAL_EQ_RDIV_EQ]),131,130,129,128,127,126,125,124,123,122,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,326,329;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "measure (t INTER {x:real^N | x$k <= &0}) / measure t =\n                   measure (s INTER {x:real^N | x$k <= &0}) / measure s")),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,326,330;
                            ~(t INTER
                              {x | real_le (x$k) (real_of_num 0)} =
                              {}) [331]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,325;
                            !a b.
                                closed_interval [a,b] IN d1
                                ==> ~(closed_interval [a,b] = j)
                                ==> ~(closed_interval [a,b] INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)} =
                                      {})
                                ==> closed_interval [a,b] INTER
                                    {x | real_le (x$k) (real_of_num 0)} SUBSET
                                    UNIONS
                                    {t | t IN
                                         IMAGE
                                         (\l.
                                              l INTER
                                              {x | real_le (x$k)
                                                   (real_of_num 0)})
                                         (d1 DELETE j) /\
                                         ~(t = {})} /\
                                    ~(closed_interval [a,b] INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)} =
                                      {}) /\
                                    (?a' b'.
                                         closed_interval [a,b] INTER
                                         {x | real_le (x$k)
                                              (real_of_num 0)} =
                                         closed_interval [a',b']) [332]
                            proof
                              let a b be real^N;
                              ~(closed_interval [a,b] INTER
                                {x | real_le (x$k) (real_of_num 0)} =
                                {})
                              ==> ~(closed_interval [a,b] = j)
                              ==> closed_interval [a,b] IN d1
                              ==> closed_interval [a,b] INTER
                                  {x | real_le (x$k) (real_of_num 0)} SUBSET
                                  UNIONS
                                  {t | t IN
                                       IMAGE
                                       (\l.
                                            l INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)})
                                       (d1 DELETE j) /\
                                       ~(t = {})} /\
                                  ~(closed_interval [a,b] INTER
                                    {x | real_le (x$k) (real_of_num 0)} =
                                    {}) /\
                                  (?a' b'.
                                       closed_interval [a,b] INTER
                                       {x | real_le (x$k)
                                            (real_of_num 0)} =
                                       closed_interval [a',b']) [333]
                              proof
                                assume ~(closed_interval [a,b] INTER
                                         {x | real_le (x$k)
                                              (real_of_num 0)} =
                                         {}) [334];
                                assume ~(closed_interval [a,b] = j) [335];
                                assume closed_interval [a,b] IN d1 [336];
                                closed_interval [a,b] INTER
                                {x | real_le (x$k) (real_of_num 0)} IN
                                {t | t IN
                                     IMAGE
                                     (\l.
                                          l INTER
                                          {x | real_le (x$k)
                                               (real_of_num 0)})
                                     (d1 DELETE j) /\
                                     ~(t = {})} [337]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,336,335,334;
                                closed_interval [a,b] INTER
                                {x | real_le (x$k) (real_of_num 0)} SUBSET
                                UNIONS
                                {t | t IN
                                     IMAGE
                                     (\l.
                                          l INTER
                                          {x | real_le (x$k)
                                               (real_of_num 0)})
                                     (d1 DELETE j) /\
                                     ~(t = {})} [338]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (SET_RULE (parse_term "x IN s ==> x SUBSET UNIONS s"))),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,336,335,334,337;
                                (?a' b'.
                                    closed_interval
                                    [a,
                                     (lambda i.
                                          if i = k
                                          then real_min (b$k)
                                               (real_of_num 0)
                                          else b$i)] =
                                    closed_interval [a',b']) [339]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,336,335,334;
                                (?a' b'.
                                    closed_interval [a,b] INTER
                                    {x | real_le (x$k) (real_of_num 0)} =
                                    closed_interval [a',b']) [340]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [INTERVAL_SPLIT]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,336,335,334,339;
                                closed_interval [a,b] INTER
                                {x | real_le (x$k) (real_of_num 0)} SUBSET
                                UNIONS
                                {t | t IN
                                     IMAGE
                                     (\l.
                                          l INTER
                                          {x | real_le (x$k)
                                               (real_of_num 0)})
                                     (d1 DELETE j) /\
                                     ~(t = {})} /\
                                (?a' b'.
                                     closed_interval [a,b] INTER
                                     {x | real_le (x$k) (real_of_num 0)} =
                                     closed_interval [a',b']) [341]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,336,335,334,338,340;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,336,335,334,341;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT DISCH_TAC),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,333;
                            !x.
                                x IN d1
                                ==> ~(x = j)
                                ==> ~(x INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)} =
                                      {})
                                ==> x INTER
                                    {x | real_le (x$k) (real_of_num 0)} SUBSET
                                    UNIONS
                                    {t | t IN
                                         IMAGE
                                         (\l.
                                              l INTER
                                              {x | real_le (x$k)
                                                   (real_of_num 0)})
                                         (d1 DELETE j) /\
                                         ~(t = {})} /\
                                    ~(x INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)} =
                                      {}) /\
                                    (?a b.
                                         x INTER
                                         {x | real_le (x$k)
                                              (real_of_num 0)} =
                                         closed_interval [a,b]) [342]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM (fun th -> GEN_REWRITE_TAC I [MATCH_MP FORALL_IN_DIVISION th])),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,332;
                            !x x'.
                                ~(x INTER
                                  {x | real_le (x$k) (real_of_num 0)} =
                                  x' INTER
                                  {x | real_le (x$k) (real_of_num 0)})
                                ==> ~(x' INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)} =
                                      {})
                                ==> ~(x' = j)
                                ==> x' IN d1
                                ==> ~(x INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)} =
                                      {})
                                ==> ~(x = j)
                                ==> x IN d1
                                ==> interior
                                    (x INTER
                                     {x | real_le (x$k) (real_of_num 0)}) INTER
                                    interior
                                    (x' INTER
                                     {x | real_le (x$k) (real_of_num 0)}) =
                                    {} [343]
                            proof
                              let x x' be real^N->bool;
                              assume ~(x INTER
                                       {x | real_le (x$k)
                                            (real_of_num 0)} =
                                       x' INTER
                                       {x | real_le (x$k)
                                            (real_of_num 0)}) [344];
                              assume ~(x' INTER
                                       {x | real_le (x$k)
                                            (real_of_num 0)} =
                                       {}) [345];
                              assume ~(x' = j) [346];
                              assume x' IN d1 [347];
                              assume ~(x INTER
                                       {x | real_le (x$k)
                                            (real_of_num 0)} =
                                       {}) [348];
                              assume ~(x = j) [349];
                              assume x IN d1 [350];
                              interior x INTER interior x' = {} [351]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [division_of]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,350,349,348,347,346,345,344;
                              interior x INTER interior x' = {} /\
                              interior
                              (x INTER
                               {x | real_le (x$k) (real_of_num 0)}) SUBSET
                              interior x /\
                              interior
                              (x' INTER
                               {x | real_le (x$k) (real_of_num 0)}) SUBSET
                              interior x' [352]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [SUBSET_INTERIOR; INTER_SUBSET]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,350,349,348,347,346,345,344,351;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE
     (parse_term
        "interior(s) INTER interior(s') = {} /\\\n          interior(s INTER t) SUBSET interior s /\\\n          interior(s' INTER t) SUBSET interior s'\n          ==> interior(s INTER t) INTER interior(s' INTER t) = {}"))),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,350,349,348,347,346,345,344,352;
                            !x.
                                x IN d1 /\ ~(x = j)
                                ==> ~(x INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)} =
                                      {})
                                ==> (!x'.
                                         x' IN d1 /\ ~(x' = j)
                                         ==> ~(x' INTER
                                               {x | real_le (x$k)
                                                    (real_of_num 0)} =
                                               {})
                                         ==> ~(x INTER
                                               {x | real_le (x$k)
                                                    (real_of_num 0)} =
                                               x' INTER
                                               {x | real_le (x$k)
                                                    (real_of_num 0)})
                                         ==> interior
                                             (x INTER
                                              {x | real_le (x$k)
                                                   (real_of_num 0)}) INTER
                                             interior
                                             (x' INTER
                                              {x | real_le (x$k)
                                                   (real_of_num 0)}) =
                                             {}) [353]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,343;
                            (!x.
                                 x IN d1
                                 ==> ~(x = j)
                                 ==> ~(x INTER
                                       {x | real_le (x$k)
                                            (real_of_num 0)} =
                                       {})
                                 ==> x INTER
                                     {x | real_le (x$k) (real_of_num 0)} SUBSET
                                     UNIONS
                                     {t | t IN
                                          IMAGE
                                          (\l.
                                               l INTER
                                               {x | real_le (x$k)
                                                    (real_of_num 0)})
                                          (d1 DELETE j) /\
                                          ~(t = {})} /\
                                     ~(x INTER
                                       {x | real_le (x$k)
                                            (real_of_num 0)} =
                                       {}) /\
                                     (?a b.
                                          x INTER
                                          {x | real_le (x$k)
                                               (real_of_num 0)} =
                                          closed_interval [a,b])) /\
                            (!x.
                                 x IN d1 /\ ~(x = j)
                                 ==> ~(x INTER
                                       {x | real_le (x$k)
                                            (real_of_num 0)} =
                                       {})
                                 ==> (!x'.
                                          x' IN d1 /\ ~(x' = j)
                                          ==> ~(x' INTER
                                                {x | real_le (x$k)
                                                     (real_of_num 0)} =
                                                {})
                                          ==> ~(x INTER
                                                {x | real_le (x$k)
                                                     (real_of_num 0)} =
                                                x' INTER
                                                {x | real_le (x$k)
                                                     (real_of_num 0)})
                                          ==> interior
                                              (x INTER
                                               {x | real_le (x$k)
                                                    (real_of_num 0)}) INTER
                                              interior
                                              (x' INTER
                                               {x | real_le (x$k)
                                                    (real_of_num 0)}) =
                                              {})) [354]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,342,353;
                            (!x.
                                 x IN d1
                                 ==> ~(x = j)
                                 ==> ~(x INTER
                                       {x | real_le (x$k)
                                            (real_of_num 0)} =
                                       {})
                                 ==> x INTER
                                     {x | real_le (x$k) (real_of_num 0)} SUBSET
                                     UNIONS
                                     {t | t IN
                                          IMAGE
                                          (\l.
                                               l INTER
                                               {x | real_le (x$k)
                                                    (real_of_num 0)})
                                          (d1 DELETE j) /\
                                          ~(t = {})} /\
                                     ~(x INTER
                                       {x | real_le (x$k)
                                            (real_of_num 0)} =
                                       {}) /\
                                     (?a b.
                                          x INTER
                                          {x | real_le (x$k)
                                               (real_of_num 0)} =
                                          closed_interval [a,b])) /\
                            (!k1 k2.
                                 k1 IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)})
                                 (d1 DELETE j)
                                 ==> ~(k1 = {})
                                 ==> k2 IN
                                     IMAGE
                                     (\l.
                                          l INTER
                                          {x | real_le (x$k)
                                               (real_of_num 0)})
                                     (d1 DELETE j)
                                 ==> ~(k2 = {})
                                 ==> ~(k1 = k2)
                                 ==> interior k1 INTER interior k2 = {}) [355]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE; IN_DELETE]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,354;
                            (!k'.
                                 k' IN
                                 {t | t IN
                                      IMAGE
                                      (\l.
                                           l INTER
                                           {x | real_le (x$k)
                                                (real_of_num 0)})
                                      (d1 DELETE j) /\
                                      ~(t = {})}
                                 ==> k' SUBSET
                                     UNIONS
                                     {t | t IN
                                          IMAGE
                                          (\l.
                                               l INTER
                                               {x | real_le (x$k)
                                                    (real_of_num 0)})
                                          (d1 DELETE j) /\
                                          ~(t = {})} /\
                                     ~(k' = {}) /\
                                     (?a b. k' = closed_interval [a,b])) /\
                            (!k1 k2.
                                 k1 IN
                                 {t | t IN
                                      IMAGE
                                      (\l.
                                           l INTER
                                           {x | real_le (x$k)
                                                (real_of_num 0)})
                                      (d1 DELETE j) /\
                                      ~(t = {})} /\
                                 k2 IN
                                 {t | t IN
                                      IMAGE
                                      (\l.
                                           l INTER
                                           {x | real_le (x$k)
                                                (real_of_num 0)})
                                      (d1 DELETE j) /\
                                      ~(t = {})} /\
                                 ~(k1 = k2)
                                 ==> interior k1 INTER interior k2 = {}) [356]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; IMP_CONJ; FORALL_IN_IMAGE; IN_DELETE]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,355;
                            FINITE
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)})
                                 (d1 DELETE j) /\
                                 ~(t = {})} /\
                            (!k'.
                                 k' IN
                                 {t | t IN
                                      IMAGE
                                      (\l.
                                           l INTER
                                           {x | real_le (x$k)
                                                (real_of_num 0)})
                                      (d1 DELETE j) /\
                                      ~(t = {})}
                                 ==> k' SUBSET
                                     UNIONS
                                     {t | t IN
                                          IMAGE
                                          (\l.
                                               l INTER
                                               {x | real_le (x$k)
                                                    (real_of_num 0)})
                                          (d1 DELETE j) /\
                                          ~(t = {})} /\
                                     ~(k' = {}) /\
                                     (?a b. k' = closed_interval [a,b])) /\
                            (!k1 k2.
                                 k1 IN
                                 {t | t IN
                                      IMAGE
                                      (\l.
                                           l INTER
                                           {x | real_le (x$k)
                                                (real_of_num 0)})
                                      (d1 DELETE j) /\
                                      ~(t = {})} /\
                                 k2 IN
                                 {t | t IN
                                      IMAGE
                                      (\l.
                                           l INTER
                                           {x | real_le (x$k)
                                                (real_of_num 0)})
                                      (d1 DELETE j) /\
                                      ~(t = {})} /\
                                 ~(k1 = k2)
                                 ==> interior k1 INTER interior k2 = {}) [357]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_RESTRICT; FINITE_IMAGE; FINITE_DELETE]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,356;
                            FINITE
                            {l INTER
                             {x | real_le (x$k) (real_of_num 0)} | l | 
                            l IN d1 DELETE j /\
                            ~(l INTER
                              {x | real_le (x$k) (real_of_num 0)} =
                              {})} /\
                            (!k'.
                                 k' IN
                                 {l INTER
                                  {x | real_le (x$k) (real_of_num 0)} | l | 
                                 l IN d1 DELETE j /\
                                 ~(l INTER
                                   {x | real_le (x$k) (real_of_num 0)} =
                                   {})}
                                 ==> k' SUBSET
                                     UNIONS
                                     {l INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)} | l | 
                                     l IN d1 DELETE j /\
                                     ~(l INTER
                                       {x | real_le (x$k)
                                            (real_of_num 0)} =
                                       {})} /\
                                     ~(k' = {}) /\
                                     (?a b. k' = closed_interval [a,b])) /\
                            (!k1 k2.
                                 k1 IN
                                 {l INTER
                                  {x | real_le (x$k) (real_of_num 0)} | l | 
                                 l IN d1 DELETE j /\
                                 ~(l INTER
                                   {x | real_le (x$k) (real_of_num 0)} =
                                   {})} /\
                                 k2 IN
                                 {l INTER
                                  {x | real_le (x$k) (real_of_num 0)} | l | 
                                 l IN d1 DELETE j /\
                                 ~(l INTER
                                   {x | real_le (x$k) (real_of_num 0)} =
                                   {})} /\
                                 ~(k1 = k2)
                                 ==> interior k1 INTER interior k2 = {}) [358]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [SET_RULE
     (parse_term
        "{f x |x| x IN s /\\ ~(f x = a)} =\n                                     {t | t IN IMAGE f s /\\ ~(t = a)}")]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,357;
                            FINITE dl /\
                            (!k.
                                 k IN dl
                                 ==> k SUBSET UNIONS dl /\
                                     ~(k = {}) /\
                                     (?a b. k = closed_interval [a,b])) /\
                            (!k1 k2.
                                 k1 IN dl /\ k2 IN dl /\ ~(k1 = k2)
                                 ==> interior k1 INTER interior k2 = {}) [359]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["dl"; "dr"]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,358;
                            dl division_of UNIONS dl [360]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [division_of]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,359;
                            !a b.
                                closed_interval [a,b] IN d2
                                ==> ~(closed_interval [a,b] INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)} =
                                      {})
                                ==> closed_interval [a,b] INTER
                                    {x | real_le (x$k) (real_of_num 0)} SUBSET
                                    t INTER
                                    {x | real_le (x$k) (real_of_num 0)} /\
                                    ~(closed_interval [a,b] INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)} =
                                      {}) /\
                                    (?a' b'.
                                         closed_interval [a,b] INTER
                                         {x | real_le (x$k)
                                              (real_of_num 0)} =
                                         closed_interval [a',b']) [361]
                            proof
                              let a b be real^N;
                              ~(closed_interval [a,b] INTER
                                {x | real_le (x$k) (real_of_num 0)} =
                                {})
                              ==> closed_interval [a,b] IN d2
                              ==> closed_interval [a,b] INTER
                                  {x | real_le (x$k) (real_of_num 0)} SUBSET
                                  t INTER
                                  {x | real_le (x$k) (real_of_num 0)} /\
                                  ~(closed_interval [a,b] INTER
                                    {x | real_le (x$k) (real_of_num 0)} =
                                    {}) /\
                                  (?a' b'.
                                       closed_interval [a,b] INTER
                                       {x | real_le (x$k)
                                            (real_of_num 0)} =
                                       closed_interval [a',b']) [362]
                              proof
                                assume ~(closed_interval [a,b] INTER
                                         {x | real_le (x$k)
                                              (real_of_num 0)} =
                                         {}) [363];
                                assume closed_interval [a,b] IN d2 [364];
                                ~(closed_interval [a,b] INTER
                                  {x | real_le (x$k) (real_of_num 0)} =
                                  {})
                                ==> closed_interval [a,b] IN d2
                                ==> real_lt (real_of_num 0)
                                    (measure
                                    (s INTER
                                     {x | real_ge (x$k) (real_of_num 0)}))
                                ==> real_lt (real_of_num 0)
                                    (measure
                                    (s INTER
                                     {x | real_le (x$k) (real_of_num 0)}))
                                ==> {l INTER
                                     {x | real_ge (x$k) (real_of_num 0)} | l | 
                                    l IN d1 DELETE i /\
                                    ~(l INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)} =
                                      {})} =
                                    dr
                                ==> {l INTER
                                     {x | real_le (x$k) (real_of_num 0)} | l | 
                                    l IN d1 DELETE j /\
                                    ~(l INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)} =
                                      {})} =
                                    dl
                                ==> FINITE d2
                                ==> FINITE d1
                                ==> real_lt (real_of_num 0) (measure t)
                                ==> real_lt (real_of_num 0) (measure s)
                                ==> measurable
                                    {vector_add x y | x IN s /\ y IN t}
                                ==> measurable t
                                ==> measurable s
                                ==> FINITE d2 /\
                                    (!k.
                                         k IN d2
                                         ==> k SUBSET t /\
                                             ~(k = {}) /\
                                             (?a b.
                                                  k =
                                                  closed_interval [a,b])) /\
                                    (!k1 k2.
                                         k1 IN d2 /\
                                         k2 IN d2 /\
                                         ~(k1 = k2)
                                         ==> interior k1 INTER
                                             interior k2 =
                                             {}) /\
                                    UNIONS d2 = t
                                ==> FINITE d1 /\
                                    (!k.
                                         k IN d1
                                         ==> k SUBSET s /\
                                             ~(k = {}) /\
                                             (?a b.
                                                  k =
                                                  closed_interval [a,b])) /\
                                    (!k1 k2.
                                         k1 IN d1 /\
                                         k2 IN d1 /\
                                         ~(k1 = k2)
                                         ==> interior k1 INTER
                                             interior k2 =
                                             {}) /\
                                    UNIONS d1 = s
                                ==> closed_interval [a,b] SUBSET t [365]
                                proof
                                  assume ~(closed_interval [a,b] INTER
                                           {x | real_le (x$k)
                                                (real_of_num 0)} =
                                           {}) [366];
                                  assume closed_interval [a,b] IN d2 [367];
                                  assume real_lt (real_of_num 0)
                                         (measure
                                         (s INTER
                                          {x | real_ge (x$k)
                                               (real_of_num 0)})) [368];
                                  assume real_lt (real_of_num 0)
                                         (measure
                                         (s INTER
                                          {x | real_le (x$k)
                                               (real_of_num 0)})) [369];
                                  assume {l INTER
                                          {x | real_ge (x$k)
                                               (real_of_num 0)} | l | 
                                         l IN d1 DELETE i /\
                                         ~(l INTER
                                           {x | real_ge (x$k)
                                                (real_of_num 0)} =
                                           {})} =
                                         dr [370];
                                  assume {l INTER
                                          {x | real_le (x$k)
                                               (real_of_num 0)} | l | 
                                         l IN d1 DELETE j /\
                                         ~(l INTER
                                           {x | real_le (x$k)
                                                (real_of_num 0)} =
                                           {})} =
                                         dl [371];
                                  assume FINITE d2 [372];
                                  assume FINITE d1 [373];
                                  assume real_lt (real_of_num 0)
                                         (measure t) [374];
                                  assume real_lt (real_of_num 0)
                                         (measure s) [375];
                                  assume measurable
                                         {vector_add x y | x IN s /\
                                                           y IN t} [376];
                                  assume measurable t [377];
                                  assume measurable s [378];
                                  assume FINITE d2 /\
                                         (!k.
                                              k IN d2
                                              ==> k SUBSET t /\
                                                  ~(k = {}) /\
                                                  (?a b.
                                                       k =
                                                       closed_interval
                                                       [a,b])) /\
                                         (!k1 k2.
                                              k1 IN d2 /\
                                              k2 IN d2 /\
                                              ~(k1 = k2)
                                              ==> interior k1 INTER
                                                  interior k2 =
                                                  {}) /\
                                         UNIONS d2 = t [379];
                                  assume FINITE d1 /\
                                         (!k.
                                              k IN d1
                                              ==> k SUBSET s /\
                                                  ~(k = {}) /\
                                                  (?a b.
                                                       k =
                                                       closed_interval
                                                       [a,b])) /\
                                         (!k1 k2.
                                              k1 IN d1 /\
                                              k2 IN d1 /\
                                              ~(k1 = k2)
                                              ==> interior k1 INTER
                                                  interior k2 =
                                                  {}) /\
                                         UNIONS d1 = s [380];
                                qed
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,380,379,378,377,376,375,374,373,372,371,370,369,368,367,366;
                                closed_interval [a,b] SUBSET t [381]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [division_of])),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,364,363,365;
                                closed_interval [a,b] INTER
                                {x | real_le (x$k) (real_of_num 0)} SUBSET
                                t INTER
                                {x | real_le (x$k) (real_of_num 0)} [382]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE (parse_term "s SUBSET t ==> s INTER u SUBSET t INTER u"))),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,364,363,381;
                                (?a' b'.
                                    closed_interval
                                    [a,
                                     (lambda i.
                                          if i = k
                                          then real_min (b$k)
                                               (real_of_num 0)
                                          else b$i)] =
                                    closed_interval [a',b']) [383]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC []),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,364,363;
                                (?a' b'.
                                    closed_interval [a,b] INTER
                                    {x | real_le (x$k) (real_of_num 0)} =
                                    closed_interval [a',b']) [384]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [INTERVAL_SPLIT]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,364,363,383;
                                closed_interval [a,b] INTER
                                {x | real_le (x$k) (real_of_num 0)} SUBSET
                                t INTER
                                {x | real_le (x$k) (real_of_num 0)} /\
                                (?a' b'.
                                     closed_interval [a,b] INTER
                                     {x | real_le (x$k) (real_of_num 0)} =
                                     closed_interval [a',b']) [385]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,364,363,382,384;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,364,363,385;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT DISCH_TAC),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,362;
                            !x.
                                x IN d2
                                ==> ~(x INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)} =
                                      {})
                                ==> x INTER
                                    {x | real_le (x$k) (real_of_num 0)} SUBSET
                                    t INTER
                                    {x | real_le (x$k) (real_of_num 0)} /\
                                    ~(x INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)} =
                                      {}) /\
                                    (?a b.
                                         x INTER
                                         {x | real_le (x$k)
                                              (real_of_num 0)} =
                                         closed_interval [a,b]) [386]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM (fun th -> GEN_REWRITE_TAC I [MATCH_MP FORALL_IN_DIVISION th])),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,361;
                            !x x'.
                                ~(x INTER
                                  {x | real_le (x$k) (real_of_num 0)} =
                                  x' INTER
                                  {x | real_le (x$k) (real_of_num 0)})
                                ==> ~(x' INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)} =
                                      {})
                                ==> x' IN d2
                                ==> ~(x INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)} =
                                      {})
                                ==> x IN d2
                                ==> interior
                                    (x INTER
                                     {x | real_le (x$k) (real_of_num 0)}) INTER
                                    interior
                                    (x' INTER
                                     {x | real_le (x$k) (real_of_num 0)}) =
                                    {} [387]
                            proof
                              let x x' be real^N->bool;
                              assume ~(x INTER
                                       {x | real_le (x$k)
                                            (real_of_num 0)} =
                                       x' INTER
                                       {x | real_le (x$k)
                                            (real_of_num 0)}) [388];
                              assume ~(x' INTER
                                       {x | real_le (x$k)
                                            (real_of_num 0)} =
                                       {}) [389];
                              assume x' IN d2 [390];
                              assume ~(x INTER
                                       {x | real_le (x$k)
                                            (real_of_num 0)} =
                                       {}) [391];
                              assume x IN d2 [392];
                              interior x INTER interior x' = {} [393]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [division_of]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,392,391,390,389,388;
                              interior x INTER interior x' = {} /\
                              interior
                              (x INTER
                               {x | real_le (x$k) (real_of_num 0)}) SUBSET
                              interior x /\
                              interior
                              (x' INTER
                               {x | real_le (x$k) (real_of_num 0)}) SUBSET
                              interior x' [394]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [SUBSET_INTERIOR; INTER_SUBSET]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,392,391,390,389,388,393;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE
     (parse_term
        "interior(s) INTER interior(s') = {} /\\\n          interior(s INTER t) SUBSET interior s /\\\n          interior(s' INTER t) SUBSET interior s'\n          ==> interior(s INTER t) INTER interior(s' INTER t) = {}"))),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,392,391,390,389,388,394;
                            !x.
                                x IN d2
                                ==> ~(x INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)} =
                                      {})
                                ==> (!x'.
                                         x' IN d2
                                         ==> ~(x' INTER
                                               {x | real_le (x$k)
                                                    (real_of_num 0)} =
                                               {})
                                         ==> ~(x INTER
                                               {x | real_le (x$k)
                                                    (real_of_num 0)} =
                                               x' INTER
                                               {x | real_le (x$k)
                                                    (real_of_num 0)})
                                         ==> interior
                                             (x INTER
                                              {x | real_le (x$k)
                                                   (real_of_num 0)}) INTER
                                             interior
                                             (x' INTER
                                              {x | real_le (x$k)
                                                   (real_of_num 0)}) =
                                             {}) [395]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,387;
                            UNIONS d2 INTER
                            {x | real_le (x$k) (real_of_num 0)} =
                            t INTER {x | real_le (x$k) (real_of_num 0)} [396]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_THM_TAC),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,277;
                            UNIONS
                            (IMAGE
                             (\l.
                                  l INTER
                                  {x | real_le (x$k) (real_of_num 0)})
                            d2) =
                            t INTER {x | real_le (x$k) (real_of_num 0)} [397]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM SIMPLE_IMAGE; GSYM INTER_UNIONS]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,396;
                            UNIONS
                            ({} INSERT
                             IMAGE
                             (\l.
                                  l INTER
                                  {x | real_le (x$k) (real_of_num 0)})
                             d2) =
                            t INTER {x | real_le (x$k) (real_of_num 0)} [398]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [UNIONS_INSERT; UNION_EMPTY]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,397;
                            UNIONS
                            ({} INSERT
                             (IMAGE
                              (\l.
                                   l INTER
                                   {x | real_le (x$k) (real_of_num 0)})
                              d2 DELETE
                              {})) =
                            t INTER {x | real_le (x$k) (real_of_num 0)} [399]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SET_RULE (parse_term "x INSERT (s DELETE x) = x INSERT s")]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,398;
                            {} UNION
                            UNIONS
                            (IMAGE
                             (\l.
                                  l INTER
                                  {x | real_le (x$k) (real_of_num 0)})
                             d2 DELETE
                             {}) =
                            t INTER {x | real_le (x$k) (real_of_num 0)} [400]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM UNIONS_INSERT]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,399;
                            UNIONS
                            (IMAGE
                             (\l.
                                  l INTER
                                  {x | real_le (x$k) (real_of_num 0)})
                             d2 DELETE
                             {}) =
                            t INTER {x | real_le (x$k) (real_of_num 0)} [401]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [SET_RULE (parse_term "s = {} UNION s")]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,400;
                            UNIONS
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)})
                                 d2 /\
                                 ~(t = {})} =
                            t INTER {x | real_le (x$k) (real_of_num 0)} [402]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SET_RULE (parse_term "{x | x IN s /\\ ~(x = a)} = s DELETE a")]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,401;
                            (!x.
                                 x IN d2
                                 ==> ~(x INTER
                                       {x | real_le (x$k)
                                            (real_of_num 0)} =
                                       {})
                                 ==> x INTER
                                     {x | real_le (x$k) (real_of_num 0)} SUBSET
                                     t INTER
                                     {x | real_le (x$k) (real_of_num 0)} /\
                                     ~(x INTER
                                       {x | real_le (x$k)
                                            (real_of_num 0)} =
                                       {}) /\
                                     (?a b.
                                          x INTER
                                          {x | real_le (x$k)
                                               (real_of_num 0)} =
                                          closed_interval [a,b])) /\
                            (!x.
                                 x IN d2
                                 ==> ~(x INTER
                                       {x | real_le (x$k)
                                            (real_of_num 0)} =
                                       {})
                                 ==> (!x'.
                                          x' IN d2
                                          ==> ~(x' INTER
                                                {x | real_le (x$k)
                                                     (real_of_num 0)} =
                                                {})
                                          ==> ~(x INTER
                                                {x | real_le (x$k)
                                                     (real_of_num 0)} =
                                                x' INTER
                                                {x | real_le (x$k)
                                                     (real_of_num 0)})
                                          ==> interior
                                              (x INTER
                                               {x | real_le (x$k)
                                                    (real_of_num 0)}) INTER
                                              interior
                                              (x' INTER
                                               {x | real_le (x$k)
                                                    (real_of_num 0)}) =
                                              {})) /\
                            UNIONS
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)})
                                 d2 /\
                                 ~(t = {})} =
                            t INTER {x | real_le (x$k) (real_of_num 0)} [403]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,386,395,402;
                            (!x.
                                 x IN d2
                                 ==> ~(x INTER
                                       {x | real_le (x$k)
                                            (real_of_num 0)} =
                                       {})
                                 ==> x INTER
                                     {x | real_le (x$k) (real_of_num 0)} SUBSET
                                     t INTER
                                     {x | real_le (x$k) (real_of_num 0)} /\
                                     ~(x INTER
                                       {x | real_le (x$k)
                                            (real_of_num 0)} =
                                       {}) /\
                                     (?a b.
                                          x INTER
                                          {x | real_le (x$k)
                                               (real_of_num 0)} =
                                          closed_interval [a,b])) /\
                            (!k1 k2.
                                 k1 IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)})
                                 d2
                                 ==> ~(k1 = {})
                                 ==> k2 IN
                                     IMAGE
                                     (\l.
                                          l INTER
                                          {x | real_le (x$k)
                                               (real_of_num 0)})
                                     d2
                                 ==> ~(k2 = {})
                                 ==> ~(k1 = k2)
                                 ==> interior k1 INTER interior k2 = {}) /\
                            UNIONS
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)})
                                 d2 /\
                                 ~(t = {})} =
                            t INTER {x | real_le (x$k) (real_of_num 0)} [404]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE; IN_DELETE]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,403;
                            (!k'.
                                 k' IN
                                 {t | t IN
                                      IMAGE
                                      (\l.
                                           l INTER
                                           {x | real_le (x$k)
                                                (real_of_num 0)})
                                      d2 /\
                                      ~(t = {})}
                                 ==> k' SUBSET
                                     t INTER
                                     {x | real_le (x$k) (real_of_num 0)} /\
                                     ~(k' = {}) /\
                                     (?a b. k' = closed_interval [a,b])) /\
                            (!k1 k2.
                                 k1 IN
                                 {t | t IN
                                      IMAGE
                                      (\l.
                                           l INTER
                                           {x | real_le (x$k)
                                                (real_of_num 0)})
                                      d2 /\
                                      ~(t = {})} /\
                                 k2 IN
                                 {t | t IN
                                      IMAGE
                                      (\l.
                                           l INTER
                                           {x | real_le (x$k)
                                                (real_of_num 0)})
                                      d2 /\
                                      ~(t = {})} /\
                                 ~(k1 = k2)
                                 ==> interior k1 INTER interior k2 = {}) /\
                            UNIONS
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)})
                                 d2 /\
                                 ~(t = {})} =
                            t INTER {x | real_le (x$k) (real_of_num 0)} [405]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; IMP_CONJ; FORALL_IN_IMAGE; IN_DELETE]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,404;
                            FINITE
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)})
                                 d2 /\
                                 ~(t = {})} /\
                            (!k'.
                                 k' IN
                                 {t | t IN
                                      IMAGE
                                      (\l.
                                           l INTER
                                           {x | real_le (x$k)
                                                (real_of_num 0)})
                                      d2 /\
                                      ~(t = {})}
                                 ==> k' SUBSET
                                     t INTER
                                     {x | real_le (x$k) (real_of_num 0)} /\
                                     ~(k' = {}) /\
                                     (?a b. k' = closed_interval [a,b])) /\
                            (!k1 k2.
                                 k1 IN
                                 {t | t IN
                                      IMAGE
                                      (\l.
                                           l INTER
                                           {x | real_le (x$k)
                                                (real_of_num 0)})
                                      d2 /\
                                      ~(t = {})} /\
                                 k2 IN
                                 {t | t IN
                                      IMAGE
                                      (\l.
                                           l INTER
                                           {x | real_le (x$k)
                                                (real_of_num 0)})
                                      d2 /\
                                      ~(t = {})} /\
                                 ~(k1 = k2)
                                 ==> interior k1 INTER interior k2 = {}) /\
                            UNIONS
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)})
                                 d2 /\
                                 ~(t = {})} =
                            t INTER {x | real_le (x$k) (real_of_num 0)} [406]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_RESTRICT; FINITE_IMAGE; FINITE_DELETE]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,405;
                            FINITE
                            {l INTER
                             {x | real_le (x$k) (real_of_num 0)} | l | 
                            l IN d2 /\
                            ~(l INTER
                              {x | real_le (x$k) (real_of_num 0)} =
                              {})} /\
                            (!k'.
                                 k' IN
                                 {l INTER
                                  {x | real_le (x$k) (real_of_num 0)} | l | 
                                 l IN d2 /\
                                 ~(l INTER
                                   {x | real_le (x$k) (real_of_num 0)} =
                                   {})}
                                 ==> k' SUBSET
                                     t INTER
                                     {x | real_le (x$k) (real_of_num 0)} /\
                                     ~(k' = {}) /\
                                     (?a b. k' = closed_interval [a,b])) /\
                            (!k1 k2.
                                 k1 IN
                                 {l INTER
                                  {x | real_le (x$k) (real_of_num 0)} | l | 
                                 l IN d2 /\
                                 ~(l INTER
                                   {x | real_le (x$k) (real_of_num 0)} =
                                   {})} /\
                                 k2 IN
                                 {l INTER
                                  {x | real_le (x$k) (real_of_num 0)} | l | 
                                 l IN d2 /\
                                 ~(l INTER
                                   {x | real_le (x$k) (real_of_num 0)} =
                                   {})} /\
                                 ~(k1 = k2)
                                 ==> interior k1 INTER interior k2 = {}) /\
                            UNIONS
                            {l INTER
                             {x | real_le (x$k) (real_of_num 0)} | l | 
                            l IN d2 /\
                            ~(l INTER
                              {x | real_le (x$k) (real_of_num 0)} =
                              {})} =
                            t INTER {x | real_le (x$k) (real_of_num 0)} [407]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [SET_RULE
     (parse_term
        "{f x |x| x IN s /\\ ~(f x = a)} =\n                                     {t | t IN IMAGE f s /\\ ~(t = a)}")]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,406;
                            {l INTER
                             {x | real_le (x$k) (real_of_num 0)} | l | 
                            l IN d2 /\
                            ~(l INTER
                              {x | real_le (x$k) (real_of_num 0)} =
                              {})} division_of
                            t INTER {x | real_le (x$k) (real_of_num 0)} [408]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [division_of]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,407;
                            CARD dl +
                            CARD
                            {l INTER
                             {x | real_le (x$k) (real_of_num 0)} | l | 
                            l IN d2 /\
                            ~(l INTER
                              {x | real_le (x$k) (real_of_num 0)} =
                              {})} <
                            n /\
                            ~(UNIONS dl = {}) /\
                            ~(t INTER
                              {x | real_le (x$k) (real_of_num 0)} =
                              {}) /\
                            dl division_of UNIONS dl /\
                            {l INTER
                             {x | real_le (x$k) (real_of_num 0)} | l | 
                            l IN d2 /\
                            ~(l INTER
                              {x | real_le (x$k) (real_of_num 0)} =
                              {})} division_of
                            t INTER {x | real_le (x$k) (real_of_num 0)} [409]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 5 (REPEAT CONJ_TAC),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,311,324,331,360,408;
                            !x.
                                ~(x INTER
                                  {x | real_le (x$k) (real_of_num 0)} =
                                  {})
                                ==> ~(x = j)
                                ==> x IN d1
                                ==> compact
                                    (x INTER
                                     {x | real_le (x$k) (real_of_num 0)}) [410]
                            proof
                              let x be real^N->bool;
                              assume ~(x INTER
                                       {x | real_le (x$k)
                                            (real_of_num 0)} =
                                       {}) [411];
                              assume ~(x = j) [412];
                              assume x IN d1 [413];
                              compact x [414]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [division_of; COMPACT_INTERVAL]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,413,412,411;
                              compact x /\
                              closed
                              {(x :real^N) | real_le ((x :real^N)$k)
                                             (real_of_num 0)} [415]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CLOSED_HALFSPACE_COMPONENT_LE; CLOSED_HALFSPACE_COMPONENT_GE]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,413,412,411,414;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COMPACT_INTER_CLOSED),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,413,412,411,415;
                            !x.
                                x IN d1
                                ==> ~(x = j)
                                ==> ~(x INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)} =
                                      {})
                                ==> compact
                                    (x INTER
                                     {x | real_le (x$k) (real_of_num 0)}) [416]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,410;
                            !t.
                                t IN
                                {t | t IN
                                     IMAGE
                                     (\l.
                                          l INTER
                                          {x | real_le (x$k)
                                               (real_of_num 0)})
                                     (d1 DELETE j) /\
                                     ~(t = {})}
                                ==> compact t [417]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMP_CONJ; IN_ELIM_THM; FORALL_IN_IMAGE; IN_DELETE]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,416;
                            FINITE
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)})
                                 (d1 DELETE j) /\
                                 ~(t = {})} /\
                            (!t.
                                 t IN
                                 {t | t IN
                                      IMAGE
                                      (\l.
                                           l INTER
                                           {x | real_le (x$k)
                                                (real_of_num 0)})
                                      (d1 DELETE j) /\
                                      ~(t = {})}
                                 ==> compact t) [418]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_RESTRICT; FINITE_IMAGE; FINITE_DELETE]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,417;
                            FINITE
                            {l INTER
                             {x | real_le (x$k) (real_of_num 0)} | l | 
                            l IN d1 DELETE j /\
                            ~(l INTER
                              {x | real_le (x$k) (real_of_num 0)} =
                              {})} /\
                            (!t.
                                 t IN
                                 {l INTER
                                  {x | real_le (x$k) (real_of_num 0)} | l | 
                                 l IN d1 DELETE j /\
                                 ~(l INTER
                                   {x | real_le (x$k) (real_of_num 0)} =
                                   {})}
                                 ==> compact t) [419]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [SET_RULE
     (parse_term
        "{f x |x| x IN s /\\ ~(f x = a)} =\n                               {t | t IN IMAGE f s /\\ ~(t = a)}")]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,418;
                            FINITE dl /\ (!t. t IN dl ==> compact t) [420]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["dl"; "dr"]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,419;
                            compact (UNIONS dl) [421]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COMPACT_UNIONS),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,420;
                            !x.
                                ~(x INTER
                                  {x | real_ge (x$k) (real_of_num 0)} =
                                  {})
                                ==> ~(x = i)
                                ==> x IN d1
                                ==> compact
                                    (x INTER
                                     {x | real_ge (x$k) (real_of_num 0)}) [422]
                            proof
                              let x be real^N->bool;
                              assume ~(x INTER
                                       {x | real_ge (x$k)
                                            (real_of_num 0)} =
                                       {}) [423];
                              assume ~(x = i) [424];
                              assume x IN d1 [425];
                              compact x [426]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [division_of; COMPACT_INTERVAL]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,425,424,423;
                              compact x /\
                              closed
                              {(x :real^N) | real_ge ((x :real^N)$k)
                                             (real_of_num 0)} [427]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CLOSED_HALFSPACE_COMPONENT_LE; CLOSED_HALFSPACE_COMPONENT_GE]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,425,424,423,426;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COMPACT_INTER_CLOSED),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,425,424,423,427;
                            !x.
                                x IN d1
                                ==> ~(x = i)
                                ==> ~(x INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)} =
                                      {})
                                ==> compact
                                    (x INTER
                                     {x | real_ge (x$k) (real_of_num 0)}) [428]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,422;
                            !t.
                                t IN
                                {t | t IN
                                     IMAGE
                                     (\l.
                                          l INTER
                                          {x | real_ge (x$k)
                                               (real_of_num 0)})
                                     (d1 DELETE i) /\
                                     ~(t = {})}
                                ==> compact t [429]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMP_CONJ; IN_ELIM_THM; FORALL_IN_IMAGE; IN_DELETE]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,428;
                            FINITE
                            {t | t IN
                                 IMAGE
                                 (\l.
                                      l INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)})
                                 (d1 DELETE i) /\
                                 ~(t = {})} /\
                            (!t.
                                 t IN
                                 {t | t IN
                                      IMAGE
                                      (\l.
                                           l INTER
                                           {x | real_ge (x$k)
                                                (real_of_num 0)})
                                      (d1 DELETE i) /\
                                      ~(t = {})}
                                 ==> compact t) [430]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_RESTRICT; FINITE_IMAGE; FINITE_DELETE]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,429;
                            FINITE
                            {l INTER
                             {x | real_ge (x$k) (real_of_num 0)} | l | 
                            l IN d1 DELETE i /\
                            ~(l INTER
                              {x | real_ge (x$k) (real_of_num 0)} =
                              {})} /\
                            (!t.
                                 t IN
                                 {l INTER
                                  {x | real_ge (x$k) (real_of_num 0)} | l | 
                                 l IN d1 DELETE i /\
                                 ~(l INTER
                                   {x | real_ge (x$k) (real_of_num 0)} =
                                   {})}
                                 ==> compact t) [431]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [SET_RULE
     (parse_term
        "{f x |x| x IN s /\\ ~(f x = a)} =\n                               {t | t IN IMAGE f s /\\ ~(t = a)}")]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,430;
                            FINITE dr /\ (!t. t IN dr ==> compact t) [432]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["dl"; "dr"]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,431;
                            compact (UNIONS dr) [433]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COMPACT_UNIONS),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,432;
                            compact (UNIONS dl) /\ compact (UNIONS dr) [434]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,421,433;
                            compact (UNIONS dr)
                            ==> compact (UNIONS dl)
                            ==> real_le
                                (real_add
                                 (root (dimindex (:N))
                                 (measure (UNIONS dl)))
                                (root (dimindex (:N))
                                (measure
                                (t INTER
                                 {x | real_le (x$k) (real_of_num 0)}))))
                                (root (dimindex (:N))
                                (measure
                                {vector_add x y | x IN UNIONS dl /\
                                                  y IN
                                                  t INTER
                                                  {x | real_le (x$k)
                                                       (real_of_num 0)}})) /\
                                real_le
                                (real_add
                                 (root (dimindex (:N))
                                 (measure (UNIONS dr)))
                                (root (dimindex (:N))
                                (measure
                                (t INTER
                                 {x | real_le (real_of_num 0) (x$k)}))))
                                (root (dimindex (:N))
                                (measure
                                {vector_add x y | x IN UNIONS dr /\
                                                  y IN
                                                  t INTER
                                                  {x | real_le
                                                       (real_of_num 0)
                                                       (x$k)}}))
                            ==> real_le
                                (real_pow
                                 (real_add
                                  (root (dimindex (:N)) (measure s))
                                 (root (dimindex (:N)) (measure t)))
                                (dimindex (:N)))
                                (real_add
                                 (measure
                                 {vector_add x y | x IN UNIONS dl /\
                                                   y IN
                                                   t INTER
                                                   {x | real_le (x$k)
                                                        (real_of_num 0)}})
                                (measure
                                {vector_add x y | x IN UNIONS dr /\
                                                  y IN
                                                  t INTER
                                                  {x | real_le
                                                       (real_of_num 0)
                                                       (x$k)}})) [435]
                            proof
                              assume compact (UNIONS dr) [436];
                              assume compact (UNIONS dl) [437];
                              measurable (UNIONS dl) /\
                              measurable (UNIONS dr) [438]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [MEASURABLE_COMPACT]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436;
                              measurable (UNIONS dr)
                              ==> measurable (UNIONS dl)
                              ==> real_le
                                  (real_add
                                   (root (dimindex (:N))
                                   (measure (UNIONS dl)))
                                  (root (dimindex (:N))
                                  (measure
                                  (t INTER
                                   {x | real_le (x$k) (real_of_num 0)}))))
                                  (root (dimindex (:N))
                                  (measure
                                  {vector_add x y | x IN UNIONS dl /\
                                                    y IN
                                                    t INTER
                                                    {x | real_le (x$k)
                                                         (real_of_num 0)}})) /\
                                  real_le
                                  (real_add
                                   (root (dimindex (:N))
                                   (measure (UNIONS dr)))
                                  (root (dimindex (:N))
                                  (measure
                                  (t INTER
                                   {x | real_le (real_of_num 0) (x$k)}))))
                                  (root (dimindex (:N))
                                  (measure
                                  {vector_add x y | x IN UNIONS dr /\
                                                    y IN
                                                    t INTER
                                                    {x | real_le
                                                         (real_of_num 0)
                                                         (x$k)}}))
                              ==> real_le
                                  (real_pow
                                   (real_add
                                    (root (dimindex (:N)) (measure s))
                                   (root (dimindex (:N)) (measure t)))
                                  (dimindex (:N)))
                                  (real_add
                                   (measure
                                   {vector_add x y | x IN UNIONS dl /\
                                                     y IN
                                                     t INTER
                                                     {x | real_le (x$k)
                                                          (real_of_num 0)}})
                                  (measure
                                  {vector_add x y | x IN UNIONS dr /\
                                                    y IN
                                                    t INTER
                                                    {x | real_le
                                                         (real_of_num 0)
                                                         (x$k)}})) [439]
                              proof
                                assume measurable (UNIONS dr) [440];
                                assume measurable (UNIONS dl) [441];
                                compact t [442]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ELEMENTARY_COMPACT]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440;
                                compact t /\
                                closed
                                {(x :real^N) | real_le ((x :real^N)$k)
                                               (real_of_num 0)} [443]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [REAL_ARITH (parse_term "&0 <= x <=> x >= &0");
  CLOSED_HALFSPACE_COMPONENT_LE;
  CLOSED_HALFSPACE_COMPONENT_GE]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,442;
                                compact
                                (t INTER
                                 {x | real_le (x$k) (real_of_num 0)}) [444]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COMPACT_INTER_CLOSED),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,443;
                                compact (UNIONS dl) /\
                                compact
                                (t INTER
                                 {x | real_le (x$k) (real_of_num 0)}) [445]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,444;
                                compact
                                {vector_add x y | x IN UNIONS dl /\
                                                  y IN
                                                  t INTER
                                                  {x | real_le (x$k)
                                                       (real_of_num 0)}} [446]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COMPACT_SUMS),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,445;
                                measurable
                                {vector_add x y | x IN UNIONS dl /\
                                                  y IN
                                                  t INTER
                                                  {x | real_le (x$k)
                                                       (real_of_num 0)}} [447]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MEASURABLE_COMPACT),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,446;
                                compact t /\
                                closed
                                {(x :real^N) | real_le (real_of_num 0)
                                               ((x :real^N)$k)} [448]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [REAL_ARITH (parse_term "&0 <= x <=> x >= &0");
  CLOSED_HALFSPACE_COMPONENT_LE;
  CLOSED_HALFSPACE_COMPONENT_GE]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,442;
                                compact
                                (t INTER
                                 {x | real_le (real_of_num 0) (x$k)}) [449]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COMPACT_INTER_CLOSED),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,448;
                                compact (UNIONS dr) /\
                                compact
                                (t INTER
                                 {x | real_le (real_of_num 0) (x$k)}) [450]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,449;
                                compact
                                {vector_add x y | x IN UNIONS dr /\
                                                  y IN
                                                  t INTER
                                                  {x | real_le
                                                       (real_of_num 0)
                                                       (x$k)}} [451]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COMPACT_SUMS),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,450;
                                measurable
                                {vector_add x y | x IN UNIONS dr /\
                                                  y IN
                                                  t INTER
                                                  {x | real_le
                                                       (real_of_num 0)
                                                       (x$k)}} [452]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MEASURABLE_COMPACT),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,451;
                                measurable
                                {vector_add x y | x IN UNIONS dl /\
                                                  y IN
                                                  t INTER
                                                  {x | real_le (x$k)
                                                       (real_of_num 0)}} /\
                                measurable
                                {vector_add x y | x IN UNIONS dr /\
                                                  y IN
                                                  t INTER
                                                  {x | real_le
                                                       (real_of_num 0)
                                                       (x$k)}} [453]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,447,452;
                                measurable
                                {vector_add x y | x IN UNIONS dr /\
                                                  y IN
                                                  t INTER
                                                  {x | real_le
                                                       (real_of_num 0)
                                                       (x$k)}}
                                ==> measurable
                                    {vector_add x y | x IN UNIONS dl /\
                                                      y IN
                                                      t INTER
                                                      {x | real_le
                                                           (x$k)
                                                           (real_of_num 0)}}
                                ==> real_le
                                    (real_add
                                     (root (dimindex (:N))
                                     (measure (UNIONS dl)))
                                    (root (dimindex (:N))
                                    (measure
                                    (t INTER
                                     {x | real_le (x$k) (real_of_num 0)}))))
                                    (root (dimindex (:N))
                                    (measure
                                    {vector_add x y | x IN UNIONS dl /\
                                                      y IN
                                                      t INTER
                                                      {x | real_le
                                                           (x$k)
                                                           (real_of_num 0)}})) /\
                                    real_le
                                    (real_add
                                     (root (dimindex (:N))
                                     (measure (UNIONS dr)))
                                    (root (dimindex (:N))
                                    (measure
                                    (t INTER
                                     {x | real_le (real_of_num 0) (x$k)}))))
                                    (root (dimindex (:N))
                                    (measure
                                    {vector_add x y | x IN UNIONS dr /\
                                                      y IN
                                                      t INTER
                                                      {x | real_le
                                                           (real_of_num 0)
                                                           (x$k)}}))
                                ==> real_le
                                    (real_pow
                                     (real_add
                                      (root (dimindex (:N))
                                      (measure s))
                                     (root (dimindex (:N)) (measure t)))
                                    (dimindex (:N)))
                                    (real_add
                                     (measure
                                     {vector_add x y | x IN UNIONS dl /\
                                                       y IN
                                                       t INTER
                                                       {x | real_le
                                                            (x$k)
                                                            (real_of_num 0)}})
                                    (measure
                                    {vector_add x y | x IN UNIONS dr /\
                                                      y IN
                                                      t INTER
                                                      {x | real_le
                                                           (real_of_num 0)
                                                           (x$k)}})) [454]
                                proof
                                  assume measurable
                                         {vector_add x y | x IN
                                                           UNIONS dr /\
                                                           y IN
                                                           t INTER
                                                           {x | 
                                                           real_le
                                                           (real_of_num 0)
                                                           (x$k)}} [455];
                                  assume measurable
                                         {vector_add x y | x IN
                                                           UNIONS dl /\
                                                           y IN
                                                           t INTER
                                                           {x | 
                                                           real_le
                                                           (x$k)
                                                           (real_of_num 0)}} [456];
                                  measurable
                                  {vector_add x y | x IN UNIONS dr /\
                                                    y IN
                                                    t INTER
                                                    {x | real_le
                                                         (real_of_num 0)
                                                         (x$k)}}
                                  ==> measurable
                                      {vector_add x y | x IN UNIONS dl /\
                                                        y IN
                                                        t INTER
                                                        {x | real_le
                                                             (x$k)
                                                             (real_of_num 0)}}
                                  ==> measurable (UNIONS dr)
                                  ==> measurable (UNIONS dl)
                                  ==> compact (UNIONS dr)
                                  ==> compact (UNIONS dl)
                                  ==> real_lt (real_of_num 0)
                                      (measure
                                      (s INTER
                                       {x | real_le (real_of_num 0)
                                            (x$k)}))
                                  ==> real_lt (real_of_num 0)
                                      (measure
                                      (s INTER
                                       {x | real_le (x$k)
                                            (real_of_num 0)}))
                                  ==> {l INTER
                                       {x | real_le (real_of_num 0)
                                            (x$k)} | l | l IN
                                                         d1 DELETE i /\
                                                         ~(l INTER
                                                           {x | 
                                                           real_le
                                                           (real_of_num 0)
                                                           (x$k)} =
                                                           {})} =
                                      dr
                                  ==> {l INTER
                                       {x | real_le (x$k)
                                            (real_of_num 0)} | l | 
                                      l IN d1 DELETE j /\
                                      ~(l INTER
                                        {x | real_le (x$k)
                                             (real_of_num 0)} =
                                        {})} =
                                      dl
                                  ==> FINITE d2
                                  ==> FINITE d1
                                  ==> real_lt (real_of_num 0)
                                      (measure t)
                                  ==> real_lt (real_of_num 0)
                                      (measure s)
                                  ==> measurable
                                      {vector_add x y | x IN s /\
                                                        y IN t}
                                  ==> measurable t
                                  ==> measurable s
                                  ==> d2 division_of t
                                  ==> d1 division_of s
                                  ==> ~negligible t
                                  ==> ~negligible s
                                  ==> ~(t = {})
                                  ==> ~(s = {})
                                  ==> real_div
                                      (measure
                                      (t INTER
                                       {x | real_le (real_of_num 0)
                                            (x$k)}))
                                      (measure t) =
                                      real_div
                                      (measure
                                      (s INTER
                                       {x | real_le (real_of_num 0)
                                            (x$k)}))
                                      (measure s)
                                  ==> real_div
                                      (measure
                                      (t INTER
                                       {x | real_le (x$k)
                                            (real_of_num 0)}))
                                      (measure t) =
                                      real_div
                                      (measure
                                      (s INTER
                                       {x | real_le (x$k)
                                            (real_of_num 0)}))
                                      (measure s)
                                  ==> ~negligible j
                                  ==> j SUBSET
                                      {x | real_le (real_of_num 0)
                                           (x$k)}
                                  ==> UNIONS d1 DIFF
                                      UNIONS (d1 DELETE j) SUBSET
                                      {x | real_le (real_of_num 0)
                                           (x$k)} [457]
                                  proof
                                    assume measurable
                                           {vector_add x y | x IN
                                                             UNIONS dr /\
                                                             y IN
                                                             t INTER
                                                             {x | 
                                                             real_le
                                                             (real_of_num 0)
                                                             (x$k)}} [458];
                                    assume measurable
                                           {vector_add x y | x IN
                                                             UNIONS dl /\
                                                             y IN
                                                             t INTER
                                                             {x | 
                                                             real_le
                                                             (x$k)
                                                             (real_of_num 0)}} [459];
                                    assume measurable (UNIONS dr) [460];
                                    assume measurable (UNIONS dl) [461];
                                    assume compact (UNIONS dr) [462];
                                    assume compact (UNIONS dl) [463];
                                    assume real_lt (real_of_num 0)
                                           (measure
                                           (s INTER
                                            {x | real_le
                                                 (real_of_num 0)
                                                 (x$k)})) [464];
                                    assume real_lt (real_of_num 0)
                                           (measure
                                           (s INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)})) [465];
                                    assume {l INTER
                                            {x | real_le
                                                 (real_of_num 0)
                                                 (x$k)} | l | l IN
                                                              d1 DELETE
                                                              i /\
                                                              ~
                                                              (l INTER
                                                              {x | 
                                                              real_le
                                                              (real_of_num 0)
                                                              (x$k)} =
                                                              {})} =
                                           dr [466];
                                    assume {l INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)} | l | 
                                           l IN d1 DELETE j /\
                                           ~(l INTER
                                             {x | real_le (x$k)
                                                  (real_of_num 0)} =
                                             {})} =
                                           dl [467];
                                    assume FINITE d2 [468];
                                    assume FINITE d1 [469];
                                    assume real_lt (real_of_num 0)
                                           (measure t) [470];
                                    assume real_lt (real_of_num 0)
                                           (measure s) [471];
                                    assume measurable
                                           {vector_add x y | x IN s /\
                                                             y IN t} [472];
                                    assume measurable t [473];
                                    assume measurable s [474];
                                    assume d2 division_of t [475];
                                    assume d1 division_of s [476];
                                    assume ~negligible t [477];
                                    assume ~negligible s [478];
                                    assume ~(t = {}) [479];
                                    assume ~(s = {}) [480];
                                    assume real_div
                                           (measure
                                           (t INTER
                                            {x | real_le
                                                 (real_of_num 0)
                                                 (x$k)}))
                                           (measure t) =
                                           real_div
                                           (measure
                                           (s INTER
                                            {x | real_le
                                                 (real_of_num 0)
                                                 (x$k)}))
                                           (measure s) [481];
                                    assume real_div
                                           (measure
                                           (t INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)}))
                                           (measure t) =
                                           real_div
                                           (measure
                                           (s INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)}))
                                           (measure s) [482];
                                    assume ~negligible j [483];
                                    assume j SUBSET
                                           {x | real_le (real_of_num 0)
                                                (x$k)} [484];
                                    UNIONS d1 DIFF UNIONS (d1 DELETE j) SUBSET
                                    j [485]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SET_TAC []),131,130,129,128,127,126,125,124,484,483,482,481,480,479,478,477,476,475,474,473,472,471,470,469,468,467,466,465,464,463,462,461,460,459,458;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) MATCH_MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ_ALT] SUBSET_TRANS)))),131,130,129,128,127,126,125,124,484,483,482,481,480,479,478,477,476,475,474,473,472,471,470,469,468,467,466,465,464,463,462,461,460,459,458,485;
                                  UNIONS d1 DIFF UNIONS (d1 DELETE j) SUBSET
                                  {x | real_le (real_of_num 0) (x$k)} [486]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [real_ge])),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,457;
                                  (UNIONS d1 DIFF UNIONS (d1 DELETE j)) INTER
                                  {x | real_le (x$k) (real_of_num 0)} SUBSET
                                  {x | real_le (x$k) (real_of_num 0)} INTER
                                  {x | real_le (real_of_num 0) (x$k)} [487]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE (parse_term "s SUBSET t ==> s INTER u SUBSET u INTER t"))),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,486;
                                  (UNIONS d1 DIFF UNIONS (d1 DELETE j)) INTER
                                  {x | real_le (x$k) (real_of_num 0)} SUBSET
                                  {x | x$k = (real_of_num 0)} [488]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [GSYM REAL_LE_ANTISYM;
  real_ge;
  SET_RULE (parse_term "{x | P x /\\ Q x} = {x | P x} INTER {x | Q x}")]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,487;
                                  UNIONS (d1 DELETE j) INTER
                                  {x | real_le (x$k) (real_of_num 0)} SUBSET
                                  s INTER
                                  {x | real_le (x$k) (real_of_num 0)} /\
                                  (s DIFF UNIONS (d1 DELETE j)) INTER
                                  {x | real_le (x$k) (real_of_num 0)} SUBSET
                                  {x | x$k = (real_of_num 0)} [489]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (thenl_
  (then_
     (thenl_
        (SUBGOAL_THEN (parse_term "s:real^N->bool = UNIONS d1") SUBST1_TAC)
        [ASM_MESON_TAC [division_of]; ALL_TAC]) CONJ_TAC)
  [SET_TAC []; ALL_TAC]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,488;
                                  UNIONS (d1 DELETE j) INTER
                                  {x | real_le (x$k) (real_of_num 0)} SUBSET
                                  s INTER
                                  {x | real_le (x$k) (real_of_num 0)} /\
                                  s INTER
                                  {x | real_le (x$k) (real_of_num 0)} DIFF
                                  UNIONS (d1 DELETE j) INTER
                                  {x | real_le (x$k) (real_of_num 0)} SUBSET
                                  {x | x$k = (real_of_num 0)} [490]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [SET_RULE (parse_term "s INTER u DIFF t INTER u = (s DIFF t) INTER u")]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,489;
                                  UNIONS (d1 DELETE j) INTER
                                  {x | real_le (x$k) (real_of_num 0)} DIFF
                                  s INTER
                                  {x | real_le (x$k) (real_of_num 0)} UNION
                                  s INTER
                                  {x | real_le (x$k) (real_of_num 0)} DIFF
                                  UNIONS (d1 DELETE j) INTER
                                  {x | real_le (x$k) (real_of_num 0)} SUBSET
                                  {x | x$k = (real_of_num 0)} [491]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE
     (parse_term
        "s SUBSET t /\\ t DIFF s SUBSET u\n      ==> (s DIFF t UNION t DIFF s) SUBSET u"))),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,490;
                                  negligible
                                  {(x :real^N) | (x :real^N)$k =
                                                 (real_of_num 0)} /\
                                  UNIONS (d1 DELETE j) INTER
                                  {(x :real^N) | real_le
                                                 ((x :real^N)$k)
                                                 (real_of_num 0)} DIFF
                                  s INTER
                                  {(x :real^N) | real_le
                                                 ((x :real^N)$k)
                                                 (real_of_num 0)} UNION
                                  s INTER
                                  {(x :real^N) | real_le
                                                 ((x :real^N)$k)
                                                 (real_of_num 0)} DIFF
                                  UNIONS (d1 DELETE j) INTER
                                  {(x :real^N) | real_le
                                                 ((x :real^N)$k)
                                                 (real_of_num 0)} SUBSET
                                  {(x :real^N) | (x :real^N)$k =
                                                 (real_of_num 0)} [492]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [NEGLIGIBLE_STANDARD_HYPERPLANE]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,491;
                                  ?s'.
                                      negligible s' /\
                                      UNIONS (d1 DELETE j) INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)} DIFF
                                      s INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)} UNION
                                      s INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)} DIFF
                                      UNIONS (d1 DELETE j) INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)} SUBSET
                                      s' [493]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "{x:real^N | x$k = &0}")),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,492;
                                  negligible
                                  (UNIONS (d1 DELETE j) INTER
                                   {x | real_le (x$k) (real_of_num 0)} DIFF
                                   s INTER
                                   {x | real_le (x$k) (real_of_num 0)} UNION
                                   s INTER
                                   {x | real_le (x$k) (real_of_num 0)} DIFF
                                   UNIONS (d1 DELETE j) INTER
                                   {x | real_le (x$k) (real_of_num 0)}) [494]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NEGLIGIBLE_SUBSET),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,493;
                                  measure
                                  (UNIONS (d1 DELETE j) INTER
                                   {x | real_le (x$k) (real_of_num 0)}) =
                                  measure
                                  (s INTER
                                   {x | real_le (x$k) (real_of_num 0)}) [495]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MEASURE_NEGLIGIBLE_SYMDIFF),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,494;
                                  measure
                                  (UNIONS
                                  (IMAGE
                                   (\l.
                                        l INTER
                                        {x | real_le (x$k)
                                             (real_of_num 0)})
                                  (d1 DELETE j))) =
                                  measure
                                  (s INTER
                                   {x | real_le (x$k) (real_of_num 0)}) [496]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM SIMPLE_IMAGE; GSYM INTER_UNIONS]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,495;
                                  measure
                                  (UNIONS
                                  ({} INSERT
                                   IMAGE
                                   (\l.
                                        l INTER
                                        {x | real_le (x$k)
                                             (real_of_num 0)})
                                   (d1 DELETE j))) =
                                  measure
                                  (s INTER
                                   {x | real_le (x$k) (real_of_num 0)}) [497]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [UNIONS_INSERT; UNION_EMPTY]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,496;
                                  measure
                                  (UNIONS
                                  ({} INSERT
                                   (IMAGE
                                    (\l.
                                         l INTER
                                         {x | real_le (x$k)
                                              (real_of_num 0)})
                                    (d1 DELETE j) DELETE
                                    {}))) =
                                  measure
                                  (s INTER
                                   {x | real_le (x$k) (real_of_num 0)}) [498]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SET_RULE (parse_term "x INSERT (s DELETE x) = x INSERT s")]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,497;
                                  measure
                                  ({} UNION
                                   UNIONS
                                   (IMAGE
                                    (\l.
                                         l INTER
                                         {x | real_le (x$k)
                                              (real_of_num 0)})
                                    (d1 DELETE j) DELETE
                                    {})) =
                                  measure
                                  (s INTER
                                   {x | real_le (x$k) (real_of_num 0)}) [499]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM UNIONS_INSERT]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,498;
                                  measure
                                  (UNIONS
                                  (IMAGE
                                   (\l.
                                        l INTER
                                        {x | real_le (x$k)
                                             (real_of_num 0)})
                                   (d1 DELETE j) DELETE
                                   {})) =
                                  measure
                                  (s INTER
                                   {x | real_le (x$k) (real_of_num 0)}) [500]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV)
  [SET_RULE (parse_term "s = {} UNION s")]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,499;
                                  measurable
                                  {vector_add x y | x IN UNIONS dr /\
                                                    y IN
                                                    t INTER
                                                    {x | real_le
                                                         (real_of_num 0)
                                                         (x$k)}}
                                  ==> measurable
                                      {vector_add x y | x IN UNIONS dl /\
                                                        y IN
                                                        t INTER
                                                        {x | real_le
                                                             (x$k)
                                                             (real_of_num 0)}}
                                  ==> measurable (UNIONS dr)
                                  ==> measurable (UNIONS dl)
                                  ==> compact (UNIONS dr)
                                  ==> compact (UNIONS dl)
                                  ==> real_lt (real_of_num 0)
                                      (measure
                                      (s INTER
                                       {x | real_le (real_of_num 0)
                                            (x$k)}))
                                  ==> real_lt (real_of_num 0)
                                      (measure
                                      (s INTER
                                       {x | real_le (x$k)
                                            (real_of_num 0)}))
                                  ==> {l INTER
                                       {x | real_le (real_of_num 0)
                                            (x$k)} | l | l IN
                                                         d1 DELETE i /\
                                                         ~(l INTER
                                                           {x | 
                                                           real_le
                                                           (real_of_num 0)
                                                           (x$k)} =
                                                           {})} =
                                      dr
                                  ==> {l INTER
                                       {x | real_le (x$k)
                                            (real_of_num 0)} | l | 
                                      l IN d1 DELETE j /\
                                      ~(l INTER
                                        {x | real_le (x$k)
                                             (real_of_num 0)} =
                                        {})} =
                                      dl
                                  ==> FINITE d2
                                  ==> FINITE d1
                                  ==> real_lt (real_of_num 0)
                                      (measure t)
                                  ==> real_lt (real_of_num 0)
                                      (measure s)
                                  ==> measurable
                                      {vector_add x y | x IN s /\
                                                        y IN t}
                                  ==> measurable t
                                  ==> measurable s
                                  ==> d2 division_of t
                                  ==> d1 division_of s
                                  ==> ~negligible t
                                  ==> ~negligible s
                                  ==> ~(t = {})
                                  ==> ~(s = {})
                                  ==> real_div
                                      (measure
                                      (t INTER
                                       {x | real_le (real_of_num 0)
                                            (x$k)}))
                                      (measure t) =
                                      real_div
                                      (measure
                                      (s INTER
                                       {x | real_le (real_of_num 0)
                                            (x$k)}))
                                      (measure s)
                                  ==> real_div
                                      (measure
                                      (t INTER
                                       {x | real_le (x$k)
                                            (real_of_num 0)}))
                                      (measure t) =
                                      real_div
                                      (measure
                                      (s INTER
                                       {x | real_le (x$k)
                                            (real_of_num 0)}))
                                      (measure s)
                                  ==> ~negligible j
                                  ==> j SUBSET
                                      {x | real_le (real_of_num 0)
                                           (x$k)}
                                  ==> UNIONS d1 DIFF
                                      UNIONS (d1 DELETE i) SUBSET
                                      {x | real_le (x$k)
                                           (real_of_num 0)} [501]
                                  proof
                                    assume measurable
                                           {vector_add x y | x IN
                                                             UNIONS dr /\
                                                             y IN
                                                             t INTER
                                                             {x | 
                                                             real_le
                                                             (real_of_num 0)
                                                             (x$k)}} [502];
                                    assume measurable
                                           {vector_add x y | x IN
                                                             UNIONS dl /\
                                                             y IN
                                                             t INTER
                                                             {x | 
                                                             real_le
                                                             (x$k)
                                                             (real_of_num 0)}} [503];
                                    assume measurable (UNIONS dr) [504];
                                    assume measurable (UNIONS dl) [505];
                                    assume compact (UNIONS dr) [506];
                                    assume compact (UNIONS dl) [507];
                                    assume real_lt (real_of_num 0)
                                           (measure
                                           (s INTER
                                            {x | real_le
                                                 (real_of_num 0)
                                                 (x$k)})) [508];
                                    assume real_lt (real_of_num 0)
                                           (measure
                                           (s INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)})) [509];
                                    assume {l INTER
                                            {x | real_le
                                                 (real_of_num 0)
                                                 (x$k)} | l | l IN
                                                              d1 DELETE
                                                              i /\
                                                              ~
                                                              (l INTER
                                                              {x | 
                                                              real_le
                                                              (real_of_num 0)
                                                              (x$k)} =
                                                              {})} =
                                           dr [510];
                                    assume {l INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)} | l | 
                                           l IN d1 DELETE j /\
                                           ~(l INTER
                                             {x | real_le (x$k)
                                                  (real_of_num 0)} =
                                             {})} =
                                           dl [511];
                                    assume FINITE d2 [512];
                                    assume FINITE d1 [513];
                                    assume real_lt (real_of_num 0)
                                           (measure t) [514];
                                    assume real_lt (real_of_num 0)
                                           (measure s) [515];
                                    assume measurable
                                           {vector_add x y | x IN s /\
                                                             y IN t} [516];
                                    assume measurable t [517];
                                    assume measurable s [518];
                                    assume d2 division_of t [519];
                                    assume d1 division_of s [520];
                                    assume ~negligible t [521];
                                    assume ~negligible s [522];
                                    assume ~(t = {}) [523];
                                    assume ~(s = {}) [524];
                                    assume real_div
                                           (measure
                                           (t INTER
                                            {x | real_le
                                                 (real_of_num 0)
                                                 (x$k)}))
                                           (measure t) =
                                           real_div
                                           (measure
                                           (s INTER
                                            {x | real_le
                                                 (real_of_num 0)
                                                 (x$k)}))
                                           (measure s) [525];
                                    assume real_div
                                           (measure
                                           (t INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)}))
                                           (measure t) =
                                           real_div
                                           (measure
                                           (s INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)}))
                                           (measure s) [526];
                                    assume ~negligible j [527];
                                    assume j SUBSET
                                           {x | real_le (real_of_num 0)
                                                (x$k)} [528];
                                    UNIONS d1 DIFF UNIONS (d1 DELETE i) SUBSET
                                    i [529]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SET_TAC []),131,130,129,128,127,126,125,124,528,527,526,525,524,523,522,521,520,519,518,517,516,515,514,513,512,511,510,509,508,507,506,505,504,503,502;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) MATCH_MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ_ALT] SUBSET_TRANS)))),131,130,129,128,127,126,125,124,528,527,526,525,524,523,522,521,520,519,518,517,516,515,514,513,512,511,510,509,508,507,506,505,504,503,502,529;
                                  UNIONS d1 DIFF UNIONS (d1 DELETE i) SUBSET
                                  {x | real_le (x$k) (real_of_num 0)} [530]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [real_ge])),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,501;
                                  (UNIONS d1 DIFF UNIONS (d1 DELETE i)) INTER
                                  {x | real_le (real_of_num 0) (x$k)} SUBSET
                                  {x | real_le (x$k) (real_of_num 0)} INTER
                                  {x | real_le (real_of_num 0) (x$k)} [531]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE (parse_term "s SUBSET t ==> s INTER u SUBSET t INTER u"))),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,530;
                                  (UNIONS d1 DIFF UNIONS (d1 DELETE i)) INTER
                                  {x | real_ge (x$k) (real_of_num 0)} SUBSET
                                  {x | x$k = (real_of_num 0)} [532]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [GSYM REAL_LE_ANTISYM;
  real_ge;
  SET_RULE (parse_term "{x | P x /\\ Q x} = {x | P x} INTER {x | Q x}")]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,531;
                                  UNIONS (d1 DELETE i) INTER
                                  {x | real_ge (x$k) (real_of_num 0)} SUBSET
                                  s INTER
                                  {x | real_ge (x$k) (real_of_num 0)} /\
                                  (s DIFF UNIONS (d1 DELETE i)) INTER
                                  {x | real_ge (x$k) (real_of_num 0)} SUBSET
                                  {x | x$k = (real_of_num 0)} [533]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (thenl_
  (then_
     (thenl_
        (SUBGOAL_THEN (parse_term "s:real^N->bool = UNIONS d1") SUBST1_TAC)
        [ASM_MESON_TAC [division_of]; ALL_TAC]) CONJ_TAC)
  [SET_TAC []; ALL_TAC]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,532;
                                  UNIONS (d1 DELETE i) INTER
                                  {x | real_ge (x$k) (real_of_num 0)} SUBSET
                                  s INTER
                                  {x | real_ge (x$k) (real_of_num 0)} /\
                                  s INTER
                                  {x | real_ge (x$k) (real_of_num 0)} DIFF
                                  UNIONS (d1 DELETE i) INTER
                                  {x | real_ge (x$k) (real_of_num 0)} SUBSET
                                  {x | x$k = (real_of_num 0)} [534]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [SET_RULE (parse_term "s INTER u DIFF t INTER u = (s DIFF t) INTER u")]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,533;
                                  UNIONS (d1 DELETE i) INTER
                                  {x | real_ge (x$k) (real_of_num 0)} DIFF
                                  s INTER
                                  {x | real_ge (x$k) (real_of_num 0)} UNION
                                  s INTER
                                  {x | real_ge (x$k) (real_of_num 0)} DIFF
                                  UNIONS (d1 DELETE i) INTER
                                  {x | real_ge (x$k) (real_of_num 0)} SUBSET
                                  {x | x$k = (real_of_num 0)} [535]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE
     (parse_term
        "s SUBSET t /\\ t DIFF s SUBSET u\n      ==> (s DIFF t UNION t DIFF s) SUBSET u"))),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,534;
                                  negligible
                                  {(x :real^N) | (x :real^N)$k =
                                                 (real_of_num 0)} /\
                                  UNIONS (d1 DELETE i) INTER
                                  {(x :real^N) | real_ge
                                                 ((x :real^N)$k)
                                                 (real_of_num 0)} DIFF
                                  s INTER
                                  {(x :real^N) | real_ge
                                                 ((x :real^N)$k)
                                                 (real_of_num 0)} UNION
                                  s INTER
                                  {(x :real^N) | real_ge
                                                 ((x :real^N)$k)
                                                 (real_of_num 0)} DIFF
                                  UNIONS (d1 DELETE i) INTER
                                  {(x :real^N) | real_ge
                                                 ((x :real^N)$k)
                                                 (real_of_num 0)} SUBSET
                                  {(x :real^N) | (x :real^N)$k =
                                                 (real_of_num 0)} [536]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [NEGLIGIBLE_STANDARD_HYPERPLANE]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,535;
                                  ?s'.
                                      negligible s' /\
                                      UNIONS (d1 DELETE i) INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)} DIFF
                                      s INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)} UNION
                                      s INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)} DIFF
                                      UNIONS (d1 DELETE i) INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)} SUBSET
                                      s' [537]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "{x:real^N | x$k = &0}")),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,536;
                                  negligible
                                  (UNIONS (d1 DELETE i) INTER
                                   {x | real_ge (x$k) (real_of_num 0)} DIFF
                                   s INTER
                                   {x | real_ge (x$k) (real_of_num 0)} UNION
                                   s INTER
                                   {x | real_ge (x$k) (real_of_num 0)} DIFF
                                   UNIONS (d1 DELETE i) INTER
                                   {x | real_ge (x$k) (real_of_num 0)}) [538]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NEGLIGIBLE_SUBSET),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,537;
                                  measure
                                  (UNIONS (d1 DELETE i) INTER
                                   {x | real_ge (x$k) (real_of_num 0)}) =
                                  measure
                                  (s INTER
                                   {x | real_ge (x$k) (real_of_num 0)}) [539]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MEASURE_NEGLIGIBLE_SYMDIFF),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,538;
                                  measure
                                  (UNIONS
                                  (IMAGE
                                   (\l.
                                        l INTER
                                        {x | real_ge (x$k)
                                             (real_of_num 0)})
                                  (d1 DELETE i))) =
                                  measure
                                  (s INTER
                                   {x | real_ge (x$k) (real_of_num 0)}) [540]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM SIMPLE_IMAGE; GSYM INTER_UNIONS]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,539;
                                  measure
                                  (UNIONS
                                  ({} INSERT
                                   IMAGE
                                   (\l.
                                        l INTER
                                        {x | real_ge (x$k)
                                             (real_of_num 0)})
                                   (d1 DELETE i))) =
                                  measure
                                  (s INTER
                                   {x | real_ge (x$k) (real_of_num 0)}) [541]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [UNIONS_INSERT; UNION_EMPTY]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,540;
                                  measure
                                  (UNIONS
                                  ({} INSERT
                                   (IMAGE
                                    (\l.
                                         l INTER
                                         {x | real_ge (x$k)
                                              (real_of_num 0)})
                                    (d1 DELETE i) DELETE
                                    {}))) =
                                  measure
                                  (s INTER
                                   {x | real_ge (x$k) (real_of_num 0)}) [542]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SET_RULE (parse_term "x INSERT (s DELETE x) = x INSERT s")]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,541;
                                  measure
                                  ({} UNION
                                   UNIONS
                                   (IMAGE
                                    (\l.
                                         l INTER
                                         {x | real_ge (x$k)
                                              (real_of_num 0)})
                                    (d1 DELETE i) DELETE
                                    {})) =
                                  measure
                                  (s INTER
                                   {x | real_ge (x$k) (real_of_num 0)}) [543]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM UNIONS_INSERT]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,542;
                                  measure
                                  (UNIONS
                                  (IMAGE
                                   (\l.
                                        l INTER
                                        {x | real_ge (x$k)
                                             (real_of_num 0)})
                                   (d1 DELETE i) DELETE
                                   {})) =
                                  measure
                                  (s INTER
                                   {x | real_ge (x$k) (real_of_num 0)}) [544]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV)
  [SET_RULE (parse_term "s = {} UNION s")]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,543;
                                  measure
                                  (UNIONS
                                  (IMAGE
                                   (\l.
                                        l INTER
                                        {x | real_le (x$k)
                                             (real_of_num 0)})
                                   (d1 DELETE j) DELETE
                                   {})) =
                                  measure
                                  (s INTER
                                   {x | real_le (x$k) (real_of_num 0)}) /\
                                  measure
                                  (UNIONS
                                  (IMAGE
                                   (\l.
                                        l INTER
                                        {x | real_ge (x$k)
                                             (real_of_num 0)})
                                   (d1 DELETE i) DELETE
                                   {})) =
                                  measure
                                  (s INTER
                                   {x | real_ge (x$k) (real_of_num 0)}) [545]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,500,544;
                                  measure
                                  (UNIONS
                                  {t | t IN
                                       IMAGE
                                       (\l.
                                            l INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)})
                                       (d1 DELETE j) /\
                                       ~(t = {})}) =
                                  measure
                                  (s INTER
                                   {x | real_le (x$k) (real_of_num 0)}) /\
                                  measure
                                  (UNIONS
                                  {t | t IN
                                       IMAGE
                                       (\l.
                                            l INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)})
                                       (d1 DELETE i) /\
                                       ~(t = {})}) =
                                  measure
                                  (s INTER
                                   {x | real_ge (x$k) (real_of_num 0)}) [546]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SET_RULE (parse_term "{x | x IN s /\\ ~(x = a)} = s DELETE a")]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,545;
                                  measure
                                  (UNIONS
                                  {l INTER
                                   {x | real_le (x$k) (real_of_num 0)} | l | 
                                  l IN d1 DELETE j /\
                                  ~(l INTER
                                    {x | real_le (x$k) (real_of_num 0)} =
                                    {})}) =
                                  measure
                                  (s INTER
                                   {x | real_le (x$k) (real_of_num 0)}) /\
                                  measure
                                  (UNIONS
                                  {l INTER
                                   {x | real_ge (x$k) (real_of_num 0)} | l | 
                                  l IN d1 DELETE i /\
                                  ~(l INTER
                                    {x | real_ge (x$k) (real_of_num 0)} =
                                    {})}) =
                                  measure
                                  (s INTER
                                   {x | real_ge (x$k) (real_of_num 0)}) [547]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [SET_RULE
     (parse_term
        "{f x |x| x IN s /\\ ~(f x = a)} =\n                               {t | t IN IMAGE f s /\\ ~(t = a)}")]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,546;
                                  measure (UNIONS dl) =
                                  measure
                                  (s INTER
                                   {x | real_le (x$k) (real_of_num 0)}) /\
                                  measure (UNIONS dr) =
                                  measure
                                  (s INTER
                                   {x | real_ge (x$k) (real_of_num 0)}) [548]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["dl"; "dr"]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,547;
                                  real_lt (real_of_num 0)
                                  (root (dimindex (:N))
                                  (measure
                                  (s INTER
                                   {x | real_le (x$k) (real_of_num 0)}))) [549]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [ROOT_POS_LT; DIMINDEX_NONZERO]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455;
                                  real_add
                                  (root (dimindex (:N))
                                  (measure
                                  (s INTER
                                   {x | real_le (x$k) (real_of_num 0)})))
                                  (root (dimindex (:N))
                                  (measure
                                  (t INTER
                                   {x | real_le (x$k) (real_of_num 0)}))) =
                                  real_mul
                                  (root (dimindex (:N))
                                  (measure
                                  (s INTER
                                   {x | real_le (x$k) (real_of_num 0)})))
                                  (real_add (real_of_num 1)
                                  (real_div
                                   (root (dimindex (:N))
                                   (measure
                                   (t INTER
                                    {x | real_le (x$k) (real_of_num 0)})))
                                  (root (dimindex (:N))
                                  (measure
                                  (s INTER
                                   {x | real_le (x$k) (real_of_num 0)}))))) [550]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_FIELD (parse_term "&0 < s ==> s + t = s * (&1 + t / s)"))),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,549;
                                  real_lt (real_of_num 0)
                                  (root (dimindex (:N))
                                  (measure
                                  (s INTER
                                   {x | real_ge (x$k) (real_of_num 0)}))) [551]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [ROOT_POS_LT; DIMINDEX_NONZERO]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455;
                                  real_add
                                  (root (dimindex (:N))
                                  (measure
                                  (s INTER
                                   {x | real_ge (x$k) (real_of_num 0)})))
                                  (root (dimindex (:N))
                                  (measure
                                  (t INTER
                                   {x | real_ge (x$k) (real_of_num 0)}))) =
                                  real_mul
                                  (root (dimindex (:N))
                                  (measure
                                  (s INTER
                                   {x | real_ge (x$k) (real_of_num 0)})))
                                  (real_add (real_of_num 1)
                                  (real_div
                                   (root (dimindex (:N))
                                   (measure
                                   (t INTER
                                    {x | real_ge (x$k) (real_of_num 0)})))
                                  (root (dimindex (:N))
                                  (measure
                                  (s INTER
                                   {x | real_ge (x$k) (real_of_num 0)}))))) [552]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_FIELD (parse_term "&0 < s ==> s + t = s * (&1 + t / s)"))),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,551;
                                  real_add
                                  (root (dimindex (:N))
                                  (measure
                                  (s INTER
                                   {x | real_le (x$k) (real_of_num 0)})))
                                  (root (dimindex (:N))
                                  (measure
                                  (t INTER
                                   {x | real_le (x$k) (real_of_num 0)}))) =
                                  real_mul
                                  (root (dimindex (:N))
                                  (measure
                                  (s INTER
                                   {x | real_le (x$k) (real_of_num 0)})))
                                  (real_add (real_of_num 1)
                                  (real_div
                                   (root (dimindex (:N))
                                   (measure
                                   (t INTER
                                    {x | real_le (x$k) (real_of_num 0)})))
                                  (root (dimindex (:N))
                                  (measure
                                  (s INTER
                                   {x | real_le (x$k) (real_of_num 0)}))))) /\
                                  real_add
                                  (root (dimindex (:N))
                                  (measure
                                  (s INTER
                                   {x | real_ge (x$k) (real_of_num 0)})))
                                  (root (dimindex (:N))
                                  (measure
                                  (t INTER
                                   {x | real_ge (x$k) (real_of_num 0)}))) =
                                  real_mul
                                  (root (dimindex (:N))
                                  (measure
                                  (s INTER
                                   {x | real_ge (x$k) (real_of_num 0)})))
                                  (real_add (real_of_num 1)
                                  (real_div
                                   (root (dimindex (:N))
                                   (measure
                                   (t INTER
                                    {x | real_ge (x$k) (real_of_num 0)})))
                                  (root (dimindex (:N))
                                  (measure
                                  (s INTER
                                   {x | real_ge (x$k) (real_of_num 0)}))))) [553]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,550,552;
                                  real_div
                                  (measure
                                  (t INTER
                                   {x | real_le (x$k) (real_of_num 0)}))
                                  (measure t) =
                                  real_div
                                  (measure
                                  (s INTER
                                   {x | real_le (x$k) (real_of_num 0)}))
                                  (measure s) /\
                                  real_div
                                  (measure
                                  (t INTER
                                   {x | real_ge (x$k) (real_of_num 0)}))
                                  (measure t) =
                                  real_div
                                  (measure
                                  (s INTER
                                   {x | real_ge (x$k) (real_of_num 0)}))
                                  (measure s) /\
                                  real_lt (real_of_num 0)
                                  (measure
                                  (s INTER
                                   {x | real_ge (x$k) (real_of_num 0)})) /\
                                  real_lt (real_of_num 0)
                                  (measure
                                  (s INTER
                                   {x | real_le (x$k) (real_of_num 0)})) /\
                                  real_lt (real_of_num 0) (measure s) /\
                                  real_lt (real_of_num 0) (measure t) [554]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455;
                                  real_div
                                  (measure
                                  (t INTER
                                   {x | real_le (x$k) (real_of_num 0)}))
                                  (measure
                                  (s INTER
                                   {x | real_le (x$k) (real_of_num 0)})) =
                                  real_div (measure t) (measure s) /\
                                  real_div
                                  (measure
                                  (t INTER
                                   {x | real_ge (x$k) (real_of_num 0)}))
                                  (measure
                                  (s INTER
                                   {x | real_ge (x$k) (real_of_num 0)})) =
                                  real_div (measure t) (measure s) [555]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_FIELD
     (parse_term
        "tn / t = sn / s /\\ tp / t = sp / s /\\\n      &0 < sp /\\ &0 < sn /\\ &0 < s /\\ &0 < t\n      ==> tn / sn = t / s /\\ tp / sp = t / s"))),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,554;
                                  !x.
                                      (x IN s /\
                                       real_le (x$k) (real_of_num 0) \/
                                       x IN s /\
                                       real_ge (x$k) (real_of_num 0)) =
                                      (x IN s) [556]
                                  proof
                                    let x be real^N;
                                    x IN s
                                    ==> (x IN s /\
                                         real_le (x$k) (real_of_num 0) \/
                                         x IN s /\
                                         real_ge (x$k) (real_of_num 0)) =
                                        (x IN s) [557]
                                    proof
                                      assume x IN s [558];
                                      real_le (x$k) (real_of_num 0) \/
                                      real_ge (x$k) (real_of_num 0) [559]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,558;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,558,559;
                                    ~(x IN s)
                                    ==> (x IN s /\
                                         real_le (x$k) (real_of_num 0) \/
                                         x IN s /\
                                         real_ge (x$k) (real_of_num 0)) =
                                        (x IN s) [560]
                                    proof
                                      assume ~(x IN s) [561];
                                    qed
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,561;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(x:real^N) IN s")),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,557,560;
                                  s INTER
                                  {x | real_le (x$k) (real_of_num 0)} UNION
                                  s INTER
                                  {x | real_ge (x$k) (real_of_num 0)} =
                                  s [562]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_UNION; IN_INTER; IN_ELIM_THM]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,556;
                                  (s INTER
                                   {x | real_le (x$k) (real_of_num 0)}) INTER
                                  s INTER
                                  {x | real_le (real_of_num 0) (x$k)} SUBSET
                                  {x | real_le (x$k) (real_of_num 0) /\
                                       real_le (real_of_num 0) (x$k)} [563]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SET_TAC []),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455;
                                  (s INTER
                                   {x | real_le (x$k) (real_of_num 0)}) INTER
                                  s INTER
                                  {x | real_ge (x$k) (real_of_num 0)} SUBSET
                                  {x | x$k = (real_of_num 0)} [564]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_LE_ANTISYM; real_ge]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,563;
                                  negligible
                                  {(x :real^N) | (x :real^N)$k =
                                                 (real_of_num 0)} /\
                                  (s INTER
                                   {(x :real^N) | real_le
                                                  ((x :real^N)$k)
                                                  (real_of_num 0)}) INTER
                                  s INTER
                                  {(x :real^N) | real_ge
                                                 ((x :real^N)$k)
                                                 (real_of_num 0)} SUBSET
                                  {(x :real^N) | (x :real^N)$k =
                                                 (real_of_num 0)} [565]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [NEGLIGIBLE_STANDARD_HYPERPLANE]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,564;
                                  ?s'.
                                      negligible s' /\
                                      (s INTER
                                       {x | real_le (x$k)
                                            (real_of_num 0)}) INTER
                                      s INTER
                                      {x | real_ge (x$k)
                                           (real_of_num 0)} SUBSET
                                      s' [566]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "{x:real^N | x$k = &0}")),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,565;
                                  negligible
                                  ((s INTER
                                    {x | real_le (x$k) (real_of_num 0)}) INTER
                                   s INTER
                                   {x | real_ge (x$k) (real_of_num 0)}) [567]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NEGLIGIBLE_SUBSET),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,566;
                                  s INTER
                                  {x | real_le (x$k) (real_of_num 0)} UNION
                                  s INTER
                                  {x | real_ge (x$k) (real_of_num 0)} =
                                  s /\
                                  negligible
                                  ((s INTER
                                    {x | real_le (x$k) (real_of_num 0)}) INTER
                                   s INTER
                                   {x | real_ge (x$k) (real_of_num 0)}) [568]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,562,567;
                                  measurable
                                  (s INTER
                                   {x | real_le (x$k) (real_of_num 0)}) /\
                                  measurable
                                  (s INTER
                                   {x | real_ge (x$k) (real_of_num 0)}) /\
                                  s INTER
                                  {x | real_le (x$k) (real_of_num 0)} UNION
                                  s INTER
                                  {x | real_ge (x$k) (real_of_num 0)} =
                                  s /\
                                  negligible
                                  ((s INTER
                                    {x | real_le (x$k) (real_of_num 0)}) INTER
                                   s INTER
                                   {x | real_ge (x$k) (real_of_num 0)}) [569]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [MEASURABLE_INTER_HALFSPACE_LE; MEASURABLE_INTER_HALFSPACE_GE]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,568;
                                  real_add
                                  (measure
                                  (s INTER
                                   {x | real_le (x$k) (real_of_num 0)}))
                                  (measure
                                  (s INTER
                                   {x | real_ge (x$k) (real_of_num 0)})) =
                                  measure s [570]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MEASURE_NEGLIGIBLE_UNION_EQ),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,569;
                                  real_add
                                  (measure
                                  (s INTER
                                   {x | real_le (x$k) (real_of_num 0)}))
                                  (measure
                                  (s INTER
                                   {x | real_ge (x$k) (real_of_num 0)})) =
                                  real_pow
                                  (root (dimindex (:N)) (measure s))
                                  (dimindex (:N)) [571]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_POW_ROOT; DIMINDEX_NONZERO; REAL_LT_IMP_LE]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,570;
                                  real_le
                                  (real_pow
                                   (real_add
                                    (root (dimindex (:N)) (measure s))
                                   (root (dimindex (:N)) (measure t)))
                                  (dimindex (:N)))
                                  (real_pow
                                   (real_add
                                    (root (dimindex (:N)) (measure s))
                                   (root (dimindex (:N))
                                   (real_mul (measure s)
                                   (real_div (measure t) (measure s)))))
                                  (dimindex (:N))) [572]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [REAL_DIV_LMUL; REAL_LT_IMP_NZ; REAL_LE_REFL]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455;
                                  real_le
                                  (real_pow
                                   (real_add
                                    (root (dimindex (:N)) (measure s))
                                   (root (dimindex (:N)) (measure t)))
                                  (dimindex (:N)))
                                  (real_mul
                                   (real_pow
                                    (root (dimindex (:N)) (measure s))
                                   (dimindex (:N)))
                                  (real_pow
                                   (real_add (real_of_num 1)
                                   (root (dimindex (:N))
                                   (real_div (measure t) (measure s))))
                                  (dimindex (:N)))) [573]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [GSYM REAL_ROOT_MUL;
  MEASURE_POS_LE;
  DIMINDEX_NONZERO;
  REAL_LE_DIV;
  GSYM REAL_POW_MUL;
  REAL_ADD_LDISTRIB;
  REAL_MUL_RID]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,572;
                                  real_le
                                  (real_pow
                                   (real_add
                                    (root (dimindex (:N)) (measure s))
                                   (root (dimindex (:N)) (measure t)))
                                  (dimindex (:N)))
                                  (real_mul
                                   (real_add
                                    (measure
                                    (s INTER
                                     {x | real_le (x$k) (real_of_num 0)}))
                                   (measure
                                   (s INTER
                                    {x | real_ge (x$k) (real_of_num 0)})))
                                  (real_pow
                                   (real_add (real_of_num 1)
                                   (root (dimindex (:N))
                                   (real_div (measure t) (measure s))))
                                  (dimindex (:N)))) [574]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "measure (s INTER {x | x$k <= &0}) + measure (s INTER {x | x$k >= &0}) =\n    root (dimindex(:N)) (measure(s:real^N->bool)) pow (dimindex(:N))")
  SUBST1_TAC),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,571,573;
                                  real_le
                                  (real_pow
                                   (real_add
                                    (root (dimindex (:N)) (measure s))
                                   (root (dimindex (:N)) (measure t)))
                                  (dimindex (:N)))
                                  (real_mul
                                   (real_add
                                    (real_pow
                                     (root (dimindex (:N))
                                     (measure
                                     (s INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)})))
                                    (dimindex (:N)))
                                   (real_pow
                                    (root (dimindex (:N))
                                    (measure
                                    (s INTER
                                     {x | real_ge (x$k) (real_of_num 0)})))
                                   (dimindex (:N))))
                                  (real_pow
                                   (real_add (real_of_num 1)
                                   (root (dimindex (:N))
                                   (real_div (measure t) (measure s))))
                                  (dimindex (:N)))) [575]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [REAL_POW_ROOT;
  DIMINDEX_NONZERO;
  MEASURE_POS_LE;
  MEASURABLE_INTER_HALFSPACE_LE;
  MEASURABLE_INTER_HALFSPACE_GE]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,574;
                                  real_le
                                  (real_pow
                                   (real_add
                                    (root (dimindex (:N)) (measure s))
                                   (root (dimindex (:N)) (measure t)))
                                  (dimindex (:N)))
                                  (real_add
                                   (real_pow
                                    (real_mul
                                     (root (dimindex (:N))
                                     (measure
                                     (s INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)})))
                                    (real_add (real_of_num 1)
                                    (root (dimindex (:N))
                                    (real_div (measure t) (measure s)))))
                                   (dimindex (:N)))
                                  (real_pow
                                   (real_mul
                                    (root (dimindex (:N))
                                    (measure
                                    (s INTER
                                     {x | real_ge (x$k) (real_of_num 0)})))
                                   (real_add (real_of_num 1)
                                   (root (dimindex (:N))
                                   (real_div (measure t) (measure s)))))
                                  (dimindex (:N)))) [576]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_ADD_RDISTRIB; REAL_POW_MUL]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,575;
                                  real_le
                                  (real_pow
                                   (real_add
                                    (root (dimindex (:N)) (measure s))
                                   (root (dimindex (:N)) (measure t)))
                                  (dimindex (:N)))
                                  (real_add
                                   (real_pow
                                    (real_mul
                                     (root (dimindex (:N))
                                     (measure
                                     (s INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)})))
                                    (real_add (real_of_num 1)
                                    (root (dimindex (:N))
                                    (real_div
                                     (measure
                                     (t INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)}))
                                    (measure
                                    (s INTER
                                     {x | real_le (x$k) (real_of_num 0)}))))))
                                   (dimindex (:N)))
                                  (real_pow
                                   (real_mul
                                    (root (dimindex (:N))
                                    (measure
                                    (s INTER
                                     {x | real_ge (x$k) (real_of_num 0)})))
                                   (real_add (real_of_num 1)
                                   (root (dimindex (:N))
                                   (real_div
                                    (measure
                                    (t INTER
                                     {x | real_ge (x$k) (real_of_num 0)}))
                                   (measure
                                   (s INTER
                                    {x | real_ge (x$k) (real_of_num 0)}))))))
                                  (dimindex (:N)))) [577]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "measure(t INTER {x:real^N | x$k <= &0}) /\n    measure(s INTER {x:real^N | x$k <= &0}) = measure t / measure s /\\\n    measure(t INTER {x:real^N | x$k >= &0}) /\n    measure(s INTER {x:real^N | x$k >= &0}) = measure t / measure s")
  (CONJUNCTS_THEN SUBST1_TAC)),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,555,576;
                                  real_le
                                  (real_pow
                                   (real_add
                                    (root (dimindex (:N)) (measure s))
                                   (root (dimindex (:N)) (measure t)))
                                  (dimindex (:N)))
                                  (real_add
                                   (real_pow
                                    (real_mul
                                     (root (dimindex (:N))
                                     (measure
                                     (s INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)})))
                                    (real_add (real_of_num 1)
                                    (real_div
                                     (root (dimindex (:N))
                                     (measure
                                     (t INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)})))
                                    (root (dimindex (:N))
                                    (measure
                                    (s INTER
                                     {x | real_le (x$k) (real_of_num 0)}))))))
                                   (dimindex (:N)))
                                  (real_pow
                                   (real_mul
                                    (root (dimindex (:N))
                                    (measure
                                    (s INTER
                                     {x | real_ge (x$k) (real_of_num 0)})))
                                   (real_add (real_of_num 1)
                                   (real_div
                                    (root (dimindex (:N))
                                    (measure
                                    (t INTER
                                     {x | real_ge (x$k) (real_of_num 0)})))
                                   (root (dimindex (:N))
                                   (measure
                                   (s INTER
                                    {x | real_ge (x$k) (real_of_num 0)}))))))
                                  (dimindex (:N)))) [578]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [DIMINDEX_NONZERO;
  GSYM REAL_ROOT_DIV;
  MEASURE_POS_LE;
  MEASURABLE_INTER_HALFSPACE_LE;
  MEASURABLE_INTER_HALFSPACE_GE]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,577;
                                  real_le
                                  (real_pow
                                   (real_add
                                    (root (dimindex (:N)) (measure s))
                                   (root (dimindex (:N)) (measure t)))
                                  (dimindex (:N)))
                                  (real_add
                                   (real_pow
                                    (real_add
                                     (root (dimindex (:N))
                                     (measure
                                     (s INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)})))
                                    (root (dimindex (:N))
                                    (measure
                                    (t INTER
                                     {x | real_le (x$k) (real_of_num 0)}))))
                                   (dimindex (:N)))
                                  (real_pow
                                   (real_add
                                    (root (dimindex (:N))
                                    (measure
                                    (s INTER
                                     {x | real_ge (x$k) (real_of_num 0)})))
                                   (root (dimindex (:N))
                                   (measure
                                   (t INTER
                                    {x | real_ge (x$k) (real_of_num 0)}))))
                                  (dimindex (:N)))) [579]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "root (dimindex (:N)) (measure (s INTER {x:real^N | x$k <= &0})) +\n    root (dimindex (:N)) (measure (t INTER {x:real^N | x$k <= &0})) =\n    root (dimindex (:N)) (measure (s INTER {x | x$k <= &0})) *\n    (&1 + root (dimindex (:N)) (measure (t INTER {x | x$k <= &0})) /\n          root (dimindex (:N)) (measure (s INTER {x | x$k <= &0}))) /\\\n   root (dimindex (:N)) (measure (s INTER {x:real^N | x$k >= &0})) +\n    root (dimindex (:N)) (measure (t INTER {x:real^N | x$k >= &0})) =\n    root (dimindex (:N)) (measure (s INTER {x | x$k >= &0})) *\n    (&1 + root (dimindex (:N)) (measure (t INTER {x | x$k >= &0})) /\n          root (dimindex (:N)) (measure (s INTER {x | x$k >= &0})))")
  (CONJUNCTS_THEN SUBST1_TAC)),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,553,578;
                                  real_le
                                  (real_pow
                                   (real_add
                                    (root (dimindex (:N)) (measure s))
                                   (root (dimindex (:N)) (measure t)))
                                  (dimindex (:N)))
                                  (real_add
                                   (real_pow
                                    (real_add
                                     (root (dimindex (:N))
                                     (measure (UNIONS dl)))
                                    (root (dimindex (:N))
                                    (measure
                                    (t INTER
                                     {x | real_le (x$k) (real_of_num 0)}))))
                                   (dimindex (:N)))
                                  (real_pow
                                   (real_add
                                    (root (dimindex (:N))
                                    (measure (UNIONS dr)))
                                   (root (dimindex (:N))
                                   (measure
                                   (t INTER
                                    {x | real_ge (x$k) (real_of_num 0)}))))
                                  (dimindex (:N)))) [580]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "measure(UNIONS dl :real^N->bool) =\n    measure(s INTER {x:real^N | x$k <= &0}) /\\\n    measure(UNIONS dr :real^N->bool) =\n    measure(s INTER {x:real^N | x$k >= &0})")
  (CONJUNCTS_THEN SUBST1_TAC)),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,548,579;
                                  real_le
                                  (real_pow
                                   (real_add
                                    (root (dimindex (:N))
                                    (measure (UNIONS dl)))
                                   (root (dimindex (:N))
                                   (measure
                                   (t INTER
                                    {x | real_le (x$k) (real_of_num 0)}))))
                                  (dimindex (:N)))
                                  (measure
                                  {vector_add x y | x IN UNIONS dl /\
                                                    y IN
                                                    t INTER
                                                    {x | real_le (x$k)
                                                         (real_of_num 0)}}) /\
                                  real_le
                                  (real_pow
                                   (real_add
                                    (root (dimindex (:N))
                                    (measure (UNIONS dr)))
                                   (root (dimindex (:N))
                                   (measure
                                   (t INTER
                                    {x | real_ge (x$k) (real_of_num 0)}))))
                                  (dimindex (:N)))
                                  (measure
                                  {vector_add x y | x IN UNIONS dr /\
                                                    y IN
                                                    t INTER
                                                    {x | real_ge (x$k)
                                                         (real_of_num 0)}})
                                  ==> real_le
                                      (real_pow
                                       (real_add
                                        (root (dimindex (:N))
                                        (measure s))
                                       (root (dimindex (:N))
                                       (measure t)))
                                      (dimindex (:N)))
                                      (real_add
                                       (measure
                                       {vector_add x y | x IN UNIONS dl /\
                                                         y IN
                                                         t INTER
                                                         {x | real_le
                                                              (x$k)
                                                              (real_of_num 0)}})
                                      (measure
                                      {vector_add x y | x IN UNIONS dr /\
                                                        y IN
                                                        t INTER
                                                        {x | real_ge
                                                             (x$k)
                                                             (real_of_num 0)}})) [581]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term "x <= a' + b' ==> a' <= a /\\ b' <= b ==> x <= a + b"))),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,580;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM ((o) CONV_TAC (GEN_SIMPLIFY_CONV TOP_DEPTH_SQCONV (basic_ss []) 5))
  [REAL_LE_ROOT;
  DIMINDEX_NONZERO;
  REAL_LE_ADD;
  ROOT_POS_LE;
  MEASURE_POS_LE;
  MEASURABLE_INTER_HALFSPACE_LE;
  MEASURABLE_INTER_HALFSPACE_GE;
  REAL_ARITH (parse_term "&0 <= x <=> x >= &0")]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,456,455,581;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "measurable { x + y:real^N |\n                  x IN UNIONS dl /\\ y IN t INTER {x | x$k <= &0}} /\\\n     measurable { x + y:real^N |\n                  x IN UNIONS dr /\\ y IN t INTER {x | &0 <= x$k}}")
  STRIP_ASSUME_TAC),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,441,440,453,454;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "measurable(UNIONS dl:real^N->bool) /\\\n    measurable(UNIONS dr:real^N->bool)")
  STRIP_ASSUME_TAC),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,437,436,438,439;
                            real_le
                            (real_add
                             (root (dimindex (:N))
                             (measure (UNIONS dl)))
                            (root (dimindex (:N))
                            (measure
                            (t INTER
                             {x | real_le (x$k) (real_of_num 0)}))))
                            (root (dimindex (:N))
                            (measure
                            {vector_add x y | x IN UNIONS dl /\
                                              y IN
                                              t INTER
                                              {x | real_le (x$k)
                                                   (real_of_num 0)}})) /\
                            real_le
                            (real_add
                             (root (dimindex (:N))
                             (measure (UNIONS dr)))
                            (root (dimindex (:N))
                            (measure
                            (t INTER
                             {x | real_le (real_of_num 0) (x$k)}))))
                            (root (dimindex (:N))
                            (measure
                            {vector_add x y | x IN UNIONS dr /\
                                              y IN
                                              t INTER
                                              {x | real_le
                                                   (real_of_num 0)
                                                   (x$k)}}))
                            ==> real_le
                                (real_pow
                                 (real_add
                                  (root (dimindex (:N)) (measure s))
                                 (root (dimindex (:N)) (measure t)))
                                (dimindex (:N)))
                                (real_add
                                 (measure
                                 {vector_add x y | x IN UNIONS dl /\
                                                   y IN
                                                   t INTER
                                                   {x | real_le (x$k)
                                                        (real_of_num 0)}})
                                (measure
                                {vector_add x y | x IN UNIONS dr /\
                                                  y IN
                                                  t INTER
                                                  {x | real_le
                                                       (real_of_num 0)
                                                       (x$k)}})) [582]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "compact(UNIONS dl:real^N->bool) /\\ compact(UNIONS dr:real^N->bool)")
  STRIP_ASSUME_TAC),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,434,435;
                            real_ge
                            (root (dimindex (:N))
                            (measure
                            {vector_add x y | x IN UNIONS dl /\
                                              y IN
                                              t INTER
                                              {x | real_le (x$k)
                                                   (real_of_num 0)}}))
                            (real_add
                             (root (dimindex (:N))
                             (measure (UNIONS dl)))
                            (root (dimindex (:N))
                            (measure
                            (t INTER
                             {x | real_le (x$k) (real_of_num 0)}))))
                            ==> real_ge
                                (root (dimindex (:N))
                                (measure
                                {vector_add x y | x IN UNIONS dr /\
                                                  y IN
                                                  t INTER
                                                  {x | real_ge (x$k)
                                                       (real_of_num 0)}}))
                                (real_add
                                 (root (dimindex (:N))
                                 (measure (UNIONS dr)))
                                (root (dimindex (:N))
                                (measure
                                (t INTER
                                 {x | real_ge (x$k) (real_of_num 0)}))))
                            ==> real_le
                                (real_pow
                                 (real_add
                                  (root (dimindex (:N)) (measure s))
                                 (root (dimindex (:N)) (measure t)))
                                (dimindex (:N)))
                                (real_add
                                 (measure
                                 {vector_add x y | x IN UNIONS dl /\
                                                   y IN
                                                   t INTER
                                                   {x | real_le (x$k)
                                                        (real_of_num 0)}})
                                (measure
                                {vector_add x y | x IN UNIONS dr /\
                                                  y IN
                                                  t INTER
                                                  {x | real_ge (x$k)
                                                       (real_of_num 0)}})) [583]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_ge; IMP_IMP]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,582;
                            (CARD dl +
                             CARD
                             {l INTER
                              {x | real_le (x$k) (real_of_num 0)} | l | 
                             l IN d2 /\
                             ~(l INTER
                               {x | real_le (x$k) (real_of_num 0)} =
                               {})} <
                             n /\
                             ~(UNIONS dl = {}) /\
                             ~(t INTER
                               {x | real_le (x$k) (real_of_num 0)} =
                               {}) /\
                             dl division_of UNIONS dl /\
                             {l INTER
                              {x | real_le (x$k) (real_of_num 0)} | l | 
                             l IN d2 /\
                             ~(l INTER
                               {x | real_le (x$k) (real_of_num 0)} =
                               {})} division_of
                             t INTER
                             {x | real_le (x$k) (real_of_num 0)}
                             ==> real_ge
                                 (root (dimindex (:N))
                                 (measure
                                 {vector_add x y | x IN UNIONS dl /\
                                                   y IN
                                                   t INTER
                                                   {x | real_le (x$k)
                                                        (real_of_num 0)}}))
                                 (real_add
                                  (root (dimindex (:N))
                                  (measure (UNIONS dl)))
                                 (root (dimindex (:N))
                                 (measure
                                 (t INTER
                                  {x | real_le (x$k) (real_of_num 0)})))))
                            ==> real_ge
                                (root (dimindex (:N))
                                (measure
                                {vector_add x y | x IN UNIONS dr /\
                                                  y IN
                                                  t INTER
                                                  {x | real_ge (x$k)
                                                       (real_of_num 0)}}))
                                (real_add
                                 (root (dimindex (:N))
                                 (measure (UNIONS dr)))
                                (root (dimindex (:N))
                                (measure
                                (t INTER
                                 {x | real_ge (x$k) (real_of_num 0)}))))
                            ==> real_le
                                (real_pow
                                 (real_add
                                  (root (dimindex (:N)) (measure s))
                                 (root (dimindex (:N)) (measure t)))
                                (dimindex (:N)))
                                (real_add
                                 (measure
                                 {vector_add x y | x IN UNIONS dl /\
                                                   y IN
                                                   t INTER
                                                   {x | real_le (x$k)
                                                        (real_of_num 0)}})
                                (measure
                                {vector_add x y | x IN UNIONS dr /\
                                                  y IN
                                                  t INTER
                                                  {x | real_ge (x$k)
                                                       (real_of_num 0)}})) [584]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,409,583;
                            real_ge
                            (root (dimindex (:N))
                            (measure
                            {vector_add x y | x IN UNIONS dr /\
                                              y IN
                                              t INTER
                                              {x | real_ge (x$k)
                                                   (real_of_num 0)}}))
                            (real_add
                             (root (dimindex (:N))
                             (measure (UNIONS dr)))
                            (root (dimindex (:N))
                            (measure
                            (t INTER
                             {x | real_ge (x$k) (real_of_num 0)}))))
                            ==> (CARD dl +
                                 CARD
                                 {l INTER
                                  {x | real_le (x$k) (real_of_num 0)} | l | 
                                 l IN d2 /\
                                 ~(l INTER
                                   {x | real_le (x$k) (real_of_num 0)} =
                                   {})} <
                                 n /\
                                 ~(UNIONS dl = {}) /\
                                 ~(t INTER
                                   {x | real_le (x$k) (real_of_num 0)} =
                                   {}) /\
                                 dl division_of UNIONS dl /\
                                 {l INTER
                                  {x | real_le (x$k) (real_of_num 0)} | l | 
                                 l IN d2 /\
                                 ~(l INTER
                                   {x | real_le (x$k) (real_of_num 0)} =
                                   {})} division_of
                                 t INTER
                                 {x | real_le (x$k) (real_of_num 0)}
                                 ==> real_ge
                                     (root (dimindex (:N))
                                     (measure
                                     {vector_add x y | x IN UNIONS dl /\
                                                       y IN
                                                       t INTER
                                                       {x | real_le
                                                            (x$k)
                                                            (real_of_num 0)}}))
                                     (real_add
                                      (root (dimindex (:N))
                                      (measure (UNIONS dl)))
                                     (root (dimindex (:N))
                                     (measure
                                     (t INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)})))))
                            ==> real_le
                                (real_pow
                                 (real_add
                                  (root (dimindex (:N)) (measure s))
                                 (root (dimindex (:N)) (measure t)))
                                (dimindex (:N)))
                                (real_add
                                 (measure
                                 {vector_add x y | x IN UNIONS dl /\
                                                   y IN
                                                   t INTER
                                                   {x | real_le (x$k)
                                                        (real_of_num 0)}})
                                (measure
                                {vector_add x y | x IN UNIONS dr /\
                                                  y IN
                                                  t INTER
                                                  {x | real_ge (x$k)
                                                       (real_of_num 0)}})) [585]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "p ==> q ==> r <=> q ==> p ==> r")]),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,584;
                            (CARD dr +
                             CARD
                             {l INTER
                              {x | real_ge (x$k) (real_of_num 0)} | l | 
                             l IN d2 /\
                             ~(l INTER
                               {x | real_ge (x$k) (real_of_num 0)} =
                               {})} <
                             n /\
                             ~(UNIONS dr = {}) /\
                             ~(t INTER
                               {x | real_ge (x$k) (real_of_num 0)} =
                               {}) /\
                             dr division_of UNIONS dr /\
                             {l INTER
                              {x | real_ge (x$k) (real_of_num 0)} | l | 
                             l IN d2 /\
                             ~(l INTER
                               {x | real_ge (x$k) (real_of_num 0)} =
                               {})} division_of
                             t INTER
                             {x | real_ge (x$k) (real_of_num 0)}
                             ==> real_ge
                                 (root (dimindex (:N))
                                 (measure
                                 {vector_add x y | x IN UNIONS dr /\
                                                   y IN
                                                   t INTER
                                                   {x | real_ge (x$k)
                                                        (real_of_num 0)}}))
                                 (real_add
                                  (root (dimindex (:N))
                                  (measure (UNIONS dr)))
                                 (root (dimindex (:N))
                                 (measure
                                 (t INTER
                                  {x | real_ge (x$k) (real_of_num 0)})))))
                            ==> (CARD dl +
                                 CARD
                                 {l INTER
                                  {x | real_le (x$k) (real_of_num 0)} | l | 
                                 l IN d2 /\
                                 ~(l INTER
                                   {x | real_le (x$k) (real_of_num 0)} =
                                   {})} <
                                 n /\
                                 ~(UNIONS dl = {}) /\
                                 ~(t INTER
                                   {x | real_le (x$k) (real_of_num 0)} =
                                   {}) /\
                                 dl division_of UNIONS dl /\
                                 {l INTER
                                  {x | real_le (x$k) (real_of_num 0)} | l | 
                                 l IN d2 /\
                                 ~(l INTER
                                   {x | real_le (x$k) (real_of_num 0)} =
                                   {})} division_of
                                 t INTER
                                 {x | real_le (x$k) (real_of_num 0)}
                                 ==> real_ge
                                     (root (dimindex (:N))
                                     (measure
                                     {vector_add x y | x IN UNIONS dl /\
                                                       y IN
                                                       t INTER
                                                       {x | real_le
                                                            (x$k)
                                                            (real_of_num 0)}}))
                                     (real_add
                                      (root (dimindex (:N))
                                      (measure (UNIONS dl)))
                                     (root (dimindex (:N))
                                     (measure
                                     (t INTER
                                      {x | real_le (x$k)
                                           (real_of_num 0)})))))
                            ==> real_le
                                (real_pow
                                 (real_add
                                  (root (dimindex (:N)) (measure s))
                                 (root (dimindex (:N)) (measure t)))
                                (dimindex (:N)))
                                (real_add
                                 (measure
                                 {vector_add x y | x IN UNIONS dl /\
                                                   y IN
                                                   t INTER
                                                   {x | real_le (x$k)
                                                        (real_of_num 0)}})
                                (measure
                                {vector_add x y | x IN UNIONS dr /\
                                                  y IN
                                                  t INTER
                                                  {x | real_ge (x$k)
                                                       (real_of_num 0)}})) [586]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,291,585;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  (fun th ->
     then_
       (MP_TAC
          (SPECL
             [parse_term "dl:(real^N->bool)->bool";
             parse_term
               "{l INTER {x:real^N | x$k <= &0} |l|\n                    l IN d2 /\\ ~(l INTER {x | x$k <= &0} = {})}";
             parse_term "UNIONS dl :real^N->bool";
             parse_term "t INTER {x:real^N | x$k <= &0}"] th))
       (MP_TAC
          (SPECL
             [parse_term "dr:(real^N->bool)->bool";
             parse_term
               "{l INTER {x:real^N | x$k >= &0} |l|\n                    l IN d2 /\\ ~(l INTER {x | x$k >= &0} = {})}";
             parse_term "UNIONS dr :real^N->bool";
             parse_term "t INTER {x:real^N | x$k >= &0}"] th)))),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,171,170,586;
                          real_le
                          (real_pow
                           (real_add (root (dimindex (:N)) (measure s))
                           (root (dimindex (:N)) (measure t)))
                          (dimindex (:N)))
                          (real_add
                           (measure
                           {vector_add x y | x IN UNIONS dl /\
                                             y IN
                                             t INTER
                                             {x | real_le (x$k)
                                                  (real_of_num 0)}})
                          (measure
                          {vector_add x y | x IN UNIONS dr /\
                                            y IN
                                            t INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)}})) [587]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "&0 < measure(s INTER {x:real^N | x$k <= &0}) /\\\n    &0 < measure(s INTER {x:real^N | x$k >= &0})")
  STRIP_ASSUME_TAC),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,168,169;
                          real_le
                          (measure
                          {vector_add x y | x IN UNIONS dl /\
                                            y IN
                                            t INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)}})
                          (measure
                          {vector_add x y | x IN
                                            s INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)} /\
                                            y IN
                                            t INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)}}) [588]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (thenl_ (then_ (MATCH_MP_TAC MEASURE_SUBSET) (REPEAT CONJ_TAC))
  [thenl_
     (then_
        (then_ (MATCH_MP_TAC MEASURABLE_COMPACT) (MATCH_MP_TAC COMPACT_SUMS))
        CONJ_TAC)
     [then_
        (then_
           (then_
              (then_
                 (then_
                    (then_ (MATCH_MP_TAC COMPACT_UNIONS)
                       (MAP_EVERY EXPAND_TAC ["dl"; "dr"]))
                    (ONCE_REWRITE_TAC
                       [SET_RULE
                          (parse_term
                             "{f x |x| x IN s /\\ ~(f x = a)} =\n                                     {t | t IN IMAGE f s /\\ ~(t = a)}")]))
                 (ASM_SIMP_TAC
                    [IN_DELETE;
                    FINITE_DELETE;
                    FINITE_IMAGE;
                    FINITE_RESTRICT;
                    IMP_CONJ]))
              (REWRITE_TAC
                 [IN_ELIM_THM; IMP_CONJ; FORALL_IN_IMAGE; IN_DELETE]))
           (FIRST_ASSUM
              (fun th -> GEN_REWRITE_TAC I [MATCH_MP FORALL_IN_DIVISION th])))
        (ASM_SIMP_TAC [INTERVAL_SPLIT; COMPACT_INTERVAL]);
     then_
       (then_ (MATCH_MP_TAC COMPACT_INTER_CLOSED)
          (REWRITE_TAC
             [CLOSED_HALFSPACE_COMPONENT_LE; CLOSED_HALFSPACE_COMPONENT_GE]))
       (ASM_MESON_TAC [ELEMENTARY_COMPACT])];
  then_
    (then_
       (then_
          (then_
             (then_ (MATCH_MP_TAC MEASURABLE_COMPACT)
                (MATCH_MP_TAC COMPACT_SUMS)) CONJ_TAC)
          (MATCH_MP_TAC COMPACT_INTER_CLOSED))
       (REWRITE_TAC
          [CLOSED_HALFSPACE_COMPONENT_LE; CLOSED_HALFSPACE_COMPONENT_GE]))
    (ASM_MESON_TAC [ELEMENTARY_COMPACT]);
  then_
    (then_
       (then_
          (then_
             (then_
                (then_
                   (MATCH_MP_TAC
                      (SET_RULE
                         (parse_term
                            "s SUBSET s' ==> {x + y:real^N | x IN s /\\ y IN t} SUBSET\n                         {x + y:real^N | x IN s' /\\ y IN t}")))
                   (MAP_EVERY EXPAND_TAC ["dl"; "dr"]))
                (REWRITE_TAC [SUBSET; FORALL_IN_UNIONS]))
             (REWRITE_TAC [FORALL_IN_GSPEC; IMP_CONJ; RIGHT_FORALL_IMP_THM]))
          (SIMP_TAC [IN_DELETE; IN_INTER; IN_ELIM_THM]))
       (RULE_ASSUM_TAC (REWRITE_RULE [division_of])))
    (ASM_MESON_TAC [IN_UNIONS])]),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152;
                          real_le
                          (measure
                          {vector_add x y | x IN UNIONS dr /\
                                            y IN
                                            t INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)}})
                          (measure
                          {vector_add x y | x IN
                                            s INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)} /\
                                            y IN
                                            t INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)}}) [589]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (thenl_ (then_ (MATCH_MP_TAC MEASURE_SUBSET) (REPEAT CONJ_TAC))
  [thenl_
     (then_
        (then_ (MATCH_MP_TAC MEASURABLE_COMPACT) (MATCH_MP_TAC COMPACT_SUMS))
        CONJ_TAC)
     [then_
        (then_
           (then_
              (then_
                 (then_
                    (then_ (MATCH_MP_TAC COMPACT_UNIONS)
                       (MAP_EVERY EXPAND_TAC ["dl"; "dr"]))
                    (ONCE_REWRITE_TAC
                       [SET_RULE
                          (parse_term
                             "{f x |x| x IN s /\\ ~(f x = a)} =\n                                     {t | t IN IMAGE f s /\\ ~(t = a)}")]))
                 (ASM_SIMP_TAC
                    [IN_DELETE;
                    FINITE_DELETE;
                    FINITE_IMAGE;
                    FINITE_RESTRICT;
                    IMP_CONJ]))
              (REWRITE_TAC
                 [IN_ELIM_THM; IMP_CONJ; FORALL_IN_IMAGE; IN_DELETE]))
           (FIRST_ASSUM
              (fun th -> GEN_REWRITE_TAC I [MATCH_MP FORALL_IN_DIVISION th])))
        (ASM_SIMP_TAC [INTERVAL_SPLIT; COMPACT_INTERVAL]);
     then_
       (then_ (MATCH_MP_TAC COMPACT_INTER_CLOSED)
          (REWRITE_TAC
             [CLOSED_HALFSPACE_COMPONENT_LE; CLOSED_HALFSPACE_COMPONENT_GE]))
       (ASM_MESON_TAC [ELEMENTARY_COMPACT])];
  then_
    (then_
       (then_
          (then_
             (then_ (MATCH_MP_TAC MEASURABLE_COMPACT)
                (MATCH_MP_TAC COMPACT_SUMS)) CONJ_TAC)
          (MATCH_MP_TAC COMPACT_INTER_CLOSED))
       (REWRITE_TAC
          [CLOSED_HALFSPACE_COMPONENT_LE; CLOSED_HALFSPACE_COMPONENT_GE]))
    (ASM_MESON_TAC [ELEMENTARY_COMPACT]);
  then_
    (then_
       (then_
          (then_
             (then_
                (then_
                   (MATCH_MP_TAC
                      (SET_RULE
                         (parse_term
                            "s SUBSET s' ==> {x + y:real^N | x IN s /\\ y IN t} SUBSET\n                         {x + y:real^N | x IN s' /\\ y IN t}")))
                   (MAP_EVERY EXPAND_TAC ["dl"; "dr"]))
                (REWRITE_TAC [SUBSET; FORALL_IN_UNIONS]))
             (REWRITE_TAC [FORALL_IN_GSPEC; IMP_CONJ; RIGHT_FORALL_IMP_THM]))
          (SIMP_TAC [IN_DELETE; IN_INTER; IN_ELIM_THM]))
       (RULE_ASSUM_TAC (REWRITE_RULE [division_of])))
    (ASM_MESON_TAC [IN_UNIONS])]),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152;
                          real_le
                          (measure
                          {vector_add x y | x IN UNIONS dl /\
                                            y IN
                                            t INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)}})
                          (measure
                          {vector_add x y | x IN
                                            s INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)} /\
                                            y IN
                                            t INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)}}) /\
                          real_le
                          (measure
                          {vector_add x y | x IN UNIONS dr /\
                                            y IN
                                            t INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)}})
                          (measure
                          {vector_add x y | x IN
                                            s INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)} /\
                                            y IN
                                            t INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)}}) [590]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,588,589;
                          real_le
                          (real_add
                           (measure
                           {vector_add x y | x IN UNIONS dl /\
                                             y IN
                                             t INTER
                                             {x | real_le (x$k)
                                                  (real_of_num 0)}})
                          (measure
                          {vector_add x y | x IN UNIONS dr /\
                                            y IN
                                            t INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)}}))
                          (real_add
                           (measure
                           {vector_add x y | x IN
                                             s INTER
                                             {x | real_le (x$k)
                                                  (real_of_num 0)} /\
                                             y IN
                                             t INTER
                                             {x | real_le (x$k)
                                                  (real_of_num 0)}})
                          (measure
                          {vector_add x y | x IN
                                            s INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)} /\
                                            y IN
                                            t INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)}})) [591]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_ADD2),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,590;
                          (!(x :real^N).
                           real_le (x$k) (real_of_num 0) \/
                           real_ge (x$k) (real_of_num 0)) [592]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152;
                          s =
                          s INTER {x | real_le (x$k) (real_of_num 0)} UNION
                          s INTER {x | real_ge (x$k) (real_of_num 0)} [593]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE
     (parse_term
        "(!x. P x \\/ Q x)\n        ==> s = (s INTER {x | P x}) UNION (s INTER {x | Q x})"))),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,592;
                          t =
                          t INTER {x | real_le (x$k) (real_of_num 0)} UNION
                          t INTER {x | real_ge (x$k) (real_of_num 0)} [594]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE
     (parse_term
        "(!x. P x \\/ Q x)\n        ==> s = (s INTER {x | P x}) UNION (s INTER {x | Q x})"))),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,592;
                          s =
                          s INTER {x | real_le (x$k) (real_of_num 0)} UNION
                          s INTER {x | real_ge (x$k) (real_of_num 0)} /\
                          t =
                          t INTER {x | real_le (x$k) (real_of_num 0)} UNION
                          t INTER {x | real_ge (x$k) (real_of_num 0)} [595]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,593,594;
                          (!x y.
                               x IN
                               s INTER
                               {x | real_le (x$k) (real_of_num 0)} /\
                               y IN
                               t INTER
                               {x | real_le (x$k) (real_of_num 0)}
                               ==> vector_add x y IN
                                   {x | real_le (x$k) (real_of_num 0)}) /\
                          (!x y.
                               x IN
                               s INTER
                               {x | real_ge (x$k) (real_of_num 0)} /\
                               y IN
                               t INTER
                               {x | real_ge (x$k) (real_of_num 0)}
                               ==> vector_add x y IN
                                   {x | real_le (real_of_num 0) (x$k)}) [596]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC
  [IN_INTER;
  IN_ELIM_THM;
  REAL_LE_ADD;
  VECTOR_ADD_COMPONENT;
  real_ge;
  REAL_ARITH (parse_term "x <= &0 /\\ y <= &0 ==> x + y <= &0")]),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152;
                          {vector_add x y | x IN
                                            s INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)} /\
                                            y IN
                                            t INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)}} SUBSET
                          {x | real_le (x$k) (real_of_num 0)} /\
                          {vector_add x y | x IN
                                            s INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)} /\
                                            y IN
                                            t INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)}} SUBSET
                          {x | real_le (real_of_num 0) (x$k)} [597]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; FORALL_IN_GSPEC]),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,596;
                          {vector_add x y | x IN
                                            s INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)} /\
                                            y IN
                                            t INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)}} INTER
                          {vector_add x y | x IN
                                            s INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)} /\
                                            y IN
                                            t INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)}} SUBSET
                          {x | real_le (x$k) (real_of_num 0) /\
                               real_le (real_of_num 0) (x$k)} [598]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE
     (parse_term
        "s SUBSET {x | P x} /\\ t SUBSET {x | Q x}\n        ==> (s INTER t) SUBSET {x | P x /\\ Q x}"))),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,597;
                          {vector_add x y | x IN
                                            s INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)} /\
                                            y IN
                                            t INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)}} INTER
                          {vector_add x y | x IN
                                            s INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)} /\
                                            y IN
                                            t INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)}} SUBSET
                          {x | x$k = (real_of_num 0)} [599]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_LE_ANTISYM]),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,598;
                          negligible
                          {(x :real^N) | (x :real^N)$k =
                                         (real_of_num 0)} /\
                          {vector_add (x :real^N) y | (x :real^N) IN
                                                      s INTER
                                                      {(x :real^N) | 
                                                      real_le
                                                      ((x :real^N)$k)
                                                      (real_of_num 0)} /\
                                                      y IN
                                                      t INTER
                                                      {(x :real^N) | 
                                                      real_le
                                                      ((x :real^N)$k)
                                                      (real_of_num 0)}} INTER
                          {vector_add (x :real^N) y | (x :real^N) IN
                                                      s INTER
                                                      {(x :real^N) | 
                                                      real_ge
                                                      ((x :real^N)$k)
                                                      (real_of_num 0)} /\
                                                      y IN
                                                      t INTER
                                                      {(x :real^N) | 
                                                      real_ge
                                                      ((x :real^N)$k)
                                                      (real_of_num 0)}} SUBSET
                          {(x :real^N) | (x :real^N)$k =
                                         (real_of_num 0)} [600]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [NEGLIGIBLE_STANDARD_HYPERPLANE]),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,599;
                          ?s'.
                              negligible s' /\
                              {vector_add x y | x IN
                                                s INTER
                                                {x | real_le (x$k)
                                                     (real_of_num 0)} /\
                                                y IN
                                                t INTER
                                                {x | real_le (x$k)
                                                     (real_of_num 0)}} INTER
                              {vector_add x y | x IN
                                                s INTER
                                                {x | real_ge (x$k)
                                                     (real_of_num 0)} /\
                                                y IN
                                                t INTER
                                                {x | real_ge (x$k)
                                                     (real_of_num 0)}} SUBSET
                              s' [601]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "{x:real^N | x$k = &0}")),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,600;
                          negligible
                          ({vector_add x y | x IN
                                             s INTER
                                             {x | real_le (x$k)
                                                  (real_of_num 0)} /\
                                             y IN
                                             t INTER
                                             {x | real_le (x$k)
                                                  (real_of_num 0)}} INTER
                           {vector_add x y | x IN
                                             s INTER
                                             {x | real_ge (x$k)
                                                  (real_of_num 0)} /\
                                             y IN
                                             t INTER
                                             {x | real_ge (x$k)
                                                  (real_of_num 0)}}) [602]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NEGLIGIBLE_SUBSET),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,601;
                          measurable
                          {vector_add x y | x IN
                                            s INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)} /\
                                            y IN
                                            t INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)}} /\
                          measurable
                          {vector_add x y | x IN
                                            s INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)} /\
                                            y IN
                                            t INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)}} /\
                          negligible
                          ({vector_add x y | x IN
                                             s INTER
                                             {x | real_le (x$k)
                                                  (real_of_num 0)} /\
                                             y IN
                                             t INTER
                                             {x | real_le (x$k)
                                                  (real_of_num 0)}} INTER
                           {vector_add x y | x IN
                                             s INTER
                                             {x | real_ge (x$k)
                                                  (real_of_num 0)} /\
                                             y IN
                                             t INTER
                                             {x | real_ge (x$k)
                                                  (real_of_num 0)}}) [603]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (thenl_ CONJ_TAC
     [then_
        (then_
           (then_
              (then_
                 (then_ (MATCH_MP_TAC MEASURABLE_COMPACT)
                    (MATCH_MP_TAC COMPACT_SUMS)) CONJ_TAC)
              (MATCH_MP_TAC COMPACT_INTER_CLOSED))
           (REWRITE_TAC
              [CLOSED_HALFSPACE_COMPONENT_LE; CLOSED_HALFSPACE_COMPONENT_GE]))
        (ASM_MESON_TAC [ELEMENTARY_COMPACT]);
     ALL_TAC])),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,602;
                          compact s [604]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ELEMENTARY_COMPACT]),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152;
                          compact s /\
                          closed
                          {(x :real^N) | real_le ((x :real^N)$k)
                                         (real_of_num 0)} [605]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CLOSED_HALFSPACE_COMPONENT_LE; CLOSED_HALFSPACE_COMPONENT_GE]),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,604;
                          compact
                          (s INTER {x | real_le (x$k) (real_of_num 0)}) [606]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COMPACT_INTER_CLOSED),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,605;
                          compact t [607]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ELEMENTARY_COMPACT]),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152;
                          compact t /\
                          closed
                          {(x :real^N) | real_le ((x :real^N)$k)
                                         (real_of_num 0)} [608]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CLOSED_HALFSPACE_COMPONENT_LE; CLOSED_HALFSPACE_COMPONENT_GE]),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,607;
                          compact
                          (t INTER {x | real_le (x$k) (real_of_num 0)}) [609]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COMPACT_INTER_CLOSED),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,608;
                          compact
                          (s INTER {x | real_le (x$k) (real_of_num 0)}) /\
                          compact
                          (t INTER {x | real_le (x$k) (real_of_num 0)}) [610]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,606,609;
                          compact
                          {vector_add x y | x IN
                                            s INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)} /\
                                            y IN
                                            t INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)}} [611]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COMPACT_SUMS),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,610;
                          measurable
                          {vector_add x y | x IN
                                            s INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)} /\
                                            y IN
                                            t INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)}} [612]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MEASURABLE_COMPACT),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,611;
                          compact s /\
                          closed
                          {(x :real^N) | real_ge ((x :real^N)$k)
                                         (real_of_num 0)} [613]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CLOSED_HALFSPACE_COMPONENT_LE; CLOSED_HALFSPACE_COMPONENT_GE]),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,604;
                          compact
                          (s INTER {x | real_ge (x$k) (real_of_num 0)}) [614]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COMPACT_INTER_CLOSED),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,613;
                          compact t /\
                          closed
                          {(x :real^N) | real_ge ((x :real^N)$k)
                                         (real_of_num 0)} [615]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CLOSED_HALFSPACE_COMPONENT_LE; CLOSED_HALFSPACE_COMPONENT_GE]),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,607;
                          compact
                          (t INTER {x | real_ge (x$k) (real_of_num 0)}) [616]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COMPACT_INTER_CLOSED),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,615;
                          compact
                          (s INTER {x | real_ge (x$k) (real_of_num 0)}) /\
                          compact
                          (t INTER {x | real_ge (x$k) (real_of_num 0)}) [617]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,614,616;
                          compact
                          {vector_add x y | x IN
                                            s INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)} /\
                                            y IN
                                            t INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)}} [618]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COMPACT_SUMS),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,617;
                          measurable
                          {vector_add x y | x IN
                                            s INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)} /\
                                            y IN
                                            t INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)}} [619]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MEASURABLE_COMPACT),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,618;
                          measurable
                          {vector_add x y | x IN
                                            s INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)} /\
                                            y IN
                                            t INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)}} /\
                          measurable
                          {vector_add x y | x IN
                                            s INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)} /\
                                            y IN
                                            t INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)}} [620]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,612,619;
                          measurable
                          ({vector_add x y | x IN
                                             s INTER
                                             {x | real_le (x$k)
                                                  (real_of_num 0)} /\
                                             y IN
                                             t INTER
                                             {x | real_le (x$k)
                                                  (real_of_num 0)}} UNION
                           {vector_add x y | x IN
                                             s INTER
                                             {x | real_ge (x$k)
                                                  (real_of_num 0)} /\
                                             y IN
                                             t INTER
                                             {x | real_ge (x$k)
                                                  (real_of_num 0)}}) [621]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MEASURABLE_UNION),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,620;
                          compact s /\
                          closed
                          {(x :real^N) | real_le ((x :real^N)$k)
                                         (real_of_num 0)} [622]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CLOSED_HALFSPACE_COMPONENT_LE; CLOSED_HALFSPACE_COMPONENT_GE]),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,604;
                          compact
                          (s INTER {x | real_le (x$k) (real_of_num 0)}) [623]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COMPACT_INTER_CLOSED),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,622;
                          compact s /\
                          closed
                          {(x :real^N) | real_ge ((x :real^N)$k)
                                         (real_of_num 0)} [624]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CLOSED_HALFSPACE_COMPONENT_LE; CLOSED_HALFSPACE_COMPONENT_GE]),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,604;
                          compact
                          (s INTER {x | real_ge (x$k) (real_of_num 0)}) [625]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COMPACT_INTER_CLOSED),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,624;
                          compact
                          (s INTER {x | real_le (x$k) (real_of_num 0)}) /\
                          compact
                          (s INTER {x | real_ge (x$k) (real_of_num 0)}) [626]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,623,625;
                          compact
                          (s INTER {x | real_le (x$k) (real_of_num 0)} UNION
                           s INTER {x | real_ge (x$k) (real_of_num 0)}) [627]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COMPACT_UNION),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,626;
                          compact t /\
                          closed
                          {(x :real^N) | real_le ((x :real^N)$k)
                                         (real_of_num 0)} [628]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CLOSED_HALFSPACE_COMPONENT_LE; CLOSED_HALFSPACE_COMPONENT_GE]),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,607;
                          compact
                          (t INTER {x | real_le (x$k) (real_of_num 0)}) [629]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COMPACT_INTER_CLOSED),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,628;
                          compact t /\
                          closed
                          {(x :real^N) | real_ge ((x :real^N)$k)
                                         (real_of_num 0)} [630]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CLOSED_HALFSPACE_COMPONENT_LE; CLOSED_HALFSPACE_COMPONENT_GE]),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,607;
                          compact
                          (t INTER {x | real_ge (x$k) (real_of_num 0)}) [631]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COMPACT_INTER_CLOSED),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,630;
                          compact
                          (t INTER {x | real_le (x$k) (real_of_num 0)}) /\
                          compact
                          (t INTER {x | real_ge (x$k) (real_of_num 0)}) [632]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,629,631;
                          compact
                          (t INTER {x | real_le (x$k) (real_of_num 0)} UNION
                           t INTER {x | real_ge (x$k) (real_of_num 0)}) [633]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COMPACT_UNION),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,632;
                          compact
                          (s INTER {x | real_le (x$k) (real_of_num 0)} UNION
                           s INTER {x | real_ge (x$k) (real_of_num 0)}) /\
                          compact
                          (t INTER {x | real_le (x$k) (real_of_num 0)} UNION
                           t INTER {x | real_ge (x$k) (real_of_num 0)}) [634]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,627,633;
                          compact
                          {vector_add x y | x IN
                                            s INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)} UNION
                                            s INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)} /\
                                            y IN
                                            t INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)} UNION
                                            t INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)}} [635]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COMPACT_SUMS),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,634;
                          measurable
                          {vector_add x y | x IN
                                            s INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)} UNION
                                            s INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)} /\
                                            y IN
                                            t INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)} UNION
                                            t INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)}} [636]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MEASURABLE_COMPACT),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,635;
                          {vector_add x y | x IN
                                            s INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)} /\
                                            y IN
                                            t INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)}} UNION
                          {vector_add x y | x IN
                                            s INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)} /\
                                            y IN
                                            t INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)}} SUBSET
                          {vector_add x y | x IN
                                            s INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)} UNION
                                            s INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)} /\
                                            y IN
                                            t INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)} UNION
                                            t INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)}} [637]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SET_TAC []),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152;
                          measurable
                          ({vector_add x y | x IN
                                             s INTER
                                             {x | real_le (x$k)
                                                  (real_of_num 0)} /\
                                             y IN
                                             t INTER
                                             {x | real_le (x$k)
                                                  (real_of_num 0)}} UNION
                           {vector_add x y | x IN
                                             s INTER
                                             {x | real_ge (x$k)
                                                  (real_of_num 0)} /\
                                             y IN
                                             t INTER
                                             {x | real_ge (x$k)
                                                  (real_of_num 0)}}) /\
                          measurable
                          {vector_add x y | x IN
                                            s INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)} UNION
                                            s INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)} /\
                                            y IN
                                            t INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)} UNION
                                            t INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)}} /\
                          {vector_add x y | x IN
                                            s INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)} /\
                                            y IN
                                            t INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)}} UNION
                          {vector_add x y | x IN
                                            s INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)} /\
                                            y IN
                                            t INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)}} SUBSET
                          {vector_add x y | x IN
                                            s INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)} UNION
                                            s INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)} /\
                                            y IN
                                            t INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)} UNION
                                            t INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)}} [638]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,621,636,637;
                          real_le
                          (measure
                          ({vector_add x y | x IN
                                             s INTER
                                             {x | real_le (x$k)
                                                  (real_of_num 0)} /\
                                             y IN
                                             t INTER
                                             {x | real_le (x$k)
                                                  (real_of_num 0)}} UNION
                           {vector_add x y | x IN
                                             s INTER
                                             {x | real_ge (x$k)
                                                  (real_of_num 0)} /\
                                             y IN
                                             t INTER
                                             {x | real_ge (x$k)
                                                  (real_of_num 0)}}))
                          (measure
                          {vector_add x y | x IN
                                            s INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)} UNION
                                            s INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)} /\
                                            y IN
                                            t INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)} UNION
                                            t INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)}}) [639]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MEASURE_SUBSET),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,638;
                          measure
                          ({vector_add x y | x IN
                                             s INTER
                                             {x | real_le (x$k)
                                                  (real_of_num 0)} /\
                                             y IN
                                             t INTER
                                             {x | real_le (x$k)
                                                  (real_of_num 0)}} UNION
                           {vector_add x y | x IN
                                             s INTER
                                             {x | real_ge (x$k)
                                                  (real_of_num 0)} /\
                                             y IN
                                             t INTER
                                             {x | real_ge (x$k)
                                                  (real_of_num 0)}}) =
                          real_add
                          (measure
                          {vector_add x y | x IN
                                            s INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)} /\
                                            y IN
                                            t INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)}})
                          (measure
                          {vector_add x y | x IN
                                            s INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)} /\
                                            y IN
                                            t INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)}})
                          ==> real_le
                              (real_add
                               (measure
                               {vector_add x y | x IN
                                                 s INTER
                                                 {x | real_le (x$k)
                                                      (real_of_num 0)} /\
                                                 y IN
                                                 t INTER
                                                 {x | real_le (x$k)
                                                      (real_of_num 0)}})
                              (measure
                              {vector_add x y | x IN
                                                s INTER
                                                {x | real_ge (x$k)
                                                     (real_of_num 0)} /\
                                                y IN
                                                t INTER
                                                {x | real_ge (x$k)
                                                     (real_of_num 0)}}))
                              (measure
                              {vector_add x y | x IN
                                                s INTER
                                                {x | real_le (x$k)
                                                     (real_of_num 0)} UNION
                                                s INTER
                                                {x | real_ge (x$k)
                                                     (real_of_num 0)} /\
                                                y IN
                                                t INTER
                                                {x | real_le (x$k)
                                                     (real_of_num 0)} UNION
                                                t INTER
                                                {x | real_ge (x$k)
                                                     (real_of_num 0)}}) [640]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,639;
                          (measurable
                           {vector_add x y | x IN
                                             s INTER
                                             {x | real_le (x$k)
                                                  (real_of_num 0)} /\
                                             y IN
                                             t INTER
                                             {x | real_le (x$k)
                                                  (real_of_num 0)}} /\
                           measurable
                           {vector_add x y | x IN
                                             s INTER
                                             {x | real_ge (x$k)
                                                  (real_of_num 0)} /\
                                             y IN
                                             t INTER
                                             {x | real_ge (x$k)
                                                  (real_of_num 0)}} /\
                           negligible
                           ({vector_add x y | x IN
                                              s INTER
                                              {x | real_le (x$k)
                                                   (real_of_num 0)} /\
                                              y IN
                                              t INTER
                                              {x | real_le (x$k)
                                                   (real_of_num 0)}} INTER
                            {vector_add x y | x IN
                                              s INTER
                                              {x | real_ge (x$k)
                                                   (real_of_num 0)} /\
                                              y IN
                                              t INTER
                                              {x | real_ge (x$k)
                                                   (real_of_num 0)}})
                           ==> measure
                               ({vector_add x y | x IN
                                                  s INTER
                                                  {x | real_le (x$k)
                                                       (real_of_num 0)} /\
                                                  y IN
                                                  t INTER
                                                  {x | real_le (x$k)
                                                       (real_of_num 0)}} UNION
                                {vector_add x y | x IN
                                                  s INTER
                                                  {x | real_ge (x$k)
                                                       (real_of_num 0)} /\
                                                  y IN
                                                  t INTER
                                                  {x | real_ge (x$k)
                                                       (real_of_num 0)}}) =
                               real_add
                               (measure
                               {vector_add x y | x IN
                                                 s INTER
                                                 {x | real_le (x$k)
                                                      (real_of_num 0)} /\
                                                 y IN
                                                 t INTER
                                                 {x | real_le (x$k)
                                                      (real_of_num 0)}})
                               (measure
                               {vector_add x y | x IN
                                                 s INTER
                                                 {x | real_ge (x$k)
                                                      (real_of_num 0)} /\
                                                 y IN
                                                 t INTER
                                                 {x | real_ge (x$k)
                                                      (real_of_num 0)}}))
                          ==> real_le
                              (real_add
                               (measure
                               {vector_add x y | x IN
                                                 s INTER
                                                 {x | real_le (x$k)
                                                      (real_of_num 0)} /\
                                                 y IN
                                                 t INTER
                                                 {x | real_le (x$k)
                                                      (real_of_num 0)}})
                              (measure
                              {vector_add x y | x IN
                                                s INTER
                                                {x | real_ge (x$k)
                                                     (real_of_num 0)} /\
                                                y IN
                                                t INTER
                                                {x | real_ge (x$k)
                                                     (real_of_num 0)}}))
                              (measure
                              {vector_add x y | x IN
                                                s INTER
                                                {x | real_le (x$k)
                                                     (real_of_num 0)} UNION
                                                s INTER
                                                {x | real_ge (x$k)
                                                     (real_of_num 0)} /\
                                                y IN
                                                t INTER
                                                {x | real_le (x$k)
                                                     (real_of_num 0)} UNION
                                                t INTER
                                                {x | real_ge (x$k)
                                                     (real_of_num 0)}}) [641]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,603,640;
                          real_le
                          (real_add
                           (measure
                           {vector_add x y | x IN
                                             s INTER
                                             {x | real_le (x$k)
                                                  (real_of_num 0)} /\
                                             y IN
                                             t INTER
                                             {x | real_le (x$k)
                                                  (real_of_num 0)}})
                          (measure
                          {vector_add x y | x IN
                                            s INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)} /\
                                            y IN
                                            t INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)}}))
                          (measure
                          {vector_add x y | x IN
                                            s INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)} UNION
                                            s INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)} /\
                                            y IN
                                            t INTER
                                            {x | real_le (x$k)
                                                 (real_of_num 0)} UNION
                                            t INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)}}) [642]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (W
  ((o)
     ((o) ((o) MP_TAC (PART_MATCH ((o) rand rand) MEASURE_NEGLIGIBLE_UNION))
        lhand) snd)),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,641;
                          s =
                          s INTER {x | real_le (x$k) (real_of_num 0)} UNION
                          s INTER {x | real_ge (x$k) (real_of_num 0)} /\
                          t =
                          t INTER {x | real_le (x$k) (real_of_num 0)} UNION
                          t INTER {x | real_ge (x$k) (real_of_num 0)}
                          ==> real_le
                              (real_add
                               (measure
                               {vector_add x y | x IN
                                                 s INTER
                                                 {x | real_le (x$k)
                                                      (real_of_num 0)} /\
                                                 y IN
                                                 t INTER
                                                 {x | real_le (x$k)
                                                      (real_of_num 0)}})
                              (measure
                              {vector_add x y | x IN
                                                s INTER
                                                {x | real_ge (x$k)
                                                     (real_of_num 0)} /\
                                                y IN
                                                t INTER
                                                {x | real_ge (x$k)
                                                     (real_of_num 0)}}))
                              (measure
                              {vector_add x y | x IN s /\ y IN t}) [643]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> GEN_REWRITE_TAC ((o) RAND_CONV ONCE_DEPTH_CONV) [th])),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,642;
                          real_le
                          (real_add
                           (measure
                           {vector_add x y | x IN
                                             s INTER
                                             {x | real_le (x$k)
                                                  (real_of_num 0)} /\
                                             y IN
                                             t INTER
                                             {x | real_le (x$k)
                                                  (real_of_num 0)}})
                          (measure
                          {vector_add x y | x IN
                                            s INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)} /\
                                            y IN
                                            t INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)}}))
                          (measure {vector_add x y | x IN s /\ y IN t}) [644]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "s = (s INTER {x:real^N | x$k <= &0}) UNION (s INTER {x | x$k >= &0}) /\\\n      t = (t INTER {x:real^N | x$k <= &0}) UNION (t INTER {x | x$k >= &0})")
  MP_TAC),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,595,643;
                          real_le
                          (real_add
                           (measure
                           {vector_add x y | x IN UNIONS dl /\
                                             y IN
                                             t INTER
                                             {x | real_le (x$k)
                                                  (real_of_num 0)}})
                          (measure
                          {vector_add x y | x IN UNIONS dr /\
                                            y IN
                                            t INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)}}))
                          (real_add
                           (measure
                           {vector_add x y | x IN
                                             s INTER
                                             {x | real_le (x$k)
                                                  (real_of_num 0)} /\
                                             y IN
                                             t INTER
                                             {x | real_le (x$k)
                                                  (real_of_num 0)}})
                          (measure
                          {vector_add x y | x IN
                                            s INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)} /\
                                            y IN
                                            t INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)}})) /\
                          real_le
                          (real_add
                           (measure
                           {vector_add x y | x IN
                                             s INTER
                                             {x | real_le (x$k)
                                                  (real_of_num 0)} /\
                                             y IN
                                             t INTER
                                             {x | real_le (x$k)
                                                  (real_of_num 0)}})
                          (measure
                          {vector_add x y | x IN
                                            s INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)} /\
                                            y IN
                                            t INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)}}))
                          (measure {vector_add x y | x IN s /\ y IN t}) [645]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,591,644;
                          ?y.
                              real_le
                              (real_add
                               (measure
                               {vector_add x y | x IN UNIONS dl /\
                                                 y IN
                                                 t INTER
                                                 {x | real_le (x$k)
                                                      (real_of_num 0)}})
                              (measure
                              {vector_add x y | x IN UNIONS dr /\
                                                y IN
                                                t INTER
                                                {x | real_ge (x$k)
                                                     (real_of_num 0)}}))
                              y /\
                              real_le y
                              (measure
                              {vector_add x y | x IN s /\ y IN t}) [646]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "measure {x + y:real^N | x IN (s INTER {x | x$k <= &0}) /\\\n                              y IN (t INTER {x | x$k <= &0})} +\n      measure {x + y:real^N | x IN (s INTER {x | x$k >= &0}) /\\\n                              y IN (t INTER {x | x$k >= &0})}")),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,645;
                          real_le
                          (real_add
                           (measure
                           {vector_add x y | x IN UNIONS dl /\
                                             y IN
                                             t INTER
                                             {x | real_le (x$k)
                                                  (real_of_num 0)}})
                          (measure
                          {vector_add x y | x IN UNIONS dr /\
                                            y IN
                                            t INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)}}))
                          (measure {vector_add x y | x IN s /\ y IN t}) [647]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,646;
                          real_le
                          (real_pow
                           (real_add (root (dimindex (:N)) (measure s))
                           (root (dimindex (:N)) (measure t)))
                          (dimindex (:N)))
                          (real_add
                           (measure
                           {vector_add x y | x IN UNIONS dl /\
                                             y IN
                                             t INTER
                                             {x | real_le (x$k)
                                                  (real_of_num 0)}})
                          (measure
                          {vector_add x y | x IN UNIONS dr /\
                                            y IN
                                            t INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)}})) /\
                          real_le
                          (real_add
                           (measure
                           {vector_add x y | x IN UNIONS dl /\
                                             y IN
                                             t INTER
                                             {x | real_le (x$k)
                                                  (real_of_num 0)}})
                          (measure
                          {vector_add x y | x IN UNIONS dr /\
                                            y IN
                                            t INTER
                                            {x | real_ge (x$k)
                                                 (real_of_num 0)}}))
                          (measure {vector_add x y | x IN s /\ y IN t}) [648]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,587,647;
                          ?y.
                              real_le
                              (real_pow
                               (real_add
                                (root (dimindex (:N)) (measure s))
                               (root (dimindex (:N)) (measure t)))
                              (dimindex (:N)))
                              y /\
                              real_le y
                              (measure
                              {vector_add x y | x IN s /\ y IN t}) [649]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "measure {x + y:real^N | x IN UNIONS dl /\\ y IN (t INTER {x | x$k <= &0})} +\n    measure {x + y | x IN UNIONS dr /\\ y IN (t INTER {x | x$k >= &0})}")),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,648;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,152,649;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "dr = {l INTER {x:real^N | x$k >= &0} |l|\n                    l IN d1 DELETE i /\\ ~(l INTER {x | x$k >= &0} = {})}")),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,150,151;
                      real_le
                      (real_pow
                       (real_add (root (dimindex (:N)) (measure s))
                       (root (dimindex (:N)) (measure t)))
                      (dimindex (:N)))
                      (measure {vector_add x y | x IN s /\ y IN t}) [650]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "dl = {l INTER {x:real^N | x$k <= &0} |l|\n                    l IN d1 DELETE j /\\ ~(l INTER {x | x$k <= &0} = {})}")),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,149;
                      real_le
                      (real_add (root (dimindex (:N)) (measure s))
                      (root (dimindex (:N)) (measure t)))
                      (root (dimindex (:N))
                      (measure {vector_add x y | x IN s /\ y IN t})) =
                      real_le
                      (real_pow
                       (real_add (root (dimindex (:N)) (measure s))
                       (root (dimindex (:N)) (measure t)))
                      (dimindex (:N)))
                      (measure {vector_add x y | x IN s /\ y IN t})
                      ==> real_le
                          (real_pow
                           (real_add (root (dimindex (:N)) (measure s))
                           (root (dimindex (:N)) (measure t)))
                          (dimindex (:N)))
                          (measure {vector_add x y | x IN s /\ y IN t}) [651]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,650;
                      (~(dimindex (:N) = 0) /\
                       real_le (real_of_num 0)
                       (real_add (root (dimindex (:N)) (measure s))
                       (root (dimindex (:N)) (measure t)))
                       ==> real_le
                           (real_add (root (dimindex (:N)) (measure s))
                           (root (dimindex (:N)) (measure t)))
                           (root (dimindex (:N))
                           (measure
                           {vector_add x y | x IN s /\ y IN t})) =
                           real_le
                           (real_pow
                            (real_add
                             (root (dimindex (:N)) (measure s))
                            (root (dimindex (:N)) (measure t)))
                           (dimindex (:N)))
                           (measure
                           {vector_add x y | x IN s /\ y IN t}))
                      ==> real_le
                          (real_add (root (dimindex (:N)) (measure s))
                          (root (dimindex (:N)) (measure t)))
                          (root (dimindex (:N))
                          (measure {vector_add x y | x IN s /\ y IN t})) [652]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [DIMINDEX_NONZERO; MEASURE_POS_LE; ROOT_POS_LE; REAL_LE_ADD]),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,651;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (W ((o) ((o) MP_TAC (PART_MATCH ((o) lhs rand) REAL_LE_ROOT)) snd)),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,148,147,652;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "FINITE(d1:(real^N->bool)->bool) /\\\n                FINITE(d2:(real^N->bool)->bool)")
  STRIP_ASSUME_TAC),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,144,143,145,146;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "&0 < measure(s:real^N->bool) /\\ &0 < measure(t:real^N->bool)")
  STRIP_ASSUME_TAC),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,140,141,142;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "measurable {x + y:real^N | x IN s /\\ y IN t}")
  ASSUME_TAC),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,135,134,138,139;
              real_le
              (real_add (root (dimindex (:N)) (measure s))
              (root (dimindex (:N)) (measure t)))
              (root (dimindex (:N))
              (measure {vector_add x y | x IN s /\ y IN t})) [653]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "measurable(s:real^N->bool) /\\ measurable(t:real^N->bool)")
  STRIP_ASSUME_TAC),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,132,133;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_ge]),16,131,130,129,128,127,126,125,124,123,122,121,120,119,118,117,116,115,114,653;
            !(d1 :(real^N->bool)->bool) d2 s t i j k.
                CARD (d1 :(real^N->bool)->bool) + CARD d2 = n /\
                1 <= k /\
                k <= dimindex (:N) /\
                ~(i = j) /\
                i IN (d1 :(real^N->bool)->bool) /\
                i SUBSET {x | real_le (x$k) (real_of_num 0)} /\
                ~negligible i /\
                j IN (d1 :(real^N->bool)->bool) /\
                j SUBSET {x | real_ge (x$k) (real_of_num 0)} /\
                ~negligible j /\
                real_div
                (measure (t INTER {x | real_le (x$k) (real_of_num 0)}))
                (measure t) =
                real_div
                (measure (s INTER {x | real_le (x$k) (real_of_num 0)}))
                (measure s) /\
                real_div
                (measure (t INTER {x | real_ge (x$k) (real_of_num 0)}))
                (measure t) =
                real_div
                (measure (s INTER {x | real_ge (x$k) (real_of_num 0)}))
                (measure s) /\
                ~(s = {}) /\
                ~(t = {}) /\
                ~negligible s /\
                ~negligible t /\
                (d1 :(real^N->bool)->bool) division_of s /\
                d2 division_of t
                ==> real_ge
                    (root (dimindex (:N))
                    (measure {vector_add x y | x IN s /\ y IN t}))
                    (real_add (root (dimindex (:N)) (measure s))
                    (root (dimindex (:N)) (measure t))) [654]
              by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),16,113;
            (!(d1 :(real^N->bool)->bool).
             !d2 s t i j k.
                 CARD d1 + CARD d2 = n /\
                 1 <= k /\
                 k <= dimindex (:N) /\
                 ~(i = j) /\
                 i IN d1 /\
                 i SUBSET {x | real_le (x$k) (real_of_num 0)} /\
                 ~negligible i /\
                 j IN d1 /\
                 j SUBSET {x | real_ge (x$k) (real_of_num 0)} /\
                 ~negligible j /\
                 real_div
                 (measure
                 (t INTER {x | real_le (x$k) (real_of_num 0)}))
                 (measure t) =
                 real_div
                 (measure
                 (s INTER {x | real_le (x$k) (real_of_num 0)}))
                 (measure s) /\
                 real_div
                 (measure
                 (t INTER {x | real_ge (x$k) (real_of_num 0)}))
                 (measure t) =
                 real_div
                 (measure
                 (s INTER {x | real_ge (x$k) (real_of_num 0)}))
                 (measure s) /\
                 ~(s = {}) /\
                 ~(t = {}) /\
                 ~negligible s /\
                 ~negligible t /\
                 d1 division_of s /\
                 d2 division_of t
                 ==> real_ge
                     (root (dimindex (:N))
                     (measure {vector_add x y | x IN s /\ y IN t}))
                     (real_add (root (dimindex (:N)) (measure s))
                     (root (dimindex (:N)) (measure t))))
            ==> (!(d1 :(real^N->bool)->bool).
                 !d2 s t i j k.
                     CARD d1 + CARD d2 = n /\
                     1 <= k /\
                     k <= dimindex (:N) /\
                     ~(i = j) /\
                     i IN d1 /\
                     i SUBSET {x | real_le (x$k) (real_of_num 0)} /\
                     j IN d1 /\
                     j SUBSET {x | real_ge (x$k) (real_of_num 0)} /\
                     ~negligible i /\
                     ~negligible j /\
                     ~(s = {}) /\
                     ~(t = {}) /\
                     ~negligible s /\
                     ~negligible t /\
                     d1 division_of s /\
                     d2 division_of t
                     ==> real_ge
                         (root (dimindex (:N))
                         (measure {vector_add x y | x IN s /\ y IN t}))
                         (real_add (root (dimindex (:N)) (measure s))
                         (root (dimindex (:N)) (measure t)))) [655]
            proof
              assume (!(d1 :(real^N->bool)->bool).
                      !d2 s t i j k.
                          CARD d1 + CARD d2 = n /\
                          1 <= k /\
                          k <= dimindex (:N) /\
                          ~(i = j) /\
                          i IN d1 /\
                          i SUBSET {x | real_le (x$k) (real_of_num 0)} /\
                          ~negligible i /\
                          j IN d1 /\
                          j SUBSET {x | real_ge (x$k) (real_of_num 0)} /\
                          ~negligible j /\
                          real_div
                          (measure
                          (t INTER {x | real_le (x$k) (real_of_num 0)}))
                          (measure t) =
                          real_div
                          (measure
                          (s INTER {x | real_le (x$k) (real_of_num 0)}))
                          (measure s) /\
                          real_div
                          (measure
                          (t INTER {x | real_ge (x$k) (real_of_num 0)}))
                          (measure t) =
                          real_div
                          (measure
                          (s INTER {x | real_ge (x$k) (real_of_num 0)}))
                          (measure s) /\
                          ~(s = {}) /\
                          ~(t = {}) /\
                          ~negligible s /\
                          ~negligible t /\
                          d1 division_of s /\
                          d2 division_of t
                          ==> real_ge
                              (root (dimindex (:N))
                              (measure
                              {vector_add x y | x IN s /\ y IN t}))
                              (real_add
                               (root (dimindex (:N)) (measure s))
                              (root (dimindex (:N)) (measure t)))) [656];
              !i j s t k d1 (d2 :(real^N->bool)->bool).
                  (d2 :(real^N->bool)->bool) division_of t
                  ==> d1 division_of s
                  ==> ~negligible t
                  ==> ~negligible s
                  ==> ~(t = {})
                  ==> ~(s = {})
                  ==> ~negligible j
                  ==> ~negligible i
                  ==> j SUBSET {x | real_ge (x$k) (real_of_num 0)}
                  ==> j IN d1
                  ==> i SUBSET {x | real_le (x$k) (real_of_num 0)}
                  ==> i IN d1
                  ==> ~(i = j)
                  ==> k <= dimindex (:N)
                  ==> 1 <= k
                  ==> CARD d1 + CARD (d2 :(real^N->bool)->bool) = n
                  ==> real_ge
                      (root (dimindex (:N))
                      (measure {vector_add x y | x IN s /\ y IN t}))
                      (real_add (root (dimindex (:N)) (measure s))
                      (root (dimindex (:N)) (measure t))) [657]
              proof
                let i j s t be real^N->bool;
                let k be num;
                let d1 d2 be (real^N->bool)->bool;
                assume d2 division_of t [658];
                assume d1 division_of s [659];
                assume ~negligible t [660];
                assume ~negligible s [661];
                assume ~(t = {}) [662];
                assume ~(s = {}) [663];
                assume ~negligible j [664];
                assume ~negligible i [665];
                assume j SUBSET {x | real_ge (x$k) (real_of_num 0)} [666];
                assume j IN d1 [667];
                assume i SUBSET {x | real_le (x$k) (real_of_num 0)} [668];
                assume i IN d1 [669];
                assume ~(i = j) [670];
                assume k <= dimindex (:N) [671];
                assume 1 <= k [672];
                assume CARD d1 + CARD d2 = n [673];
                real_lt (real_of_num 0) (measure s) /\
                real_lt (real_of_num 0) (measure t) [674]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MEASURABLE_MEASURE_POS_LT; MEASURABLE_ELEMENTARY]),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658;
                real_lt (real_of_num 0) (measure t)
                ==> real_lt (real_of_num 0) (measure s)
                ==> real_ge
                    (root (dimindex (:N))
                    (measure {vector_add x y | x IN s /\ y IN t}))
                    (real_add (root (dimindex (:N)) (measure s))
                    (root (dimindex (:N)) (measure t))) [675]
                proof
                  assume real_lt (real_of_num 0) (measure t) [676];
                  assume real_lt (real_of_num 0) (measure s) [677];
                  compact s [678]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ELEMENTARY_COMPACT]),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676;
                  compact s /\
                  closed
                  {(x :real^N) | real_le ((x :real^N)$k)
                                 (real_of_num 0)} [679]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CLOSED_HALFSPACE_COMPONENT_LE]),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,678;
                  compact (s INTER {x | real_le (x$k) (real_of_num 0)}) [680]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COMPACT_INTER_CLOSED),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,679;
                  measurable
                  (s INTER {x | real_le (x$k) (real_of_num 0)}) [681]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MEASURABLE_COMPACT),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,680;
                  real_le (real_of_num 0)
                  (measure
                  (s INTER {x | real_le (x$k) (real_of_num 0)})) [682]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MEASURE_POS_LE),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,681;
                  compact s /\
                  closed
                  {(x :real^N) | real_le ((x :real^N)$k)
                                 (real_of_num 0)} [683]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CLOSED_HALFSPACE_COMPONENT_LE]),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,678;
                  compact (s INTER {x | real_le (x$k) (real_of_num 0)}) [684]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COMPACT_INTER_CLOSED),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,683;
                  measurable
                  (s INTER {x | real_le (x$k) (real_of_num 0)}) [685]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MEASURABLE_COMPACT),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,684;
                  measurable s [686]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MEASURABLE_ELEMENTARY]),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676;
                  s INTER {x | real_le (x$k) (real_of_num 0)} SUBSET s [687]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SET_TAC []),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676;
                  measurable
                  (s INTER {x | real_le (x$k) (real_of_num 0)}) /\
                  measurable s /\
                  s INTER {x | real_le (x$k) (real_of_num 0)} SUBSET s [688]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,685,686,687;
                  real_le
                  (measure
                  (s INTER {x | real_le (x$k) (real_of_num 0)}))
                  (measure s) [689]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MEASURE_SUBSET),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,688;
                  real_le
                  (measure
                  (s INTER {x | real_le (x$k) (real_of_num 0)}))
                  (real_mul (real_of_num 1) (measure s)) [690]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_LID]),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,689;
                  real_le (real_of_num 0)
                  (measure
                  (s INTER {x | real_le (x$k) (real_of_num 0)})) /\
                  real_le
                  (measure
                  (s INTER {x | real_le (x$k) (real_of_num 0)}))
                  (real_mul (real_of_num 1) (measure s)) [691]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,682,690;
                  real_le (real_of_num 0)
                  (real_div
                   (measure
                   (s INTER {x | real_le (x$k) (real_of_num 0)}))
                  (measure s)) /\
                  real_le
                  (real_div
                   (measure
                   (s INTER {x | real_le (x$k) (real_of_num 0)}))
                  (measure s))
                  (real_of_num 1) [692]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ; REAL_MUL_LZERO]),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,691;
                  !u.
                      real_le (real_of_num 0) u /\
                      real_le u (real_of_num 1)
                      ==> (?a.
                               real_div
                               (measure
                               (t INTER {x | real_le (x$k) a}))
                               (measure t) =
                               u) [693]
                  proof
                    let u be real;
                    real_le u (real_of_num 1)
                    ==> real_le (real_of_num 0) u
                    ==> (?a.
                             real_div
                             (measure (t INTER {x | real_le (x$k) a}))
                             (measure t) =
                             u) [694]
                    proof
                      assume real_le u (real_of_num 1) [695];
                      assume real_le (real_of_num 0) u [696];
                      bounded t [697]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ELEMENTARY_BOUNDED]),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,696,695;
                      !b.
                          real_lt (real_of_num 0) b /\
                          (!x. x IN t ==> real_le (vector_norm x) b)
                          ==> real_lt (real_of_num 0) b /\
                              (!x.
                                   x IN t
                                   ==> real_le (real_abs (x$k)) b) [698]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [COMPONENT_LE_NORM; REAL_LE_TRANS]),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,696,695;
                      (?b.
                           real_lt (real_of_num 0) b /\
                           (!x. x IN t ==> real_le (vector_norm x) b))
                      ==> (?b.
                               real_lt (real_of_num 0) b /\
                               (!x.
                                    x IN t
                                    ==> real_le (real_abs (x$k)) b)) [699]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,696,695,698;
                      bounded t
                      ==> (?b.
                               real_lt (real_of_num 0) b /\
                               (!x.
                                    x IN t
                                    ==> real_le (real_abs (x$k)) b)) [700]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [BOUNDED_POS]),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,696,695,699;
                      ?b.
                          real_lt (real_of_num 0) b /\
                          (!x. x IN t ==> real_le (real_abs (x$k)) b) [701]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "bounded(t:real^N->bool)") MP_TAC),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,696,695,697,700;
                      !b.
                          (!x. x IN t ==> real_le (real_abs (x$k)) b)
                          ==> real_lt (real_of_num 0) b
                          ==> (?a.
                                   real_div
                                   (measure
                                   (t INTER {x | real_le (x$k) a}))
                                   (measure t) =
                                   u) [702]
                      proof
                        let b be real;
                        assume !x.
                                   x IN t
                                   ==> real_le (real_abs (x$k)) b [703];
                        assume real_lt (real_of_num 0) b [704];
                        real_le (real_neg b) b [705]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,696,695,704,703;
                        (!x.
                            x IN closed_real_interval [real_neg b,b]
                            ==> (\a.
                                     measure
                                     (t INTER {x | real_le (x$k) a})) real_continuous
                                atreal x within
                                closed_real_interval [real_neg b,b]) [706]
                        proof
                          let x be real;
                          (x IN closed_real_interval [real_neg b,b]
                          ==> (\a.
                                   measure
                                   (t INTER {x | real_le (x$k) a})) real_continuous
                              atreal x within
                              closed_real_interval [real_neg b,b]) [707]
                          proof
                            assume (x IN
                                   closed_real_interval [real_neg b,b]) [708];
                            measurable t /\
                            1 <= k /\
                            k <= dimindex (:N) [709]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MEASURABLE_ELEMENTARY]),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,696,695,704,703,708;
                            (\a.
                                 measure
                                 (t INTER {x | real_le (x$k) a})) real_continuous
                            atreal x [710]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_CONTINUOUS_MEASURE_IN_HALFSPACE_LE),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,696,695,704,703,708,709;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_WITHINREAL),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,696,695,704,703,708,710;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,696,695,704,703,707;
                        ((\a. measure (t INTER {x | real_le (x$k) a})) real_continuous_on
                        closed_real_interval [real_neg b,b]) [711]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN]),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,696,695,704,703,706;
                        ((\a.
                             real_mul
                             (measure (t INTER {x | real_le (x$k) a}))
                             (real_inv (measure t))) real_continuous_on
                        closed_real_interval [real_neg b,b]) [712]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_CONTINUOUS_ON_RMUL),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,696,695,704,703,711;
                        ((\a.
                             real_div
                             (measure (t INTER {x | real_le (x$k) a}))
                             (measure t)) real_continuous_on
                        closed_real_interval [real_neg b,b]) [713]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_div]),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,696,695,704,703,712;
                        !x.
                            x IN t /\ real_le (x$k) (real_neg b)
                            ==> real_le (real_neg b) (x$k) [714]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_ARITH (parse_term "abs x <= b ==> --b <= x")]),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,695,704,703;
                        t INTER {x | real_le (x$k) (real_neg b)} SUBSET
                        {x | x$k = real_neg b} [715]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [SUBSET; IN_INTER; IN_ELIM_THM; GSYM REAL_LE_ANTISYM]),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,695,704,703,714;
                        negligible
                        {(x :real^N) | (x :real^N)$k = real_neg b} /\
                        t INTER
                        {(x :real^N) | real_le ((x :real^N)$k)
                                       (real_neg b)} SUBSET
                        {(x :real^N) | (x :real^N)$k = real_neg b} [716]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [NEGLIGIBLE_STANDARD_HYPERPLANE]),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,695,704,703,715;
                        ?s.
                            negligible s /\
                            t INTER {x | real_le (x$k) (real_neg b)} SUBSET
                            s [717]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "{x:real^N | x$k = --b}")),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,695,704,703,716;
                        negligible
                        (t INTER {x | real_le (x$k) (real_neg b)}) [718]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NEGLIGIBLE_SUBSET),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,695,704,703,717;
                        measure
                        (t INTER {x | real_le (x$k) (real_neg b)}) =
                        (real_of_num 0) [719]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MEASURE_EQ_0),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,695,704,703,718;
                        measure
                        (t INTER {x | real_le (x$k) (real_neg b)}) =
                        (real_of_num 0) \/
                        real_inv (measure t) = (real_of_num 0) [720]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ1_TAC),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,695,704,703,719;
                        real_div
                        (measure
                        (t INTER {x | real_le (x$k) (real_neg b)}))
                        (measure t) =
                        (real_of_num 0) [721]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_div; REAL_ENTIRE]),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,695,704,703,720;
                        real_le
                        (real_div
                         (measure
                         (t INTER {x | real_le (x$k) (real_neg b)}))
                        (measure t))
                        u [722]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC
     (MATCH_MP (REAL_ARITH (parse_term "&0 <= u ==> x = &0 ==> x <= u"))))),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,696,695,704,703,721;
                        !x. (x IN t /\ real_le (x$k) b) = (x IN t) [723]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_ARITH (parse_term "abs x <= b ==> x <= b")]),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,696,704,703;
                        t INTER {x | real_le (x$k) b} = t [724]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_INTER; IN_ELIM_THM]),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,696,704,703,723;
                        measure (t INTER {x | real_le (x$k) b}) =
                        measure t [725]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,696,704,703,724;
                        real_div
                        (measure (t INTER {x | real_le (x$k) b}))
                        (measure t) =
                        (real_of_num 1) [726]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_EQ_LDIV_EQ; REAL_MUL_LID]),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,696,704,703,725;
                        real_le u
                        (real_div
                         (measure (t INTER {x | real_le (x$k) b}))
                        (measure t)) [727]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC
     (MATCH_MP (REAL_ARITH (parse_term "u <= &1 ==> x = &1 ==> u <= x"))))),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,696,695,704,703,726;
                        real_le (real_neg b) b /\
                        (\a.
                             real_div
                             (measure (t INTER {x | real_le (x$k) a}))
                             (measure t)) real_continuous_on
                        closed_real_interval [real_neg b,b] /\
                        real_le
                        (real_div
                         (measure
                         (t INTER {x | real_le (x$k) (real_neg b)}))
                        (measure t))
                        u /\
                        real_le u
                        (real_div
                         (measure (t INTER {x | real_le (x$k) b}))
                        (measure t)) [728]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 4 (REPEAT CONJ_TAC),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,696,695,704,703,705,713,722,727;
                        ?a.
                            a IN closed_real_interval [real_neg b,b] /\
                            real_div
                            (measure (t INTER {x | real_le (x$k) a}))
                            (measure t) =
                            u [729]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_IVT_INCREASING),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,696,695,704,703,728;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "?a. a IN real_interval[--b,b] /\\\n            measure (t INTER {x:real^N | x$k <= a}) / measure t = u")
  (fun th -> MESON_TAC [th])),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,696,695,704,703,729;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "?b:real. &0 < b /\\ !x:real^N. x IN t ==> abs(x$k) <= b")
  STRIP_ASSUME_TAC),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,696,695,701,702;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,694;
                  real_le (real_of_num 0)
                  (real_div
                   (measure
                   (s INTER {x | real_le (x$k) (real_of_num 0)}))
                  (measure s)) /\
                  real_le
                  (real_div
                   (measure
                   (s INTER {x | real_le (x$k) (real_of_num 0)}))
                  (measure s))
                  (real_of_num 1)
                  ==> (?a.
                           real_div
                           (measure (t INTER {x | real_le (x$k) a}))
                           (measure t) =
                           real_div
                           (measure
                           (s INTER
                            {x | real_le (x$k) (real_of_num 0)}))
                           (measure s)) [730]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC
  ((parse_term "measure(s INTER {x:real^N | x$k <= &0}) / measure s"),
    (parse_term "u:real"))),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,693;
                  ?a.
                      real_div
                      (measure (t INTER {x | real_le (x$k) a}))
                      (measure t) =
                      real_div
                      (measure
                      (s INTER {x | real_le (x$k) (real_of_num 0)}))
                      (measure s) [731]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "&0 <= measure(s INTER {x:real^N | x$k <= &0}) / measure s /\\\n        measure(s INTER {x:real^N | x$k <= &0}) / measure s <= &1")
  MP_TAC),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,692,730;
                  !a.
                      real_div
                      (measure (t INTER {x | real_le (x$k) a}))
                      (measure t) =
                      real_div
                      (measure
                      (s INTER {x | real_le (x$k) (real_of_num 0)}))
                      (measure s)
                      ==> real_ge
                          (root (dimindex (:N))
                          (measure {vector_add x y | x IN s /\ y IN t}))
                          (real_add (root (dimindex (:N)) (measure s))
                          (root (dimindex (:N)) (measure t))) [732]
                  proof
                    let a be real;
                    assume real_div
                           (measure (t INTER {x | real_le (x$k) a}))
                           (measure t) =
                           real_div
                           (measure
                           (s INTER
                            {x | real_le (x$k) (real_of_num 0)}))
                           (measure s) [733];
                    (!(x :real^N).
                     !y.
                         vector_add (vector_neg (a % basis k)) x =
                         vector_add (vector_neg (a % basis k)) y
                         ==> x = y) [734]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (VECTOR_ARITH_TAC),673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,733;
                    !x y.
                        IMAGE
                        (\(x :real^N).
                         vector_add (vector_neg (a % basis k)) x)
                        x =
                        IMAGE
                        (\(x :real^N).
                         vector_add (vector_neg (a % basis k)) x)
                        y
                        ==> x = y [735]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INJECTIVE_IMAGE]),673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,733,734;
                    !x y.
                        x IN d2 /\
                        y IN d2 /\
                        IMAGE
                        (\x. vector_add (vector_neg (a % basis k)) x)
                        x =
                        IMAGE
                        (\x. vector_add (vector_neg (a % basis k)) x)
                        y
                        ==> x = y [736]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (MESON []
     (parse_term
        "(!x y. Q x y ==> R x y)\n          ==> (!x y. P x /\\ P y /\\ Q x y ==> R x y)"))),673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,733,735;
                    FINITE d2 [737]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DIVISION_OF_FINITE]),673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,733;
                    (!x y.
                         x IN d2 /\
                         y IN d2 /\
                         IMAGE
                         (\x. vector_add (vector_neg (a % basis k)) x)
                         x =
                         IMAGE
                         (\x. vector_add (vector_neg (a % basis k)) x)
                         y
                         ==> x = y) /\
                    FINITE d2 [738]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,733,736,737;
                    CARD
                    (IMAGE
                     (IMAGE
                     (\x. vector_add (vector_neg (a % basis k)) x))
                    d2) =
                    CARD d2 [739]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_IMAGE_INJ),673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,733,738;
                    CARD d1 +
                    CARD
                    (IMAGE
                     (IMAGE
                     (\x. vector_add (vector_neg (a % basis k)) x))
                    d2) =
                    CARD d1 + CARD d2 [740]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,733,739;
                    CARD d1 +
                    CARD
                    (IMAGE
                     (IMAGE
                     (\x. vector_add (vector_neg (a % basis k)) x))
                    d2) =
                    n [741]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "n"),673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,733,740;
                    (!(x :real^N).
                     real_ge
                     (real_add (real_neg (real_mul a (real_of_num 1)))
                     (x$k))
                     (real_of_num 0) =
                     real_ge (x$k) a) /\
                    (!(x :real^N).
                     (\(x :real^N). vector_add (a % basis k) x)
                     (vector_add (vector_neg (a % basis k)) x) =
                     x) [742]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (thenl_ CONJ_TAC [REAL_ARITH_TAC; VECTOR_ARITH_TAC])),673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,733;
                    ?g.
                        (!(x :real^N).
                         real_ge
                         (real_add
                          (real_neg (real_mul a (real_of_num 1)))
                         (x$k))
                         (real_of_num 0) =
                         real_ge (x$k) a) /\
                        (!(x :real^N).
                         g (vector_add (vector_neg (a % basis k)) x) =
                         x) [743]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\x:real^N. a % basis k + x")),673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,733,742;
                    ?g.
                        (!(x :real^N).
                         ((\(x :real^N).
                           vector_add (vector_neg (a % basis k)) x)
                          x IN
                          {x | real_ge (x$k) (real_of_num 0)}) =
                         (x IN {x | real_ge (x$k) a})) /\
                        (!(x :real^N).
                         g
                         ((\(x :real^N).
                           vector_add (vector_neg (a % basis k)) x)
                         x) =
                         x) [744]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [IN_ELIM_THM;
  VECTOR_ADD_COMPONENT;
  VECTOR_MUL_COMPONENT;
  BASIS_COMPONENT;
  VECTOR_NEG_COMPONENT])),673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,733,743;
                    IMAGE (\x. vector_add (vector_neg (a % basis k)) x)
                    t INTER
                    {x | real_ge (x$k) (real_of_num 0)} =
                    IMAGE (\x. vector_add (vector_neg (a % basis k)) x)
                    (t INTER {x | real_ge (x$k) a}) [745]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE
     (parse_term
        "!g. (!x. f(x) IN s' <=> x IN s) /\\ (!x. g(f x) = x)\n               ==> IMAGE f t INTER s' = IMAGE f (t INTER s)"))),673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,733,744;
                    (!(x :real^N).
                     real_le
                     (real_add (real_neg (real_mul a (real_of_num 1)))
                     (x$k))
                     (real_of_num 0) =
                     real_le (x$k) a) /\
                    (!(x :real^N).
                     (\(x :real^N). vector_add (a % basis k) x)
                     (vector_add (vector_neg (a % basis k)) x) =
                     x) [746]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (thenl_ CONJ_TAC [REAL_ARITH_TAC; VECTOR_ARITH_TAC])),673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,733;
                    ?g.
                        (!(x :real^N).
                         real_le
                         (real_add
                          (real_neg (real_mul a (real_of_num 1)))
                         (x$k))
                         (real_of_num 0) =
                         real_le (x$k) a) /\
                        (!(x :real^N).
                         g (vector_add (vector_neg (a % basis k)) x) =
                         x) [747]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\x:real^N. a % basis k + x")),673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,733,746;
                    ?g.
                        (!(x :real^N).
                         ((\(x :real^N).
                           vector_add (vector_neg (a % basis k)) x)
                          x IN
                          {x | real_le (x$k) (real_of_num 0)}) =
                         (x IN {x | real_le (x$k) a})) /\
                        (!(x :real^N).
                         g
                         ((\(x :real^N).
                           vector_add (vector_neg (a % basis k)) x)
                         x) =
                         x) [748]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [IN_ELIM_THM;
  VECTOR_ADD_COMPONENT;
  VECTOR_MUL_COMPONENT;
  BASIS_COMPONENT;
  VECTOR_NEG_COMPONENT])),673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,733,747;
                    IMAGE (\x. vector_add (vector_neg (a % basis k)) x)
                    t INTER
                    {x | real_le (x$k) (real_of_num 0)} =
                    IMAGE (\x. vector_add (vector_neg (a % basis k)) x)
                    (t INTER {x | real_le (x$k) a}) [749]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE
     (parse_term
        "!g. (!x. f(x) IN s' <=> x IN s) /\\ (!x. g(f x) = x)\n               ==> IMAGE f t INTER s' = IMAGE f (t INTER s)"))),673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,733,748;
                    IMAGE (\x. vector_add (vector_neg (a % basis k)) x)
                    t INTER
                    {x | real_ge (x$k) (real_of_num 0)} =
                    IMAGE (\x. vector_add (vector_neg (a % basis k)) x)
                    (t INTER {x | real_ge (x$k) a}) /\
                    IMAGE (\x. vector_add (vector_neg (a % basis k)) x)
                    t INTER
                    {x | real_le (x$k) (real_of_num 0)} =
                    IMAGE (\x. vector_add (vector_neg (a % basis k)) x)
                    (t INTER {x | real_le (x$k) a}) [750]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,733,745,749;
                    measurable
                    (s INTER {x | real_le (x$k) (real_of_num 0)}) /\
                    measurable
                    (s INTER {x | real_ge (x$k) (real_of_num 0)}) /\
                    s INTER {x | real_le (x$k) (real_of_num 0)} UNION
                    s INTER {x | real_ge (x$k) (real_of_num 0)} =
                    s /\
                    negligible
                    ((s INTER {x | real_le (x$k) (real_of_num 0)}) INTER
                     s INTER
                     {x | real_ge (x$k) (real_of_num 0)}) [751]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (thenl_ (REPEAT CONJ_TAC)
  [then_
     (then_
        (then_ (MATCH_MP_TAC MEASURABLE_COMPACT)
           (MATCH_MP_TAC COMPACT_INTER_CLOSED))
        (REWRITE_TAC
           [CLOSED_HALFSPACE_COMPONENT_LE; CLOSED_HALFSPACE_COMPONENT_GE]))
     (ASM_MESON_TAC [ELEMENTARY_COMPACT]);
  then_
    (then_
       (then_ (MATCH_MP_TAC MEASURABLE_COMPACT)
          (MATCH_MP_TAC COMPACT_INTER_CLOSED))
       (REWRITE_TAC
          [CLOSED_HALFSPACE_COMPONENT_LE; CLOSED_HALFSPACE_COMPONENT_GE]))
    (ASM_MESON_TAC [ELEMENTARY_COMPACT]);
  then_
    (MATCH_MP_TAC
       (SET_RULE
          (parse_term
             "(!x. P x \\/ Q x)\n           ==> s INTER {x | P x} UNION s INTER {x | Q x} = s")))
    REAL_ARITH_TAC;
  then_
    (then_
       (then_
          (REWRITE_TAC
             [SET_RULE
                (parse_term
                   "(t INTER {x | P x}) INTER (t INTER {x | Q x}) =\n                               t INTER {x | P x /\\ Q x}")])
          (MATCH_MP_TAC
             (MESON [NEGLIGIBLE_SUBSET; INTER_SUBSET]
                (parse_term "negligible t ==> negligible(s INTER t)"))))
       (REWRITE_TAC [REAL_ARITH (parse_term "x <= a /\\ x >= a <=> x = a")]))
    (ASM_SIMP_TAC [NEGLIGIBLE_STANDARD_HYPERPLANE])]),673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,733;
                    real_add
                    (measure
                    (s INTER {x | real_le (x$k) (real_of_num 0)}))
                    (measure
                    (s INTER {x | real_ge (x$k) (real_of_num 0)})) =
                    measure s [752]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MEASURE_NEGLIGIBLE_UNION_EQ),673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,733,751;
                    measurable (t INTER {x | real_le (x$k) a}) /\
                    measurable (t INTER {x | real_ge (x$k) a}) /\
                    t INTER {x | real_le (x$k) a} UNION
                    t INTER {x | real_ge (x$k) a} =
                    t /\
                    negligible
                    ((t INTER {x | real_le (x$k) a}) INTER
                     t INTER
                     {x | real_ge (x$k) a}) [753]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (thenl_ (REPEAT CONJ_TAC)
  [then_
     (then_
        (then_ (MATCH_MP_TAC MEASURABLE_COMPACT)
           (MATCH_MP_TAC COMPACT_INTER_CLOSED))
        (REWRITE_TAC
           [CLOSED_HALFSPACE_COMPONENT_LE; CLOSED_HALFSPACE_COMPONENT_GE]))
     (ASM_MESON_TAC [ELEMENTARY_COMPACT]);
  then_
    (then_
       (then_ (MATCH_MP_TAC MEASURABLE_COMPACT)
          (MATCH_MP_TAC COMPACT_INTER_CLOSED))
       (REWRITE_TAC
          [CLOSED_HALFSPACE_COMPONENT_LE; CLOSED_HALFSPACE_COMPONENT_GE]))
    (ASM_MESON_TAC [ELEMENTARY_COMPACT]);
  then_
    (MATCH_MP_TAC
       (SET_RULE
          (parse_term
             "(!x. P x \\/ Q x)\n           ==> s INTER {x | P x} UNION s INTER {x | Q x} = s")))
    REAL_ARITH_TAC;
  then_
    (then_
       (then_
          (REWRITE_TAC
             [SET_RULE
                (parse_term
                   "(t INTER {x | P x}) INTER (t INTER {x | Q x}) =\n                               t INTER {x | P x /\\ Q x}")])
          (MATCH_MP_TAC
             (MESON [NEGLIGIBLE_SUBSET; INTER_SUBSET]
                (parse_term "negligible t ==> negligible(s INTER t)"))))
       (REWRITE_TAC [REAL_ARITH (parse_term "x <= a /\\ x >= a <=> x = a")]))
    (ASM_SIMP_TAC [NEGLIGIBLE_STANDARD_HYPERPLANE])]),673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,733;
                    real_add (measure (t INTER {x | real_le (x$k) a}))
                    (measure (t INTER {x | real_ge (x$k) a})) =
                    measure t [754]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MEASURE_NEGLIGIBLE_UNION_EQ),673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,733,753;
                    real_add
                    (measure
                    (s INTER {x | real_le (x$k) (real_of_num 0)}))
                    (measure
                    (s INTER {x | real_ge (x$k) (real_of_num 0)})) =
                    measure s /\
                    real_add (measure (t INTER {x | real_le (x$k) a}))
                    (measure (t INTER {x | real_ge (x$k) a})) =
                    measure t [755]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,733,752,754;
                    real_lt (real_of_num 0) (measure s) /\
                    real_lt (real_of_num 0) (measure t) /\
                    real_div (measure (t INTER {x | real_le (x$k) a}))
                    (measure t) =
                    real_div
                    (measure
                    (s INTER {x | real_le (x$k) (real_of_num 0)}))
                    (measure s) /\
                    real_add
                    (measure
                    (s INTER {x | real_le (x$k) (real_of_num 0)}))
                    (measure
                    (s INTER {x | real_ge (x$k) (real_of_num 0)})) =
                    measure s /\
                    real_add (measure (t INTER {x | real_le (x$k) a}))
                    (measure (t INTER {x | real_ge (x$k) a})) =
                    measure t [756]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,733,755;
                    real_div (measure (t INTER {x | real_le (x$k) a}))
                    (measure t) =
                    real_div
                    (measure
                    (s INTER {x | real_le (x$k) (real_of_num 0)}))
                    (measure s) /\
                    real_div (measure (t INTER {x | real_ge (x$k) a}))
                    (measure t) =
                    real_div
                    (measure
                    (s INTER {x | real_ge (x$k) (real_of_num 0)}))
                    (measure s) [757]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_FIELD
     (parse_term
        "&0 < s /\\ &0 < t /\\ t' / t = s' / s  /\\ s' + s'' = s /\\ t' + t'' = t\n        ==> t' / t = s' / s /\\ t'' / t = s'' / s"))),673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,733,756;
                    real_div
                    (measure
                    (IMAGE
                     (\x. vector_add (vector_neg (a % basis k)) x)
                    (t INTER {x | real_le (x$k) a})))
                    (measure
                    (IMAGE
                     (\x. vector_add (vector_neg (a % basis k)) x)
                    t)) =
                    real_div
                    (measure
                    (s INTER {x | real_le (x$k) (real_of_num 0)}))
                    (measure s) /\
                    real_div
                    (measure
                    (IMAGE
                     (\x. vector_add (vector_neg (a % basis k)) x)
                    (t INTER {x | real_ge (x$k) a})))
                    (measure
                    (IMAGE
                     (\x. vector_add (vector_neg (a % basis k)) x)
                    t)) =
                    real_div
                    (measure
                    (s INTER {x | real_ge (x$k) (real_of_num 0)}))
                    (measure s) [758]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MEASURE_TRANSLATION]),673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,733,757;
                    real_div
                    (measure
                    (IMAGE
                     (\x. vector_add (vector_neg (a % basis k)) x)
                     t INTER
                     {x | real_le (x$k) (real_of_num 0)}))
                    (measure
                    (IMAGE
                     (\x. vector_add (vector_neg (a % basis k)) x)
                    t)) =
                    real_div
                    (measure
                    (s INTER {x | real_le (x$k) (real_of_num 0)}))
                    (measure s) /\
                    real_div
                    (measure
                    (IMAGE
                     (\x. vector_add (vector_neg (a % basis k)) x)
                     t INTER
                     {x | real_ge (x$k) (real_of_num 0)}))
                    (measure
                    (IMAGE
                     (\x. vector_add (vector_neg (a % basis k)) x)
                    t)) =
                    real_div
                    (measure
                    (s INTER {x | real_ge (x$k) (real_of_num 0)}))
                    (measure s) [759]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "IMAGE (\\x. --(a % basis k) + x) t INTER {x:real^N | x$k >= &0} =\n        IMAGE (\\x. --(a % basis k) + x) (t INTER {x | x$k >= a}) /\\\n        IMAGE (\\x. --(a % basis k) + x) t INTER {x:real^N | x$k <= &0} =\n        IMAGE (\\x. --(a % basis k) + x) (t INTER {x | x$k <= a})")
  (CONJUNCTS_THEN SUBST1_TAC)),673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,733,750,758;
                    CARD d1 +
                    CARD
                    (IMAGE
                     (IMAGE
                     (\x. vector_add (vector_neg (a % basis k)) x))
                    d2) =
                    n /\
                    real_div
                    (measure
                    (IMAGE
                     (\x. vector_add (vector_neg (a % basis k)) x)
                     t INTER
                     {x | real_le (x$k) (real_of_num 0)}))
                    (measure
                    (IMAGE
                     (\x. vector_add (vector_neg (a % basis k)) x)
                    t)) =
                    real_div
                    (measure
                    (s INTER {x | real_le (x$k) (real_of_num 0)}))
                    (measure s) /\
                    real_div
                    (measure
                    (IMAGE
                     (\x. vector_add (vector_neg (a % basis k)) x)
                     t INTER
                     {x | real_ge (x$k) (real_of_num 0)}))
                    (measure
                    (IMAGE
                     (\x. vector_add (vector_neg (a % basis k)) x)
                    t)) =
                    real_div
                    (measure
                    (s INTER {x | real_ge (x$k) (real_of_num 0)}))
                    (measure s) [760]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,733,741,759;
                    measure
                    (IMAGE
                     (\z. vector_add (vector_neg (a % basis k)) z)
                    {vector_add x y | x IN s /\ y IN t}) =
                    measure {vector_add x y | x IN s /\ y IN t} [761]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [MEASURE_TRANSLATION]),673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,733;
                    measure
                    {vector_add (vector_neg (a % basis k))
                     (vector_add x y) | x IN s /\ y IN t} =
                    measure {vector_add x y | x IN s /\ y IN t} [762]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [SET_RULE
     (parse_term
        "{a + x + y:real^N | x IN s /\\ y IN t} =\n        IMAGE (\\z. a + z) {x + y | x IN s /\\ y IN t}")]),673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,733,761;
                    measure
                    {vector_add x
                     (vector_add (vector_neg (a % basis k)) y) | 
                    x IN s /\
                    y IN t} =
                    measure {vector_add x y | x IN s /\ y IN t} [763]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [VECTOR_ARITH (parse_term "x + a + y:real^N = a + x + y")]),673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,733,762;
                    measure
                    {vector_add x y | x IN s /\
                                      y IN
                                      IMAGE
                                      (\x.
                                           vector_add
                                           (vector_neg (a % basis k))
                                           x)
                                      t} =
                    measure {vector_add x y | x IN s /\ y IN t} [764]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [SET_RULE
     (parse_term
        "{f x y | x IN s /\\ y IN IMAGE g t} =\n        {f x (g y) | x IN s /\\ y IN t}")]),673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,733,763;
                    root (dimindex (:N))
                    (measure
                    {vector_add x y | x IN s /\
                                      y IN
                                      IMAGE
                                      (\x.
                                           vector_add
                                           (vector_neg (a % basis k))
                                           x)
                                      t}) =
                    root (dimindex (:N))
                    (measure {vector_add x y | x IN s /\ y IN t}) [765]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,733,764;
                    real_ge
                    (root (dimindex (:N))
                    (measure
                    {vector_add x y | x IN s /\
                                      y IN
                                      IMAGE
                                      (\x.
                                           vector_add
                                           (vector_neg (a % basis k))
                                           x)
                                      t}))
                    (real_add (root (dimindex (:N)) (measure s))
                    (root (dimindex (:N)) (measure t)))
                    ==> real_ge
                        (root (dimindex (:N))
                        (measure {vector_add x y | x IN s /\ y IN t}))
                        (real_add (root (dimindex (:N)) (measure s))
                        (root (dimindex (:N)) (measure t))) [766]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "a' = a ==> a' >= b ==> a >= b"))),673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,733,765;
                    real_ge
                    (root (dimindex (:N))
                    (measure
                    {vector_add x y | x IN s /\
                                      y IN
                                      IMAGE
                                      (\x.
                                           vector_add
                                           (vector_neg (a % basis k))
                                           x)
                                      t}))
                    (real_add (root (dimindex (:N)) (measure s))
                    (root (dimindex (:N))
                    (measure
                    (IMAGE
                     (\x. vector_add (vector_neg (a % basis k)) x)
                    t))))
                    ==> real_ge
                        (root (dimindex (:N))
                        (measure {vector_add x y | x IN s /\ y IN t}))
                        (real_add (root (dimindex (:N)) (measure s))
                        (root (dimindex (:N)) (measure t))) [767]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MEASURE_TRANSLATION]),673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,733,766;
                    (CARD d1 +
                     CARD
                     (IMAGE
                      (IMAGE
                      (\x. vector_add (vector_neg (a % basis k)) x))
                     d2) =
                     n /\
                     real_div
                     (measure
                     (IMAGE
                      (\x. vector_add (vector_neg (a % basis k)) x)
                      t INTER
                      {x | real_le (x$k) (real_of_num 0)}))
                     (measure
                     (IMAGE
                      (\x. vector_add (vector_neg (a % basis k)) x)
                     t)) =
                     real_div
                     (measure
                     (s INTER {x | real_le (x$k) (real_of_num 0)}))
                     (measure s) /\
                     real_div
                     (measure
                     (IMAGE
                      (\x. vector_add (vector_neg (a % basis k)) x)
                      t INTER
                      {x | real_ge (x$k) (real_of_num 0)}))
                     (measure
                     (IMAGE
                      (\x. vector_add (vector_neg (a % basis k)) x)
                     t)) =
                     real_div
                     (measure
                     (s INTER {x | real_ge (x$k) (real_of_num 0)}))
                     (measure s)
                     ==> real_ge
                         (root (dimindex (:N))
                         (measure
                         {vector_add x y | x IN s /\
                                           y IN
                                           IMAGE
                                           (\x.
                                                vector_add
                                                (vector_neg
                                                (a % basis k))
                                                x)
                                           t}))
                         (real_add (root (dimindex (:N)) (measure s))
                         (root (dimindex (:N))
                         (measure
                         (IMAGE
                          (\x. vector_add (vector_neg (a % basis k)) x)
                         t)))))
                    ==> real_ge
                        (root (dimindex (:N))
                        (measure {vector_add x y | x IN s /\ y IN t}))
                        (real_add (root (dimindex (:N)) (measure s))
                        (root (dimindex (:N)) (measure t))) [768]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,733,760,767;
                    (CARD d1 +
                     CARD
                     (IMAGE
                      (IMAGE
                      (\x. vector_add (vector_neg (a % basis k)) x))
                     d2) =
                     n /\
                     real_div
                     (measure
                     (IMAGE
                      (\x. vector_add (vector_neg (a % basis k)) x)
                      t INTER
                      {x | real_le (x$k) (real_of_num 0)}))
                     (measure
                     (IMAGE
                      (\x. vector_add (vector_neg (a % basis k)) x)
                     t)) =
                     real_div
                     (measure
                     (s INTER {x | real_le (x$k) (real_of_num 0)}))
                     (measure s) /\
                     real_div
                     (measure
                     (IMAGE
                      (\x. vector_add (vector_neg (a % basis k)) x)
                      t INTER
                      {x | real_ge (x$k) (real_of_num 0)}))
                     (measure
                     (IMAGE
                      (\x. vector_add (vector_neg (a % basis k)) x)
                     t)) =
                     real_div
                     (measure
                     (s INTER {x | real_ge (x$k) (real_of_num 0)}))
                     (measure s) /\
                     ~(IMAGE
                       (\x. vector_add (vector_neg (a % basis k)) x)
                       t =
                       {})
                     ==> real_ge
                         (root (dimindex (:N))
                         (measure
                         {vector_add x y | x IN s /\
                                           y IN
                                           IMAGE
                                           (\x.
                                                vector_add
                                                (vector_neg
                                                (a % basis k))
                                                x)
                                           t}))
                         (real_add (root (dimindex (:N)) (measure s))
                         (root (dimindex (:N))
                         (measure
                         (IMAGE
                          (\x. vector_add (vector_neg (a % basis k)) x)
                         t)))))
                    ==> real_ge
                        (root (dimindex (:N))
                        (measure {vector_add x y | x IN s /\ y IN t}))
                        (real_add (root (dimindex (:N)) (measure s))
                        (root (dimindex (:N)) (measure t))) [769]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IMAGE_EQ_EMPTY]),673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,733,768;
                    (CARD d1 +
                     CARD
                     (IMAGE
                      (IMAGE
                      (\x. vector_add (vector_neg (a % basis k)) x))
                     d2) =
                     n /\
                     real_div
                     (measure
                     (IMAGE
                      (\x. vector_add (vector_neg (a % basis k)) x)
                      t INTER
                      {x | real_le (x$k) (real_of_num 0)}))
                     (measure
                     (IMAGE
                      (\x. vector_add (vector_neg (a % basis k)) x)
                     t)) =
                     real_div
                     (measure
                     (s INTER {x | real_le (x$k) (real_of_num 0)}))
                     (measure s) /\
                     real_div
                     (measure
                     (IMAGE
                      (\x. vector_add (vector_neg (a % basis k)) x)
                      t INTER
                      {x | real_ge (x$k) (real_of_num 0)}))
                     (measure
                     (IMAGE
                      (\x. vector_add (vector_neg (a % basis k)) x)
                     t)) =
                     real_div
                     (measure
                     (s INTER {x | real_ge (x$k) (real_of_num 0)}))
                     (measure s) /\
                     ~(IMAGE
                       (\x. vector_add (vector_neg (a % basis k)) x)
                       t =
                       {}) /\
                     ~negligible
                      (IMAGE
                       (\x. vector_add (vector_neg (a % basis k)) x)
                      t) /\
                     IMAGE
                     (IMAGE
                     (\x. vector_add (vector_neg (a % basis k)) x))
                     d2 division_of
                     IMAGE
                     (\x. vector_add (vector_neg (a % basis k)) x)
                     t
                     ==> real_ge
                         (root (dimindex (:N))
                         (measure
                         {vector_add x y | x IN s /\
                                           y IN
                                           IMAGE
                                           (\x.
                                                vector_add
                                                (vector_neg
                                                (a % basis k))
                                                x)
                                           t}))
                         (real_add (root (dimindex (:N)) (measure s))
                         (root (dimindex (:N))
                         (measure
                         (IMAGE
                          (\x. vector_add (vector_neg (a % basis k)) x)
                         t)))))
                    ==> real_ge
                        (root (dimindex (:N))
                        (measure {vector_add x y | x IN s /\ y IN t}))
                        (real_add (root (dimindex (:N)) (measure s))
                        (root (dimindex (:N)) (measure t))) [770]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [NEGLIGIBLE_TRANSLATION_EQ; DIVISION_OF_TRANSLATION]),673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,733,769;
                    (CARD d1 +
                     CARD
                     (IMAGE (IMAGE (\x. vector_sub x (a % basis k)))
                     d2) =
                     n /\
                     real_div
                     (measure
                     (IMAGE (\x. vector_sub x (a % basis k)) t INTER
                      {x | real_le (x$k) (real_of_num 0)}))
                     (measure
                     (IMAGE (\x. vector_sub x (a % basis k)) t)) =
                     real_div
                     (measure
                     (s INTER {x | real_le (x$k) (real_of_num 0)}))
                     (measure s) /\
                     real_div
                     (measure
                     (IMAGE (\x. vector_sub x (a % basis k)) t INTER
                      {x | real_ge (x$k) (real_of_num 0)}))
                     (measure
                     (IMAGE (\x. vector_sub x (a % basis k)) t)) =
                     real_div
                     (measure
                     (s INTER {x | real_ge (x$k) (real_of_num 0)}))
                     (measure s) /\
                     ~(IMAGE (\x. vector_sub x (a % basis k)) t = {}) /\
                     ~negligible
                      (IMAGE (\x. vector_sub x (a % basis k)) t) /\
                     IMAGE (IMAGE (\x. vector_sub x (a % basis k))) d2 division_of
                     IMAGE (\x. vector_sub x (a % basis k)) t
                     ==> real_ge
                         (root (dimindex (:N))
                         (measure
                         {vector_add x y | x IN s /\
                                           y IN
                                           IMAGE
                                           (\x.
                                                vector_sub x
                                                (a % basis k))
                                           t}))
                         (real_add (root (dimindex (:N)) (measure s))
                         (root (dimindex (:N))
                         (measure
                         (IMAGE (\x. vector_sub x (a % basis k)) t)))))
                    ==> real_ge
                        (root (dimindex (:N))
                        (measure {vector_add x y | x IN s /\ y IN t}))
                        (real_add (root (dimindex (:N)) (measure s))
                        (root (dimindex (:N)) (measure t))) [771]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [VECTOR_ARITH (parse_term "x - a:real^N = --a + x")]),673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,733,770;
                    (CARD d1 +
                     CARD
                     (IMAGE (IMAGE (\x. vector_sub x (a % basis k)))
                     d2) =
                     n /\
                     1 <= k /\
                     k <= dimindex (:N) /\
                     ~(i = j) /\
                     i IN d1 /\
                     i SUBSET {x | real_le (x$k) (real_of_num 0)} /\
                     ~negligible i /\
                     j IN d1 /\
                     j SUBSET {x | real_ge (x$k) (real_of_num 0)} /\
                     ~negligible j /\
                     real_div
                     (measure
                     (IMAGE (\x. vector_sub x (a % basis k)) t INTER
                      {x | real_le (x$k) (real_of_num 0)}))
                     (measure
                     (IMAGE (\x. vector_sub x (a % basis k)) t)) =
                     real_div
                     (measure
                     (s INTER {x | real_le (x$k) (real_of_num 0)}))
                     (measure s) /\
                     real_div
                     (measure
                     (IMAGE (\x. vector_sub x (a % basis k)) t INTER
                      {x | real_ge (x$k) (real_of_num 0)}))
                     (measure
                     (IMAGE (\x. vector_sub x (a % basis k)) t)) =
                     real_div
                     (measure
                     (s INTER {x | real_ge (x$k) (real_of_num 0)}))
                     (measure s) /\
                     ~(s = {}) /\
                     ~(IMAGE (\x. vector_sub x (a % basis k)) t = {}) /\
                     ~negligible s /\
                     ~negligible
                      (IMAGE (\x. vector_sub x (a % basis k)) t) /\
                     d1 division_of s /\
                     IMAGE (IMAGE (\x. vector_sub x (a % basis k))) d2 division_of
                     IMAGE (\x. vector_sub x (a % basis k)) t
                     ==> real_ge
                         (root (dimindex (:N))
                         (measure
                         {vector_add x y | x IN s /\
                                           y IN
                                           IMAGE
                                           (\x.
                                                vector_sub x
                                                (a % basis k))
                                           t}))
                         (real_add (root (dimindex (:N)) (measure s))
                         (root (dimindex (:N))
                         (measure
                         (IMAGE (\x. vector_sub x (a % basis k)) t)))))
                    ==> real_ge
                        (root (dimindex (:N))
                        (measure {vector_add x y | x IN s /\ y IN t}))
                        (real_add (root (dimindex (:N)) (measure s))
                        (root (dimindex (:N)) (measure t))) [772]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,733,771;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (SPECL
        [parse_term "d1:(real^N->bool)->bool";
        parse_term "IMAGE (IMAGE (\\x:real^N. x - a % basis k)) d2";
        parse_term "s:real^N->bool";
        parse_term "IMAGE (\\x:real^N. x - a % basis k) t";
        parse_term "i:real^N->bool";
        parse_term "j:real^N->bool";
        parse_term "k:num"]))),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,733,772;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?a. measure(t INTER {x:real^N | x$k <= a}) / measure t =\n          measure(s INTER {x:real^N | x$k <= &0}) / measure s")
  STRIP_ASSUME_TAC),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,677,676,731,732;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "&0 < measure(s:real^N->bool) /\\ &0 < measure(t:real^N->bool)")
  STRIP_ASSUME_TAC),656,673,672,671,670,669,668,667,666,665,664,663,662,661,660,659,658,674,675;
            qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),656,657;
            (!(d1 :(real^N->bool)->bool).
             !d2 s t i j k.
                 CARD d1 + CARD d2 = n /\
                 1 <= k /\
                 k <= dimindex (:N) /\
                 ~(i = j) /\
                 i IN d1 /\
                 i SUBSET {x | real_le (x$k) (real_of_num 0)} /\
                 j IN d1 /\
                 j SUBSET {x | real_ge (x$k) (real_of_num 0)} /\
                 ~negligible i /\
                 ~negligible j /\
                 ~(s = {}) /\
                 ~(t = {}) /\
                 ~negligible s /\
                 ~negligible t /\
                 d1 division_of s /\
                 d2 division_of t
                 ==> real_ge
                     (root (dimindex (:N))
                     (measure {vector_add x y | x IN s /\ y IN t}))
                     (real_add (root (dimindex (:N)) (measure s))
                     (root (dimindex (:N)) (measure t)))) [773] by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term
     "!d1 d2 s t i j k.\n        CARD d1 + CARD d2 = n /\\\n        1 <= k /\\ k <= dimindex(:N) /\\ ~(i = j) /\\\n        i IN d1 /\\ i SUBSET {x:real^N | x$k <= &0} /\\ ~(negligible i) /\\\n        j IN d1 /\\ j SUBSET {x | x$k >= &0} /\\ ~(negligible j) /\\\n        measure(t INTER {x | x$k <= &0}) / measure t =\n        measure(s INTER {x | x$k <= &0}) / measure s /\\\n        measure(t INTER {x | x$k >= &0}) / measure t =\n        measure(s INTER {x | x$k >= &0}) / measure s /\\\n        ~(s = {}) /\\ ~(t = {}) /\\ ~(negligible s) /\\ ~(negligible t) /\\\n        d1 division_of s /\\ d2 division_of t\n        ==> root(dimindex (:N)) (measure {x + y | x IN s /\\ y IN t}) >=\n            root(dimindex (:N)) (measure s) + root(dimindex (:N)) (measure t)")
  MP_TAC),16,654,655;
            (!(d1 :(real^N->bool)->bool).
             !d2 s t i j k.
                 CARD d1 + CARD d2 = n /\
                 1 <= k /\
                 k <= dimindex (:N) /\
                 ~(i = j) /\
                 i IN d1 /\
                 i SUBSET {x | real_le (x$k) (real_of_num 0)} /\
                 j IN d1 /\
                 j SUBSET {x | real_ge (x$k) (real_of_num 0)} /\
                 ~negligible i /\
                 ~negligible j /\
                 ~(s = {}) /\
                 ~(t = {}) /\
                 ~negligible s /\
                 ~negligible t /\
                 d1 division_of s /\
                 d2 division_of t
                 ==> real_ge
                     (root (dimindex (:N))
                     (measure {vector_add x y | x IN s /\ y IN t}))
                     (real_add (root (dimindex (:N)) (measure s))
                     (root (dimindex (:N)) (measure t))))
            ==> (!(d1 :(real^N->bool)->bool).
                 !d2 s t.
                     2 <= CARD d1 /\
                     ~negligible s /\
                     ~negligible t /\
                     CARD d1 + CARD d2 = n /\
                     ~(s = {}) /\
                     ~(t = {}) /\
                     d1 division_of s /\
                     d2 division_of t
                     ==> real_ge
                         (root (dimindex (:N))
                         (measure {vector_add x y | x IN s /\ y IN t}))
                         (real_add (root (dimindex (:N)) (measure s))
                         (root (dimindex (:N)) (measure t)))) [774]
            proof
              assume (!(d1 :(real^N->bool)->bool).
                      !d2 s t i j k.
                          CARD d1 + CARD d2 = n /\
                          1 <= k /\
                          k <= dimindex (:N) /\
                          ~(i = j) /\
                          i IN d1 /\
                          i SUBSET {x | real_le (x$k) (real_of_num 0)} /\
                          j IN d1 /\
                          j SUBSET {x | real_ge (x$k) (real_of_num 0)} /\
                          ~negligible i /\
                          ~negligible j /\
                          ~(s = {}) /\
                          ~(t = {}) /\
                          ~negligible s /\
                          ~negligible t /\
                          d1 division_of s /\
                          d2 division_of t
                          ==> real_ge
                              (root (dimindex (:N))
                              (measure
                              {vector_add x y | x IN s /\ y IN t}))
                              (real_add
                               (root (dimindex (:N)) (measure s))
                              (root (dimindex (:N)) (measure t)))) [775];
              (!(d2 :(real^N->bool)->bool).
               !d1 s t.
                   d2 division_of t
                   ==> d1 division_of s
                   ==> ~(t = {})
                   ==> ~(s = {})
                   ==> CARD d1 + CARD d2 = n
                   ==> ~negligible t
                   ==> ~negligible s
                   ==> 2 <= CARD d1
                   ==> real_ge
                       (root (dimindex (:N))
                       (measure {vector_add x y | x IN s /\ y IN t}))
                       (real_add (root (dimindex (:N)) (measure s))
                       (root (dimindex (:N)) (measure t)))) [776]
              proof
                let d2 d1 be (real^N->bool)->bool;
                let s t be real^N->bool;
                assume d2 division_of t [777];
                assume d1 division_of s [778];
                assume ~(t = {}) [779];
                assume ~(s = {}) [780];
                assume CARD d1 + CARD d2 = n [781];
                assume ~negligible t [782];
                assume ~negligible s [783];
                assume 2 <= CARD d1 [784];
                (?i. i IN d1 /\ interior i = {})
                ==> real_ge
                    (root (dimindex (:N))
                    (measure {vector_add x y | x IN s /\ y IN t}))
                    (real_add (root (dimindex (:N)) (measure s))
                    (root (dimindex (:N)) (measure t))) [785]
                proof
                  assume ?i. i IN d1 /\ interior i = {} [786];
                  {i | i IN d1 /\ ~(interior i = {})} PSUBSET d1 [787]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),784,783,782,781,780,779,778,777,786;
                  FINITE d1 [788]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DIVISION_OF_FINITE]),784,783,782,781,780,779,778,777,786;
                  {i | i IN d1 /\ ~(interior i = {})} PSUBSET d1 /\
                  FINITE d1 [789]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),784,783,782,781,780,779,778,777,786,787,788;
                  CARD {i | i IN d1 /\ ~(interior i = {})} < CARD d1 [790]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_PSUBSET),784,783,782,781,780,779,778,777,786,789;
                  CARD {i | i IN d1 /\ ~(interior i = {})} + CARD d2 <
                  CARD d1 + CARD d2 [791]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LT_ADD_RCANCEL]),784,783,782,781,780,779,778,777,786,790;
                  CARD {i | i IN d1 /\ ~(interior i = {})} + CARD d2 <
                  n [792]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "n"),784,783,782,781,780,779,778,777,786,791;
                  UNIONS {i | i IN d1 /\ ~(interior i = {})} = {} ==> F [793]
                  proof
                    assume UNIONS {i | i IN d1 /\ ~(interior i = {})} =
                           {} [794];
                    FINITE {i | i IN d1 /\ interior i = {}} [795]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_RESTRICT),784,783,782,781,780,779,778,777,786,794,788;
                    !a b.
                        closed_interval [a,b] IN d1
                        ==> interior (closed_interval [a,b]) = {}
                        ==> negligible (closed_interval [a,b]) [796]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [INTERIOR_CLOSED_INTERVAL; NEGLIGIBLE_INTERVAL]),784,783,782,781,780,779,778,777,786,794;
                    !t. t IN d1 ==> interior t = {} ==> negligible t [797]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM (fun th -> GEN_REWRITE_TAC I [MATCH_MP FORALL_IN_DIVISION th])),784,783,782,781,780,779,778,777,786,794,796;
                    !t.
                        t IN {i | i IN d1 /\ interior i = {}}
                        ==> negligible t [798]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; IMP_CONJ]),784,783,782,781,780,779,778,777,786,794,797;
                    FINITE {i | i IN d1 /\ interior i = {}} /\
                    (!t.
                         t IN {i | i IN d1 /\ interior i = {}}
                         ==> negligible t) [799]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),784,783,782,781,780,779,778,777,786,794,795,798;
                    negligible
                    (UNIONS {i | i IN d1 /\ interior i = {}}) [800]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NEGLIGIBLE_UNIONS),784,783,782,781,780,779,778,777,786,794,799;
                    negligible
                    (UNIONS {i | i IN d1 /\ ~(interior i = {})} UNION
                     UNIONS {i | i IN d1 /\ interior i = {}}) [801]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [UNION_EMPTY]),784,783,782,781,780,779,778,777,786,794,800;
                    UNIONS {i | i IN d1 /\ ~(interior i = {})} = {}
                    ==> (?i. i IN d1 /\ interior i = {})
                    ==> FINITE d2 /\
                        (!k.
                             k IN d2
                             ==> k SUBSET t /\
                                 ~(k = {}) /\
                                 (?a b. k = closed_interval [a,b])) /\
                        (!k1 k2.
                             k1 IN d2 /\ k2 IN d2 /\ ~(k1 = k2)
                             ==> interior k1 INTER interior k2 = {}) /\
                        UNIONS d2 = t
                    ==> FINITE d1 /\
                        (!k.
                             k IN d1
                             ==> k SUBSET s /\
                                 ~(k = {}) /\
                                 (?a b. k = closed_interval [a,b])) /\
                        (!k1 k2.
                             k1 IN d1 /\ k2 IN d1 /\ ~(k1 = k2)
                             ==> interior k1 INTER interior k2 = {}) /\
                        UNIONS d1 = s
                    ==> ~negligible (UNIONS d1) [802]
                    proof
                      assume UNIONS {i | i IN d1 /\ ~(interior i = {})} =
                             {} [803];
                      assume ?i. i IN d1 /\ interior i = {} [804];
                      assume FINITE d2 /\
                             (!k.
                                  k IN d2
                                  ==> k SUBSET t /\
                                      ~(k = {}) /\
                                      (?a b. k = closed_interval [a,b])) /\
                             (!k1 k2.
                                  k1 IN d2 /\ k2 IN d2 /\ ~(k1 = k2)
                                  ==> interior k1 INTER interior k2 =
                                      {}) /\
                             UNIONS d2 = t [805];
                      assume FINITE d1 /\
                             (!k.
                                  k IN d1
                                  ==> k SUBSET s /\
                                      ~(k = {}) /\
                                      (?a b. k = closed_interval [a,b])) /\
                             (!k1 k2.
                                  k1 IN d1 /\ k2 IN d1 /\ ~(k1 = k2)
                                  ==> interior k1 INTER interior k2 =
                                      {}) /\
                             UNIONS d1 = s [806];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),784,783,782,781,780,779,806,805,804,803;
                    ~negligible (UNIONS d1) [807]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [division_of])),784,783,782,781,780,779,778,777,786,794,802;
                    negligible
                    (UNIONS {i | i IN d1 /\ ~(interior i = {})} UNION
                     UNIONS {i | i IN d1 /\ interior i = {}})
                    ==> F [808]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [GSYM UNIONS_UNION;
  SET_RULE
    (parse_term "{x | x IN s /\\ ~Q x} UNION {x | x IN s /\\ Q x} = s")]),784,783,782,781,780,779,778,777,786,794,807;
                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "negligible(UNIONS {i | i IN d1 /\\ ~(interior i = {})} UNION\n                       UNIONS {i:real^N->bool | i IN d1 /\\ interior i = {}})")
  MP_TAC),784,783,782,781,780,779,778,777,786,794,801,808;
                  ~(UNIONS {i | i IN d1 /\ ~(interior i = {})} = {}) [809]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),784,783,782,781,780,779,778,777,786,793;
                  d1 division_of UNIONS d1 [810]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [division_of]),784,783,782,781,780,779,778,777,786;
                  {i | i IN d1 /\ ~(interior i = {})} SUBSET d1 [811]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (SET_TAC []),784,783,782,781,780,779,778,777,786;
                  d1 division_of UNIONS d1 /\
                  {i | i IN d1 /\ ~(interior i = {})} SUBSET d1 [812]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),784,783,782,781,780,779,778,777,786,810,811;
                  ?p.
                      p division_of UNIONS p /\
                      {i | i IN d1 /\ ~(interior i = {})} SUBSET p [813]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "d1:(real^N->bool)->bool")),784,783,782,781,780,779,778,777,786,812;
                  {i | i IN d1 /\ ~(interior i = {})} division_of
                  UNIONS {i | i IN d1 /\ ~(interior i = {})} [814]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIVISION_OF_SUBSET),784,783,782,781,780,779,778,777,786,813;
                  CARD {i | i IN d1 /\ ~(interior i = {})} + CARD d2 <
                  n /\
                  ~(UNIONS {i | i IN d1 /\ ~(interior i = {})} = {}) /\
                  {i | i IN d1 /\ ~(interior i = {})} division_of
                  UNIONS {i | i IN d1 /\ ~(interior i = {})} [815]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),784,783,782,781,780,779,778,777,786,792,809,814;
                  (?i. i IN d1 /\ interior i = {})
                  ==> FINITE d2 /\
                      (!k.
                           k IN d2
                           ==> k SUBSET t /\
                               ~(k = {}) /\
                               (?a b. k = closed_interval [a,b])) /\
                      (!k1 k2.
                           k1 IN d2 /\ k2 IN d2 /\ ~(k1 = k2)
                           ==> interior k1 INTER interior k2 = {}) /\
                      UNIONS d2 = t
                  ==> FINITE d1 /\
                      (!k.
                           k IN d1
                           ==> k SUBSET s /\
                               ~(k = {}) /\
                               (?a b. k = closed_interval [a,b])) /\
                      (!k1 k2.
                           k1 IN d1 /\ k2 IN d1 /\ ~(k1 = k2)
                           ==> interior k1 INTER interior k2 = {}) /\
                      UNIONS d1 = s
                  ==> FINITE {i | i IN d1 /\ ~(interior i = {})} /\
                      (!t.
                           t IN {i | i IN d1 /\ ~(interior i = {})}
                           ==> compact t) [816]
                  proof
                    assume ?i. i IN d1 /\ interior i = {} [817];
                    assume FINITE d2 /\
                           (!k.
                                k IN d2
                                ==> k SUBSET t /\
                                    ~(k = {}) /\
                                    (?a b. k = closed_interval [a,b])) /\
                           (!k1 k2.
                                k1 IN d2 /\ k2 IN d2 /\ ~(k1 = k2)
                                ==> interior k1 INTER interior k2 = {}) /\
                           UNIONS d2 = t [818];
                    assume FINITE d1 /\
                           (!k.
                                k IN d1
                                ==> k SUBSET s /\
                                    ~(k = {}) /\
                                    (?a b. k = closed_interval [a,b])) /\
                           (!k1 k2.
                                k1 IN d1 /\ k2 IN d1 /\ ~(k1 = k2)
                                ==> interior k1 INTER interior k2 = {}) /\
                           UNIONS d1 = s [819];
                    !t. t IN d1 /\ ~(interior t = {}) ==> compact t [820]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [COMPACT_INTERVAL]),784,783,782,781,780,779,819,818,817;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_RESTRICT; IN_ELIM_THM]),784,783,782,781,780,779,819,818,817,820;
                  FINITE {i | i IN d1 /\ ~(interior i = {})} /\
                  (!t.
                       t IN {i | i IN d1 /\ ~(interior i = {})}
                       ==> compact t) [821]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [division_of])),784,783,782,781,780,779,778,777,786,816;
                  compact (UNIONS {i | i IN d1 /\ ~(interior i = {})}) [822]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COMPACT_UNIONS),784,783,782,781,780,779,778,777,786,821;
                  compact t [823]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ELEMENTARY_COMPACT]),784,783,782,781,780,779,778,777,786;
                  compact (UNIONS {i | i IN d1 /\ ~(interior i = {})}) /\
                  compact t [824]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),784,783,782,781,780,779,778,777,786,822,823;
                  compact
                  {vector_add x y | x IN
                                    UNIONS
                                    {i | i IN d1 /\ ~(interior i = {})} /\
                                    y IN t} [825]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COMPACT_SUMS),784,783,782,781,780,779,778,777,786,824;
                  measurable
                  {vector_add x y | x IN
                                    UNIONS
                                    {i | i IN d1 /\ ~(interior i = {})} /\
                                    y IN t} [826]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MEASURABLE_COMPACT),784,783,782,781,780,779,778,777,786,825;
                  compact s /\ compact t [827]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ELEMENTARY_COMPACT]),784,783,782,781,780,779,778,777,786;
                  compact {vector_add x y | x IN s /\ y IN t} [828]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COMPACT_SUMS),784,783,782,781,780,779,778,777,786,827;
                  measurable {vector_add x y | x IN s /\ y IN t} [829]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MEASURABLE_COMPACT),784,783,782,781,780,779,778,777,786,828;
                  s = UNIONS d1 [830]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [division_of]),784,783,782,781,780,779,778,777,786;
                  {i | i IN d1 /\ ~(interior i = {})} SUBSET d1 [831]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (SET_TAC []),784,783,782,781,780,779,778,777,786;
                  UNIONS {i | i IN d1 /\ ~(interior i = {})} SUBSET
                  UNIONS d1 [832]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_UNIONS),784,783,782,781,780,779,778,777,786,831;
                  UNIONS {i | i IN d1 /\ ~(interior i = {})} SUBSET s [833]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "s:real^N->bool = UNIONS d1") SUBST1_TAC),784,783,782,781,780,779,778,777,786,830,832;
                  {vector_add x y | x IN
                                    UNIONS
                                    {i | i IN d1 /\ ~(interior i = {})} /\
                                    y IN t} SUBSET
                  {vector_add x y | x IN s /\ y IN t} [834]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE
     (parse_term
        "s' SUBSET s\n              ==> {f x y | x IN s' /\\ y IN t} SUBSET\n                  {f x y | x IN s /\\ y IN t}"))),784,783,782,781,780,779,778,777,786,833;
                  measurable
                  {vector_add x y | x IN
                                    UNIONS
                                    {i | i IN d1 /\ ~(interior i = {})} /\
                                    y IN t} /\
                  measurable {vector_add x y | x IN s /\ y IN t} /\
                  {vector_add x y | x IN
                                    UNIONS
                                    {i | i IN d1 /\ ~(interior i = {})} /\
                                    y IN t} SUBSET
                  {vector_add x y | x IN s /\ y IN t} [835]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),784,783,782,781,780,779,778,777,786,826,829,834;
                  real_le
                  (measure
                  {vector_add x y | x IN
                                    UNIONS
                                    {i | i IN d1 /\ ~(interior i = {})} /\
                                    y IN t})
                  (measure {vector_add x y | x IN s /\ y IN t}) [836]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MEASURE_SUBSET),784,783,782,781,780,779,778,777,786,835;
                  real_le
                  (root (dimindex (:N))
                  (measure
                  {vector_add x y | x IN
                                    UNIONS
                                    {i | i IN d1 /\ ~(interior i = {})} /\
                                    y IN t}))
                  (root (dimindex (:N))
                  (measure {vector_add x y | x IN s /\ y IN t})) [837]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC ROOT_MONO_LE),784,783,782,781,780,779,778,777,786,836;
                  FINITE {i | i IN d1 /\ interior i = {}} [838]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_RESTRICT),784,783,782,781,780,779,778,777,786,788;
                  !a b.
                      closed_interval [a,b] IN d1
                      ==> interior (closed_interval [a,b]) = {}
                      ==> negligible (closed_interval [a,b]) [839]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [INTERIOR_CLOSED_INTERVAL; NEGLIGIBLE_INTERVAL]),784,783,782,781,780,779,778,777,786;
                  !t. t IN d1 ==> interior t = {} ==> negligible t [840]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM (fun th -> GEN_REWRITE_TAC I [MATCH_MP FORALL_IN_DIVISION th])),784,783,782,781,780,779,778,777,786,839;
                  !t.
                      t IN {i | i IN d1 /\ interior i = {}}
                      ==> negligible t [841]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; IMP_CONJ]),784,783,782,781,780,779,778,777,786,840;
                  FINITE {i | i IN d1 /\ interior i = {}} /\
                  (!t.
                       t IN {i | i IN d1 /\ interior i = {}}
                       ==> negligible t) [842]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),784,783,782,781,780,779,778,777,786,838,841;
                  negligible (UNIONS {i | i IN d1 /\ interior i = {}}) [843]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NEGLIGIBLE_UNIONS),784,783,782,781,780,779,778,777,786,842;
                  (?i. i IN d1 /\ interior i = {})
                  ==> FINITE d2 /\
                      (!k.
                           k IN d2
                           ==> k SUBSET t /\
                               ~(k = {}) /\
                               (?a b. k = closed_interval [a,b])) /\
                      (!k1 k2.
                           k1 IN d2 /\ k2 IN d2 /\ ~(k1 = k2)
                           ==> interior k1 INTER interior k2 = {}) /\
                      UNIONS d2 = t
                  ==> FINITE d1 /\
                      (!k.
                           k IN d1
                           ==> k SUBSET s /\
                               ~(k = {}) /\
                               (?a b. k = closed_interval [a,b])) /\
                      (!k1 k2.
                           k1 IN d1 /\ k2 IN d1 /\ ~(k1 = k2)
                           ==> interior k1 INTER interior k2 = {}) /\
                      UNIONS d1 = s
                  ==> UNIONS d1 = s [844]
                  proof
                    assume ?i. i IN d1 /\ interior i = {} [845];
                    assume FINITE d2 /\
                           (!k.
                                k IN d2
                                ==> k SUBSET t /\
                                    ~(k = {}) /\
                                    (?a b. k = closed_interval [a,b])) /\
                           (!k1 k2.
                                k1 IN d2 /\ k2 IN d2 /\ ~(k1 = k2)
                                ==> interior k1 INTER interior k2 = {}) /\
                           UNIONS d2 = t [846];
                    assume FINITE d1 /\
                           (!k.
                                k IN d1
                                ==> k SUBSET s /\
                                    ~(k = {}) /\
                                    (?a b. k = closed_interval [a,b])) /\
                           (!k1 k2.
                                k1 IN d1 /\ k2 IN d1 /\ ~(k1 = k2)
                                ==> interior k1 INTER interior k2 = {}) /\
                           UNIONS d1 = s [847];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),784,783,782,781,780,779,847,846,845;
                  UNIONS d1 = s [848]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [division_of])),784,783,782,781,780,779,778,777,786,844;
                  UNIONS {i | i IN d1 /\ ~(interior i = {})} UNION
                  UNIONS {i | i IN d1 /\ interior i = {}} =
                  s [849]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [GSYM UNIONS_UNION;
  SET_RULE
    (parse_term "{x | x IN s /\\ ~Q x} UNION {x | x IN s /\\ Q x} = s")]),784,783,782,781,780,779,778,777,786,848;
                  UNIONS {i | i IN d1 /\ ~(interior i = {})} DIFF s UNION
                  s DIFF UNIONS {i | i IN d1 /\ ~(interior i = {})} SUBSET
                  UNIONS {i | i IN d1 /\ interior i = {}} [850]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (SET_RULE
     (parse_term
        "s' UNION s'' = s\n              ==> (s' DIFF s) UNION (s DIFF s') SUBSET s''"))),784,783,782,781,780,779,778,777,786,849;
                  negligible (UNIONS {i | i IN d1 /\ interior i = {}}) /\
                  UNIONS {i | i IN d1 /\ ~(interior i = {})} DIFF s UNION
                  s DIFF UNIONS {i | i IN d1 /\ ~(interior i = {})} SUBSET
                  UNIONS {i | i IN d1 /\ interior i = {}} [851]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),784,783,782,781,780,779,778,777,786,843,850;
                  ?s'.
                      negligible s' /\
                      UNIONS {i | i IN d1 /\ ~(interior i = {})} DIFF s UNION
                      s DIFF UNIONS {i | i IN d1 /\ ~(interior i = {})} SUBSET
                      s' [852]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term "UNIONS {i:real^N->bool | i IN d1 /\\ interior i = {}}")),784,783,782,781,780,779,778,777,786,851;
                  negligible
                  (UNIONS {i | i IN d1 /\ ~(interior i = {})} DIFF s UNION
                   s DIFF UNIONS {i | i IN d1 /\ ~(interior i = {})}) [853]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NEGLIGIBLE_SUBSET),784,783,782,781,780,779,778,777,786,852;
                  measure (UNIONS {i | i IN d1 /\ ~(interior i = {})}) =
                  measure s [854]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MEASURE_NEGLIGIBLE_SYMDIFF),784,783,782,781,780,779,778,777,786,853;
                  root (dimindex (:N))
                  (measure
                  (UNIONS {i | i IN d1 /\ ~(interior i = {})})) =
                  root (dimindex (:N)) (measure s) [855]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),784,783,782,781,780,779,778,777,786,854;
                  real_le
                  (root (dimindex (:N))
                  (measure
                  {vector_add x y | x IN
                                    UNIONS
                                    {i | i IN d1 /\ ~(interior i = {})} /\
                                    y IN t}))
                  (root (dimindex (:N))
                  (measure {vector_add x y | x IN s /\ y IN t})) /\
                  root (dimindex (:N))
                  (measure
                  (UNIONS {i | i IN d1 /\ ~(interior i = {})})) =
                  root (dimindex (:N)) (measure s) [856]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),784,783,782,781,780,779,778,777,786,837,855;
                  real_ge
                  (root (dimindex (:N))
                  (measure
                  {vector_add x y | x IN
                                    UNIONS
                                    {i | i IN d1 /\ ~(interior i = {})} /\
                                    y IN t}))
                  (real_add
                   (root (dimindex (:N))
                   (measure
                   (UNIONS {i | i IN d1 /\ ~(interior i = {})})))
                  (root (dimindex (:N)) (measure t)))
                  ==> real_ge
                      (root (dimindex (:N))
                      (measure {vector_add x y | x IN s /\ y IN t}))
                      (real_add (root (dimindex (:N)) (measure s))
                      (root (dimindex (:N)) (measure t))) [857]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term
        "c' <= c /\\ a' = a\n          ==> c' >= a' + b ==> c >= a + b"))),784,783,782,781,780,779,778,777,786,856;
                  (CARD {i | i IN d1 /\ ~(interior i = {})} + CARD d2 <
                   n /\
                   ~(UNIONS {i | i IN d1 /\ ~(interior i = {})} = {}) /\
                   {i | i IN d1 /\ ~(interior i = {})} division_of
                   UNIONS {i | i IN d1 /\ ~(interior i = {})}
                   ==> real_ge
                       (root (dimindex (:N))
                       (measure
                       {vector_add x y | x IN
                                         UNIONS
                                         {i | i IN d1 /\
                                              ~(interior i = {})} /\
                                         y IN t}))
                       (real_add
                        (root (dimindex (:N))
                        (measure
                        (UNIONS {i | i IN d1 /\ ~(interior i = {})})))
                       (root (dimindex (:N)) (measure t))))
                  ==> real_ge
                      (root (dimindex (:N))
                      (measure {vector_add x y | x IN s /\ y IN t}))
                      (real_add (root (dimindex (:N)) (measure s))
                      (root (dimindex (:N)) (measure t))) [858]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),784,783,782,781,780,779,778,777,786,815,857;
                  (CARD {i | i IN d1 /\ ~(interior i = {})} + CARD d2 <
                   n /\
                   ~(UNIONS {i | i IN d1 /\ ~(interior i = {})} = {}) /\
                   ~(t = {}) /\
                   {i | i IN d1 /\ ~(interior i = {})} division_of
                   UNIONS {i | i IN d1 /\ ~(interior i = {})} /\
                   d2 division_of t
                   ==> real_ge
                       (root (dimindex (:N))
                       (measure
                       {vector_add x y | x IN
                                         UNIONS
                                         {i | i IN d1 /\
                                              ~(interior i = {})} /\
                                         y IN t}))
                       (real_add
                        (root (dimindex (:N))
                        (measure
                        (UNIONS {i | i IN d1 /\ ~(interior i = {})})))
                       (root (dimindex (:N)) (measure t))))
                  ==> real_ge
                      (root (dimindex (:N))
                      (measure {vector_add x y | x IN s /\ y IN t}))
                      (real_add (root (dimindex (:N)) (measure s))
                      (root (dimindex (:N)) (measure t))) [859]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),784,783,782,781,780,779,778,777,786,858;
                  (!(d1 :(real^N->bool)->bool).
                   !d2 s t.
                       CARD d1 + CARD d2 < n /\
                       ~(s = {}) /\
                       ~(t = {}) /\
                       d1 division_of s /\
                       d2 division_of t
                       ==> real_ge
                           (root (dimindex (:N))
                           (measure
                           {vector_add x y | x IN s /\ y IN t}))
                           (real_add (root (dimindex (:N)) (measure s))
                           (root (dimindex (:N)) (measure t))))
                  ==> real_ge
                      (root (dimindex (:N))
                      (measure {vector_add x y | x IN s /\ y IN t}))
                      (real_add (root (dimindex (:N)) (measure s))
                      (root (dimindex (:N)) (measure t))) [860]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPECL
        [parse_term "{i:real^N->bool | i IN d1 /\\ ~(interior i = {})}";
        parse_term "d2:(real^N->bool)->bool";
        parse_term "UNIONS {i:real^N->bool | i IN d1 /\\ ~(interior i = {})}";
        parse_term "t:real^N->bool"]))),784,783,782,781,780,779,778,777,786,859;
                  real_ge
                  (root (dimindex (:N))
                  (measure {vector_add x y | x IN s /\ y IN t}))
                  (real_add (root (dimindex (:N)) (measure s))
                  (root (dimindex (:N)) (measure t))) [861]
                    by MIZ3_HOL_BRANCHES ["*"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REMOVE_THEN "*" MP_TAC),16,784,783,782,781,780,779,778,777,786,860;
                qed
                  by MIZ3_HOL_BRANCHES ["*"; "+"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REMOVE_THEN "+" (K ALL_TAC)),16,775,784,783,782,781,780,779,778,777,786,861;
                ~(?i. i IN d1 /\ interior i = {})
                ==> real_ge
                    (root (dimindex (:N))
                    (measure {vector_add x y | x IN s /\ y IN t}))
                    (real_add (root (dimindex (:N)) (measure s))
                    (root (dimindex (:N)) (measure t))) [862]
                proof
                  assume ~(?i. i IN d1 /\ interior i = {}) [863];
                  (!i. i IN d1 ==> ~(interior i = {}))
                  ==> real_ge
                      (root (dimindex (:N))
                      (measure {vector_add x y | x IN s /\ y IN t}))
                      (real_add (root (dimindex (:N)) (measure s))
                      (root (dimindex (:N)) (measure t))) [864]
                  proof
                    assume !i. i IN d1 ==> ~(interior i = {}) [865];
                    ?d. d SUBSET d1 /\ d HAS_SIZE 2 [866]
                      by MIZ3_HOL_BRANCHES ["+"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ((o) MATCH_MP_TAC (MATCH_MP CHOOSE_SUBSET))
     (MATCH_MP DIVISION_OF_FINITE))),775,784,783,782,781,780,779,778,777,865,784;
                    (((!) :((real^N->bool)->bool)->bool)
                     (\(i :real^N->bool).
                      ((((==>) :bool->bool->bool)
                        (((?) :(((real^N->bool)->bool)->bool)->bool)
                         (\(d :(real^N->bool)->bool).
                          (((?) :((real^N->bool)->bool)->bool)
                           (\(a' :real^N->bool).
                            ((((/\) :bool->bool->bool)
                              ((((SUBSET) :((real^N->bool)->bool)->((real^N->bool)->bool)->bool)
                                (d :(real^N->bool)->bool))
                               (d1 :(real^N->bool)->bool)))
                             ((((/\) :bool->bool->bool)
                               (((~) :bool->bool)
                                ((((=) :(real^N->bool)->(real^N->bool)->bool)
                                  (i :real^N->bool))
                                 (a' :real^N->bool))))
                              ((((=) :((real^N->bool)->bool)->((real^N->bool)->bool)->bool)
                                (d :(real^N->bool)->bool))
                               ((((INSERT) :(real^N->bool)->((real^N->bool)->bool)->(real^N->bool)->bool)
                                 (i :real^N->bool))
                                ((((INSERT) :(real^N->bool)->((real^N->bool)->bool)->(real^N->bool)->bool)
                                  (a' :real^N->bool))
                                 (EMPTY :(real^N->bool)->bool)))))))))))
                       (((real_ge :real->real->bool)
                         (((root :num->real->real)
                           ((dimindex :(N->bool)->num) (UNIV :N->bool)))
                          ((measure :(real^N->bool)->real)
                           ((GSPEC :(real^N->bool)->real^N->bool)
                            (\(v :real^N).
                             (((?) :(real^N->bool)->bool)
                              (\(y :real^N).
                               (((?) :(real^N->bool)->bool)
                                (\(x :real^N).
                                 ((((SETSPEC :real^N->bool->real^N->bool)
                                    (v :real^N))
                                   ((((/\) :bool->bool->bool)
                                     ((((IN) :real^N->(real^N->bool)->bool)
                                       (x :real^N)) (s :real^N->bool)))
                                    ((((IN) :real^N->(real^N->bool)->bool)
                                      (y :real^N)) (t :real^N->bool))))
                                  (((vector_add :real^N->real^N->real^N)
                                    (x :real^N)) (y :real^N))))))))))))
                        (((real_add :real->real->real)
                          (((root :num->real->real)
                            ((dimindex :(N->bool)->num)
                             (UNIV :N->bool)))
                           ((measure :(real^N->bool)->real)
                            (s :real^N->bool))))
                         (((root :num->real->real)
                           ((dimindex :(N->bool)->num) (UNIV :N->bool)))
                          ((measure :(real^N->bool)->real)
                           (t :real^N->bool)))))))) [867]
                    proof
                      let i be real^N->bool;
                      !j.
                          (?d. d SUBSET d1 /\ ~(i = j) /\ d = {i, j})
                          ==> real_ge
                              (root (dimindex (:N))
                              (measure
                              {vector_add x y | x IN s /\ y IN t}))
                              (real_add
                               (root (dimindex (:N)) (measure s))
                              (root (dimindex (:N)) (measure t))) [868]
                      proof
                        let j be real^N->bool;
                        ~(i = j)
                        ==> j IN d1
                        ==> i IN d1
                        ==> real_ge
                            (root (dimindex (:N))
                            (measure
                            {vector_add x y | x IN s /\ y IN t}))
                            (real_add
                             (root (dimindex (:N)) (measure s))
                            (root (dimindex (:N)) (measure t))) [869]
                        proof
                          assume ~(i = j) [870];
                          assume j IN d1 [871];
                          assume i IN d1 [872];
                          (?u v w z.
                              i = closed_interval [u,v] /\
                              j = closed_interval [w,z]) [873]
                            by MIZ3_HOL_CONTEXT ["+"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DIVISION_OF]),775,784,783,782,781,780,779,778,777,865,872,871,870;
                          !w z u v.
                              j = closed_interval [w,z]
                              ==> i = closed_interval [u,v]
                              ==> interior i INTER interior j = {}
                              ==> real_ge
                                  (root (dimindex (:N))
                                  (measure
                                  {vector_add x y | x IN s /\ y IN t}))
                                  (real_add
                                   (root (dimindex (:N)) (measure s))
                                  (root (dimindex (:N)) (measure t))) [874]
                          proof
                            let w z u v be real^N;
                            assume (j = closed_interval [w,z]) [875];
                            assume (i = closed_interval [u,v]) [876];
                            !k.
                                1 <= k /\
                                k <= dimindex (:N) /\
                                real_le
                                (((lambda i. real_min (v$i) (z$i)) :real^N)$
                                 k)
                                (((lambda i. real_max (u$i) (w$i)) :real^N)$
                                 k)
                                ==> real_ge
                                    (root (dimindex (:N))
                                    (measure
                                    {vector_add x y | x IN s /\ y IN t}))
                                    (real_add
                                     (root (dimindex (:N)) (measure s))
                                    (root (dimindex (:N)) (measure t))) [877]
                            proof
                              let k be num;
                              k <= dimindex (:N)
                              ==> 1 <= k
                              ==> real_le
                                  (((lambda i. real_min (v$i) (z$i)) :real^N)$
                                   k)
                                  (((lambda i. real_max (u$i) (w$i)) :real^N)$
                                   k)
                              ==> real_ge
                                  (root (dimindex (:N))
                                  (measure
                                  {vector_add x y | x IN s /\ y IN t}))
                                  (real_add
                                   (root (dimindex (:N)) (measure s))
                                  (root (dimindex (:N)) (measure t))) [878]
                              proof
                                assume k <= dimindex (:N) [879];
                                assume 1 <= k [880];
                                !a.
                                    real_le (real_min (v$k) (z$k)) a /\
                                    real_le a (real_max (u$k) (w$k))
                                    ==> real_ge
                                        (root (dimindex (:N))
                                        (measure
                                        {vector_add x y | x IN s /\
                                                          y IN t}))
                                        (real_add
                                         (root (dimindex (:N))
                                         (measure s))
                                        (root (dimindex (:N))
                                        (measure t))) [881]
                                proof
                                  let a be real;
                                  (closed_interval [w,z] IN d1
                                   ==> (!i.
                                            1 <= i /\
                                            i <= dimindex (:N)
                                            ==> real_lt (w$i) (z$i)))
                                  ==> (closed_interval [u,v] IN d1
                                       ==> (!i.
                                                1 <= i /\
                                                i <= dimindex (:N)
                                                ==> real_lt (u$i) (v$i)))
                                  ==> real_lt (u$k) (v$k) /\
                                      real_lt (w$k) (z$k) [882]
                                    by MIZ3_HOL_CONTEXT ["+"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),775,784,783,782,781,780,779,778,777,872,871,870,876,875,880,879;
                                  (closed_interval [w,z] IN d1
                                   ==> ~(interior
                                         (closed_interval [w,z]) =
                                         {}))
                                  ==> (closed_interval [u,v] IN d1
                                       ==> ~(interior
                                             (closed_interval [u,v]) =
                                             {}))
                                  ==> real_lt (u$k) (v$k) /\
                                      real_lt (w$k) (z$k) [883]
                                    by MIZ3_HOL_BRANCHES ["+"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INTERIOR_CLOSED_INTERVAL; INTERVAL_NE_EMPTY]),775,784,783,782,781,780,779,778,777,872,871,870,876,875,880,879,882;
                                  (!i. i IN d1 ==> ~(interior i = {}))
                                  ==> real_lt (u$k) (v$k) /\
                                      real_lt (w$k) (z$k) [884]
                                    by MIZ3_HOL_BRANCHES ["+"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (fun th ->
     then_ (MP_TAC (ISPEC (parse_term "interval[u:real^N,v]") th))
       (MP_TAC (ISPEC (parse_term "interval[w:real^N,z]") th)))),775,784,783,782,781,780,779,778,777,872,871,870,876,875,880,879,883;
                                  real_lt (u$k) (v$k) /\
                                  real_lt (w$k) (z$k) [885]
                                    by MIZ3_HOL_BRANCHES ["+"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!i:real^N->bool. i IN d1 ==> ~(interior i = {})")),775,784,783,782,781,780,779,778,777,865,872,871,870,876,875,880,879,884;
                                  real_le a (z$k)
                                  ==> real_le a (w$k)
                                  ==> real_le (v$k) a
                                  ==> real_le (u$k) a
                                  ==> real_ge
                                      (root (dimindex (:N))
                                      (measure
                                      {vector_add x y | x IN s /\
                                                        y IN t}))
                                      (real_add
                                       (root (dimindex (:N))
                                       (measure s))
                                      (root (dimindex (:N))
                                      (measure t))) [886]
                                  proof
                                    assume real_le a (z$k) [887];
                                    assume real_le a (w$k) [888];
                                    assume real_le (v$k) a [889];
                                    assume real_le (u$k) a [890];
                                    (CARD
                                     (IMAGE
                                      (IMAGE
                                      (\x. vector_sub x (a % basis k)))
                                     d1) +
                                     CARD d2 =
                                     n /\
                                     1 <= k /\
                                     k <= dimindex (:N) /\
                                     ~(IMAGE
                                       (\x. vector_sub x (a % basis k))
                                       i =
                                       IMAGE
                                       (\x. vector_sub x (a % basis k))
                                       j) /\
                                     IMAGE
                                     (\x. vector_sub x (a % basis k))
                                     i IN
                                     IMAGE
                                     (IMAGE
                                     (\x. vector_sub x (a % basis k)))
                                     d1 /\
                                     IMAGE
                                     (\x. vector_sub x (a % basis k))
                                     i SUBSET
                                     {x | real_le (x$k) (real_of_num 0)} /\
                                     IMAGE
                                     (\x. vector_sub x (a % basis k))
                                     j IN
                                     IMAGE
                                     (IMAGE
                                     (\x. vector_sub x (a % basis k)))
                                     d1 /\
                                     IMAGE
                                     (\x. vector_sub x (a % basis k))
                                     j SUBSET
                                     {x | real_ge (x$k) (real_of_num 0)} /\
                                     ~negligible
                                      (IMAGE
                                       (\x. vector_sub x (a % basis k))
                                      i) /\
                                     ~negligible
                                      (IMAGE
                                       (\x. vector_sub x (a % basis k))
                                      j) /\
                                     ~(IMAGE
                                       (\x. vector_sub x (a % basis k))
                                       s =
                                       {}) /\
                                     ~(t = {}) /\
                                     ~negligible
                                      (IMAGE
                                       (\x. vector_sub x (a % basis k))
                                      s) /\
                                     ~negligible t /\
                                     IMAGE
                                     (IMAGE
                                     (\x. vector_sub x (a % basis k)))
                                     d1 division_of
                                     IMAGE
                                     (\x. vector_sub x (a % basis k))
                                     s /\
                                     d2 division_of t
                                     ==> real_ge
                                         (root (dimindex (:N))
                                         (measure
                                         {vector_add x y | x IN
                                                           IMAGE
                                                           (\x.
                                                              vector_sub
                                                              x
                                                              (a %
                                                              basis k))
                                                           s /\
                                                           y IN t}))
                                         (real_add
                                          (root (dimindex (:N))
                                          (measure
                                          (IMAGE
                                           (\x.
                                                vector_sub x
                                                (a % basis k))
                                          s)))
                                         (root (dimindex (:N))
                                         (measure t))))
                                    ==> real_ge
                                        (root (dimindex (:N))
                                        (measure
                                        {vector_add x y | x IN s /\
                                                          y IN t}))
                                        (real_add
                                         (root (dimindex (:N))
                                         (measure s))
                                        (root (dimindex (:N))
                                        (measure t))) [891]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (thenl_ (then_ (then_ (ASM_REWRITE_TAC []) ANTS_TAC) (REPEAT CONJ_TAC))
  [then_
     (then_
        (then_
           (thenl_
              (then_
                 (then_
                    (then_ (then_ (EXPAND_TAC "n") AP_THM_TAC) AP_TERM_TAC)
                    (MATCH_MP_TAC CARD_IMAGE_INJ)) CONJ_TAC)
              [ALL_TAC; ASM_MESON_TAC [DIVISION_OF_FINITE]])
           (MATCH_MP_TAC
              (MESON []
                 (parse_term
                    "(!x y. Q x y ==> R x y)\n           ==> (!x y. P x /\\ P y /\\ Q x y ==> R x y)"))))
        (REWRITE_TAC [INJECTIVE_IMAGE])) VECTOR_ARITH_TAC;
  then_
    (then_
       (MATCH_MP_TAC
          (SET_RULE
             (parse_term
                "(!x y. f x = f y ==> x = y) /\\ ~(s = t)\n           ==> ~(IMAGE f s = IMAGE f t)")))
       (REWRITE_TAC
          [VECTOR_ARITH (parse_term "x - a:real^N = y - a <=> x = y")]))
    (ASM_MESON_TAC []);
  then_ (MATCH_MP_TAC FUN_IN_IMAGE) (ASM_MESON_TAC []);
  then_
    (then_
       (then_ (REWRITE_TAC [SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM])
          (ASM_SIMP_TAC
             [VECTOR_SUB_COMPONENT;
             VECTOR_MUL_COMPONENT;
             BASIS_COMPONENT;
             REAL_MUL_RID;
             REAL_LE_SUB_RADD;
             REAL_ADD_LID])) (REWRITE_TAC [IN_INTERVAL]))
    (ASM_MESON_TAC [REAL_LE_TRANS]);
  then_ (MATCH_MP_TAC FUN_IN_IMAGE) (ASM_MESON_TAC []);
  then_
    (then_
       (then_ (REWRITE_TAC [SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; real_ge])
          (ASM_SIMP_TAC
             [VECTOR_SUB_COMPONENT;
             VECTOR_MUL_COMPONENT;
             BASIS_COMPONENT;
             REAL_MUL_RID;
             REAL_LE_SUB_LADD;
             REAL_ADD_LID])) (REWRITE_TAC [IN_INTERVAL]))
    (ASM_MESON_TAC [REAL_LE_TRANS]);
  then_
    (then_ (REWRITE_TAC [VECTOR_ARITH (parse_term "x - a:real^N = --a + x")])
       (ASM_REWRITE_TAC [NEGLIGIBLE_TRANSLATION_EQ]))
    (ASM_MESON_TAC [NEGLIGIBLE_INTERVAL; INTERIOR_CLOSED_INTERVAL]);
  then_
    (then_ (REWRITE_TAC [VECTOR_ARITH (parse_term "x - a:real^N = --a + x")])
       (ASM_REWRITE_TAC [NEGLIGIBLE_TRANSLATION_EQ]))
    (ASM_MESON_TAC [NEGLIGIBLE_INTERVAL; INTERIOR_CLOSED_INTERVAL]);
  ASM_REWRITE_TAC [IMAGE_EQ_EMPTY];
  then_ (REWRITE_TAC [VECTOR_ARITH (parse_term "x - a:real^N = --a + x")])
    (ASM_REWRITE_TAC [NEGLIGIBLE_TRANSLATION_EQ]);
  then_ (REWRITE_TAC [VECTOR_ARITH (parse_term "x - a:real^N = --a + x")])
    (ASM_REWRITE_TAC [DIVISION_OF_TRANSLATION]);
  then_
    (then_
       (then_
          (then_
             (then_
                (MATCH_MP_TAC
                   (REAL_ARITH
                      (parse_term
                         "a = a' /\\ b = b' ==> a >= b + c ==> a' >= b' + c")))
                (REWRITE_TAC
                   [VECTOR_ARITH (parse_term "x - a:real^N = --a + x")]))
             (REWRITE_TAC [MEASURE_TRANSLATION]))
          (REWRITE_TAC
             [GSYM VECTOR_ADD_ASSOC;
             SET_RULE
               (parse_term
                  "{f x y | x IN IMAGE g s /\\ y IN t} =\n           {f (g x) y | x IN s /\\ y IN t}")]))
       (REWRITE_TAC
          [SET_RULE
             (parse_term
                "{a + x + y:real^N | x IN s /\\ y IN t} =\n           IMAGE (\\z. a + z) {x + y | x IN s /\\ y IN t}")]))
    (REWRITE_TAC [MEASURE_TRANSLATION])]),784,783,782,781,780,779,778,777,865,872,871,870,876,875,880,879,890,889,888,887;
                                    (!i j k'.
                                         CARD
                                         (IMAGE
                                          (IMAGE
                                          (\x.
                                               vector_sub x
                                               (a % basis k)))
                                         d1) +
                                         CARD d2 =
                                         n /\
                                         1 <= k' /\
                                         k' <= dimindex (:N) /\
                                         ~(i = j) /\
                                         i IN
                                         IMAGE
                                         (IMAGE
                                         (\x.
                                              vector_sub x
                                              (a % basis k)))
                                         d1 /\
                                         i SUBSET
                                         {x | real_le (x$k')
                                              (real_of_num 0)} /\
                                         j IN
                                         IMAGE
                                         (IMAGE
                                         (\x.
                                              vector_sub x
                                              (a % basis k)))
                                         d1 /\
                                         j SUBSET
                                         {x | real_ge (x$k')
                                              (real_of_num 0)} /\
                                         ~negligible i /\
                                         ~negligible j /\
                                         ~(IMAGE
                                           (\x.
                                                vector_sub x
                                                (a % basis k))
                                           s =
                                           {}) /\
                                         ~(t = {}) /\
                                         ~negligible
                                          (IMAGE
                                           (\x.
                                                vector_sub x
                                                (a % basis k))
                                          s) /\
                                         ~negligible t /\
                                         IMAGE
                                         (IMAGE
                                         (\x.
                                              vector_sub x
                                              (a % basis k)))
                                         d1 division_of
                                         IMAGE
                                         (\x.
                                              vector_sub x
                                              (a % basis k))
                                         s /\
                                         d2 division_of t
                                         ==> real_ge
                                             (root (dimindex (:N))
                                             (measure
                                             {vector_add x y | 
                                             x IN
                                             IMAGE
                                             (\x.
                                                  vector_sub x
                                                  (a % basis k))
                                             s /\
                                             y IN t}))
                                             (real_add
                                              (root (dimindex (:N))
                                              (measure
                                              (IMAGE
                                               (\x.
                                                    vector_sub x
                                                    (a % basis k))
                                              s)))
                                             (root (dimindex (:N))
                                             (measure t))))
                                    ==> real_ge
                                        (root (dimindex (:N))
                                        (measure
                                        {vector_add x y | x IN s /\
                                                          y IN t}))
                                        (real_add
                                         (root (dimindex (:N))
                                         (measure s))
                                        (root (dimindex (:N))
                                        (measure t))) [892]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPECL
        [parse_term "IMAGE (\\x:real^N. x - a % basis k) i";
        parse_term "IMAGE (\\x:real^N. x - a % basis k) j";
        parse_term "k:num"]))),784,783,782,781,780,779,778,777,865,872,871,870,876,875,880,879,890,889,888,887,891;
                                  qed
                                    by MIZ3_HOL_BRANCHES ["+"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (SPECL
        [parse_term "IMAGE (IMAGE (\\x:real^N. x - a % basis k)) d1";
        parse_term "d2:(real^N->bool)->bool";
        parse_term "IMAGE (\\x:real^N. x - a % basis k) s";
        parse_term "t:real^N->bool"]))),775,784,783,782,781,780,779,778,777,865,872,871,870,876,875,880,879,890,889,888,887,892;
                                  real_le a (v$k)
                                  ==> real_le a (u$k)
                                  ==> real_le (z$k) a
                                  ==> real_le (w$k) a
                                  ==> real_ge
                                      (root (dimindex (:N))
                                      (measure
                                      {vector_add x y | x IN s /\
                                                        y IN t}))
                                      (real_add
                                       (root (dimindex (:N))
                                       (measure s))
                                      (root (dimindex (:N))
                                      (measure t))) [893]
                                  proof
                                    assume real_le a (v$k) [894];
                                    assume real_le a (u$k) [895];
                                    assume real_le (z$k) a [896];
                                    assume real_le (w$k) a [897];
                                    (CARD
                                     (IMAGE
                                      (IMAGE
                                      (\x. vector_sub x (a % basis k)))
                                     d1) +
                                     CARD d2 =
                                     n /\
                                     1 <= k /\
                                     k <= dimindex (:N) /\
                                     ~(IMAGE
                                       (\x. vector_sub x (a % basis k))
                                       j =
                                       IMAGE
                                       (\x. vector_sub x (a % basis k))
                                       i) /\
                                     IMAGE
                                     (\x. vector_sub x (a % basis k))
                                     j IN
                                     IMAGE
                                     (IMAGE
                                     (\x. vector_sub x (a % basis k)))
                                     d1 /\
                                     IMAGE
                                     (\x. vector_sub x (a % basis k))
                                     j SUBSET
                                     {x | real_le (x$k) (real_of_num 0)} /\
                                     IMAGE
                                     (\x. vector_sub x (a % basis k))
                                     i IN
                                     IMAGE
                                     (IMAGE
                                     (\x. vector_sub x (a % basis k)))
                                     d1 /\
                                     IMAGE
                                     (\x. vector_sub x (a % basis k))
                                     i SUBSET
                                     {x | real_ge (x$k) (real_of_num 0)} /\
                                     ~negligible
                                      (IMAGE
                                       (\x. vector_sub x (a % basis k))
                                      j) /\
                                     ~negligible
                                      (IMAGE
                                       (\x. vector_sub x (a % basis k))
                                      i) /\
                                     ~(IMAGE
                                       (\x. vector_sub x (a % basis k))
                                       s =
                                       {}) /\
                                     ~(t = {}) /\
                                     ~negligible
                                      (IMAGE
                                       (\x. vector_sub x (a % basis k))
                                      s) /\
                                     ~negligible t /\
                                     IMAGE
                                     (IMAGE
                                     (\x. vector_sub x (a % basis k)))
                                     d1 division_of
                                     IMAGE
                                     (\x. vector_sub x (a % basis k))
                                     s /\
                                     d2 division_of t
                                     ==> real_ge
                                         (root (dimindex (:N))
                                         (measure
                                         {vector_add x y | x IN
                                                           IMAGE
                                                           (\x.
                                                              vector_sub
                                                              x
                                                              (a %
                                                              basis k))
                                                           s /\
                                                           y IN t}))
                                         (real_add
                                          (root (dimindex (:N))
                                          (measure
                                          (IMAGE
                                           (\x.
                                                vector_sub x
                                                (a % basis k))
                                          s)))
                                         (root (dimindex (:N))
                                         (measure t))))
                                    ==> real_ge
                                        (root (dimindex (:N))
                                        (measure
                                        {vector_add x y | x IN s /\
                                                          y IN t}))
                                        (real_add
                                         (root (dimindex (:N))
                                         (measure s))
                                        (root (dimindex (:N))
                                        (measure t))) [898]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (thenl_ (then_ (then_ (ASM_REWRITE_TAC []) ANTS_TAC) (REPEAT CONJ_TAC))
  [then_
     (then_
        (then_
           (thenl_
              (then_
                 (then_
                    (then_ (then_ (EXPAND_TAC "n") AP_THM_TAC) AP_TERM_TAC)
                    (MATCH_MP_TAC CARD_IMAGE_INJ)) CONJ_TAC)
              [ALL_TAC; ASM_MESON_TAC [DIVISION_OF_FINITE]])
           (MATCH_MP_TAC
              (MESON []
                 (parse_term
                    "(!x y. Q x y ==> R x y)\n           ==> (!x y. P x /\\ P y /\\ Q x y ==> R x y)"))))
        (REWRITE_TAC [INJECTIVE_IMAGE])) VECTOR_ARITH_TAC;
  then_
    (then_
       (MATCH_MP_TAC
          (SET_RULE
             (parse_term
                "(!x y. f x = f y ==> x = y) /\\ ~(s = t)\n           ==> ~(IMAGE f s = IMAGE f t)")))
       (REWRITE_TAC
          [VECTOR_ARITH (parse_term "x - a:real^N = y - a <=> x = y")]))
    (ASM_MESON_TAC []);
  then_ (MATCH_MP_TAC FUN_IN_IMAGE) (ASM_MESON_TAC []);
  then_
    (then_
       (then_ (REWRITE_TAC [SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM])
          (ASM_SIMP_TAC
             [VECTOR_SUB_COMPONENT;
             VECTOR_MUL_COMPONENT;
             BASIS_COMPONENT;
             REAL_MUL_RID;
             REAL_LE_SUB_RADD;
             REAL_ADD_LID])) (REWRITE_TAC [IN_INTERVAL]))
    (ASM_MESON_TAC [REAL_LE_TRANS]);
  then_ (MATCH_MP_TAC FUN_IN_IMAGE) (ASM_MESON_TAC []);
  then_
    (then_
       (then_ (REWRITE_TAC [SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; real_ge])
          (ASM_SIMP_TAC
             [VECTOR_SUB_COMPONENT;
             VECTOR_MUL_COMPONENT;
             BASIS_COMPONENT;
             REAL_MUL_RID;
             REAL_LE_SUB_LADD;
             REAL_ADD_LID])) (REWRITE_TAC [IN_INTERVAL]))
    (ASM_MESON_TAC [REAL_LE_TRANS]);
  then_
    (then_ (REWRITE_TAC [VECTOR_ARITH (parse_term "x - a:real^N = --a + x")])
       (ASM_REWRITE_TAC [NEGLIGIBLE_TRANSLATION_EQ]))
    (ASM_MESON_TAC [NEGLIGIBLE_INTERVAL; INTERIOR_CLOSED_INTERVAL]);
  then_
    (then_ (REWRITE_TAC [VECTOR_ARITH (parse_term "x - a:real^N = --a + x")])
       (ASM_REWRITE_TAC [NEGLIGIBLE_TRANSLATION_EQ]))
    (ASM_MESON_TAC [NEGLIGIBLE_INTERVAL; INTERIOR_CLOSED_INTERVAL]);
  ASM_REWRITE_TAC [IMAGE_EQ_EMPTY];
  then_ (REWRITE_TAC [VECTOR_ARITH (parse_term "x - a:real^N = --a + x")])
    (ASM_REWRITE_TAC [NEGLIGIBLE_TRANSLATION_EQ]);
  then_ (REWRITE_TAC [VECTOR_ARITH (parse_term "x - a:real^N = --a + x")])
    (ASM_REWRITE_TAC [DIVISION_OF_TRANSLATION]);
  then_
    (then_
       (then_
          (then_
             (then_
                (MATCH_MP_TAC
                   (REAL_ARITH
                      (parse_term
                         "a = a' /\\ b = b' ==> a >= b + c ==> a' >= b' + c")))
                (REWRITE_TAC
                   [VECTOR_ARITH (parse_term "x - a:real^N = --a + x")]))
             (REWRITE_TAC [MEASURE_TRANSLATION]))
          (REWRITE_TAC
             [GSYM VECTOR_ADD_ASSOC;
             SET_RULE
               (parse_term
                  "{f x y | x IN IMAGE g s /\\ y IN t} =\n           {f (g x) y | x IN s /\\ y IN t}")]))
       (REWRITE_TAC
          [SET_RULE
             (parse_term
                "{a + x + y:real^N | x IN s /\\ y IN t} =\n           IMAGE (\\z. a + z) {x + y | x IN s /\\ y IN t}")]))
    (REWRITE_TAC [MEASURE_TRANSLATION])]),784,783,782,781,780,779,778,777,865,872,871,870,876,875,880,879,897,896,895,894;
                                    (!i j k'.
                                         CARD
                                         (IMAGE
                                          (IMAGE
                                          (\x.
                                               vector_sub x
                                               (a % basis k)))
                                         d1) +
                                         CARD d2 =
                                         n /\
                                         1 <= k' /\
                                         k' <= dimindex (:N) /\
                                         ~(i = j) /\
                                         i IN
                                         IMAGE
                                         (IMAGE
                                         (\x.
                                              vector_sub x
                                              (a % basis k)))
                                         d1 /\
                                         i SUBSET
                                         {x | real_le (x$k')
                                              (real_of_num 0)} /\
                                         j IN
                                         IMAGE
                                         (IMAGE
                                         (\x.
                                              vector_sub x
                                              (a % basis k)))
                                         d1 /\
                                         j SUBSET
                                         {x | real_ge (x$k')
                                              (real_of_num 0)} /\
                                         ~negligible i /\
                                         ~negligible j /\
                                         ~(IMAGE
                                           (\x.
                                                vector_sub x
                                                (a % basis k))
                                           s =
                                           {}) /\
                                         ~(t = {}) /\
                                         ~negligible
                                          (IMAGE
                                           (\x.
                                                vector_sub x
                                                (a % basis k))
                                          s) /\
                                         ~negligible t /\
                                         IMAGE
                                         (IMAGE
                                         (\x.
                                              vector_sub x
                                              (a % basis k)))
                                         d1 division_of
                                         IMAGE
                                         (\x.
                                              vector_sub x
                                              (a % basis k))
                                         s /\
                                         d2 division_of t
                                         ==> real_ge
                                             (root (dimindex (:N))
                                             (measure
                                             {vector_add x y | 
                                             x IN
                                             IMAGE
                                             (\x.
                                                  vector_sub x
                                                  (a % basis k))
                                             s /\
                                             y IN t}))
                                             (real_add
                                              (root (dimindex (:N))
                                              (measure
                                              (IMAGE
                                               (\x.
                                                    vector_sub x
                                                    (a % basis k))
                                              s)))
                                             (root (dimindex (:N))
                                             (measure t))))
                                    ==> real_ge
                                        (root (dimindex (:N))
                                        (measure
                                        {vector_add x y | x IN s /\
                                                          y IN t}))
                                        (real_add
                                         (root (dimindex (:N))
                                         (measure s))
                                        (root (dimindex (:N))
                                        (measure t))) [899]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPECL
        [parse_term "IMAGE (\\x:real^N. x - a % basis k) j";
        parse_term "IMAGE (\\x:real^N. x - a % basis k) i";
        parse_term "k:num"]))),784,783,782,781,780,779,778,777,865,872,871,870,876,875,880,879,897,896,895,894,898;
                                  qed
                                    by MIZ3_HOL_BRANCHES ["+"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (SPECL
        [parse_term "IMAGE (IMAGE (\\x:real^N. x - a % basis k)) d1";
        parse_term "d2:(real^N->bool)->bool";
        parse_term "IMAGE (\\x:real^N. x - a % basis k) s";
        parse_term "t:real^N->bool"]))),775,784,783,782,781,780,779,778,777,865,872,871,870,876,875,880,879,897,896,895,894,899;
                                  real_le (u$k) a /\
                                  real_le (v$k) a /\
                                  real_le a (w$k) /\
                                  real_le a (z$k) \/
                                  real_le (w$k) a /\
                                  real_le (z$k) a /\
                                  real_le a (u$k) /\
                                  real_le a (v$k)
                                  ==> real_ge
                                      (root (dimindex (:N))
                                      (measure
                                      {vector_add x y | x IN s /\
                                                        y IN t}))
                                      (real_add
                                       (root (dimindex (:N))
                                       (measure s))
                                      (root (dimindex (:N))
                                      (measure t))) [900]
                                    by MIZ3_HOL_BRANCHES ["+"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),775,784,783,782,781,780,779,778,777,865,872,871,870,876,875,880,879,886,893;
                                  (real_lt (u$k) (v$k) /\
                                   real_lt (w$k) (z$k)
                                   ==> real_le (u$k) a /\
                                       real_le (v$k) a /\
                                       real_le a (w$k) /\
                                       real_le a (z$k) \/
                                       real_le (w$k) a /\
                                       real_le (z$k) a /\
                                       real_le a (u$k) /\
                                       real_le a (v$k))
                                  ==> real_ge
                                      (root (dimindex (:N))
                                      (measure
                                      {vector_add x y | x IN s /\
                                                        y IN t}))
                                      (real_add
                                       (root (dimindex (:N))
                                       (measure s))
                                      (root (dimindex (:N))
                                      (measure t))) [901]
                                    by MIZ3_HOL_BRANCHES ["+"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),775,784,783,782,781,780,779,778,777,865,872,871,870,876,875,880,879,885,900;
                                qed
                                  by MIZ3_HOL_BRANCHES ["+"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP
        (REAL_ARITH
           (parse_term
              "min v z <= a /\\ a <= max u w\n        ==> u < v /\\ w < z\n            ==> u <= a /\\ v <= a /\\ a <= w /\\ a <= z \\/\n                w <= a /\\ z <= a /\\ a <= u /\\ a <= v"))))),775,784,783,782,781,780,779,778,777,865,872,871,870,876,875,880,879,901;
                                (?x.
                                     real_le (real_min (v$k) (z$k)) x /\
                                     real_le x (real_max (u$k) (w$k)))
                                ==> real_ge
                                    (root (dimindex (:N))
                                    (measure
                                    {vector_add x y | x IN s /\ y IN t}))
                                    (real_add
                                     (root (dimindex (:N)) (measure s))
                                    (root (dimindex (:N)) (measure t))) [902]
                                  by MIZ3_HOL_BRANCHES ["+"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "a:real") MP_TAC)),775,784,783,782,781,780,779,778,777,865,872,871,870,876,875,880,879,881;
                                real_le (real_min (v$k) (z$k))
                                (real_max (u$k) (w$k))
                                ==> real_ge
                                    (root (dimindex (:N))
                                    (measure
                                    {vector_add x y | x IN s /\ y IN t}))
                                    (real_add
                                     (root (dimindex (:N)) (measure s))
                                    (root (dimindex (:N)) (measure t))) [903]
                                  by MIZ3_HOL_BRANCHES ["+"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [REAL_LE_BETWEEN]),775,784,783,782,781,780,779,778,777,865,872,871,870,876,875,880,879,902;
                              qed
                                by MIZ3_HOL_BRANCHES ["+"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC
  [LAMBDA_BETA;
  ASSUME (parse_term "1 <= k");
  ASSUME (parse_term "k <= dimindex(:N)")]),775,784,783,782,781,780,779,778,777,865,872,871,870,876,875,880,879,903;
                            qed
                              by MIZ3_HOL_BRANCHES ["+"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),775,784,783,782,781,780,779,778,777,865,872,871,870,876,875,878;
                            (?i.
                                 1 <= i /\
                                 i <= dimindex (:N) /\
                                 real_le
                                 (((lambda i. real_min (v$i) (z$i)) :real^N)$
                                  i)
                                 (((lambda i. real_max (u$i) (w$i)) :real^N)$
                                  i))
                            ==> real_ge
                                (root (dimindex (:N))
                                (measure
                                {vector_add x y | x IN s /\ y IN t}))
                                (real_add
                                 (root (dimindex (:N)) (measure s))
                                (root (dimindex (:N)) (measure t))) [904]
                              by MIZ3_HOL_BRANCHES ["+"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "k:num") MP_TAC)),775,784,783,782,781,780,779,778,777,865,872,871,870,876,875,877;
                            interior
                            (closed_interval
                            [(lambda i. real_max (u$i) (w$i)),
                             (lambda i. real_min (v$i) (z$i))]) =
                            ({} :real^N->bool)
                            ==> real_ge
                                (root (dimindex (:N))
                                (measure
                                {vector_add x y | x IN s /\ y IN t}))
                                (real_add
                                 (root (dimindex (:N)) (measure s))
                                (root (dimindex (:N)) (measure t))) [905]
                              by MIZ3_HOL_BRANCHES ["+"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INTERIOR_CLOSED_INTERVAL; INTERVAL_EQ_EMPTY]),775,784,783,782,781,780,779,778,777,865,872,871,870,876,875,904;
                          qed
                            by MIZ3_HOL_BRANCHES ["+"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM INTERIOR_INTER; INTER_INTERVAL]),775,784,783,782,781,780,779,778,777,865,872,871,870,876,875,905;
                          interior i INTER interior j = {}
                          ==> real_ge
                              (root (dimindex (:N))
                              (measure
                              {vector_add x y | x IN s /\ y IN t}))
                              (real_add
                               (root (dimindex (:N)) (measure s))
                              (root (dimindex (:N)) (measure t))) [906]
                            by MIZ3_HOL_BRANCHES ["+"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?u v w z. i = interval[u:real^N,v] /\\ j = interval[w:real^N,z]")
  STRIP_ASSUME_TAC),775,784,783,782,781,780,779,778,777,865,872,871,870,873,874;
                          (i IN d1 /\ j IN d1 /\ ~(i = j)
                           ==> interior i INTER interior j = {})
                          ==> real_ge
                              (root (dimindex (:N))
                              (measure
                              {vector_add x y | x IN s /\ y IN t}))
                              (real_add
                               (root (dimindex (:N)) (measure s))
                              (root (dimindex (:N)) (measure t))) [907]
                            by MIZ3_HOL_BRANCHES ["+"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),775,784,783,782,781,780,779,778,777,865,872,871,870,906;
                          (!k1 k2.
                               k1 IN d1 /\ k2 IN d1 /\ ~(k1 = k2)
                               ==> interior k1 INTER interior k2 = {})
                          ==> real_ge
                              (root (dimindex (:N))
                              (measure
                              {vector_add x y | x IN s /\ y IN t}))
                              (real_add
                               (root (dimindex (:N)) (measure s))
                              (root (dimindex (:N)) (measure t))) [908]
                            by MIZ3_HOL_BRANCHES ["+"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPECL [parse_term "i:real^N->bool"; parse_term "j:real^N->bool"]))),775,784,783,782,781,780,779,778,777,865,872,871,870,907;
                          FINITE d1 /\
                          (!k.
                               k IN d1
                               ==> k SUBSET s /\
                                   ~(k = {}) /\
                                   (?a b. k = closed_interval [a,b])) /\
                          (!k1 k2.
                               k1 IN d1 /\ k2 IN d1 /\ ~(k1 = k2)
                               ==> interior k1 INTER interior k2 = {}) /\
                          UNIONS d1 = s
                          ==> real_ge
                              (root (dimindex (:N))
                              (measure
                              {vector_add x y | x IN s /\ y IN t}))
                              (real_add
                               (root (dimindex (:N)) (measure s))
                              (root (dimindex (:N)) (measure t))) [909]
                            by MIZ3_HOL_BRANCHES ["+"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) ((o) MP_TAC (el 2)) CONJUNCTS)),775,784,783,782,781,780,779,778,777,865,872,871,870,908;
                          d1 division_of s
                          ==> real_ge
                              (root (dimindex (:N))
                              (measure
                              {vector_add x y | x IN s /\ y IN t}))
                              (real_add
                               (root (dimindex (:N)) (measure s))
                              (root (dimindex (:N)) (measure t))) [910]
                            by MIZ3_HOL_BRANCHES ["+"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [division_of]),775,784,783,782,781,780,779,778,777,865,872,871,870,909;
                        qed
                          by MIZ3_HOL_BRANCHES ["+"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (ASSUME (parse_term "d1 division_of (s:real^N->bool)"))),775,784,783,782,781,780,779,778,777,865,872,871,870,910;
                        (i IN d1 /\ j IN d1) /\ ~(i = j)
                        ==> real_ge
                            (root (dimindex (:N))
                            (measure
                            {vector_add x y | x IN s /\ y IN t}))
                            (real_add
                             (root (dimindex (:N)) (measure s))
                            (root (dimindex (:N)) (measure t))) [911]
                          by MIZ3_HOL_BRANCHES ["+"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),775,784,783,782,781,780,779,778,777,865,869;
                        (?d. d = {i, j} /\ d SUBSET d1 /\ ~(i = j))
                        ==> real_ge
                            (root (dimindex (:N))
                            (measure
                            {vector_add x y | x IN s /\ y IN t}))
                            (real_add
                             (root (dimindex (:N)) (measure s))
                            (root (dimindex (:N)) (measure t))) [912]
                          by MIZ3_HOL_BRANCHES ["+"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [UNWIND_THM2; INSERT_SUBSET; EMPTY_SUBSET]),775,784,783,782,781,780,779,778,777,865,911;
                      qed
                        by MIZ3_HOL_BRANCHES ["+"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "p /\\ q /\\ r <=> r /\\ p /\\ q")]),775,784,783,782,781,780,779,778,777,865,912;
                      (?a' d. d SUBSET d1 /\ ~(i = a') /\ d = {i, a'})
                      ==> real_ge
                          (root (dimindex (:N))
                          (measure {vector_add x y | x IN s /\ y IN t}))
                          (real_add (root (dimindex (:N)) (measure s))
                          (root (dimindex (:N)) (measure t))) [913]
                        by MIZ3_HOL_BRANCHES ["+"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "j:real^N->bool") MP_TAC)),775,784,783,782,781,780,779,778,777,865,868;
                    qed
                      by MIZ3_HOL_BRANCHES ["+"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SWAP_EXISTS_THM]),775,784,783,782,781,780,779,778,777,865,913;
                    ((((==>) :bool->bool->bool)
                      (((?) :((real^N->bool)->bool)->bool)
                       (\(a :real^N->bool).
                        (((?) :(((real^N->bool)->bool)->bool)->bool)
                         (\(d :(real^N->bool)->bool).
                          (((?) :((real^N->bool)->bool)->bool)
                           (\(a' :real^N->bool).
                            ((((/\) :bool->bool->bool)
                              ((((SUBSET) :((real^N->bool)->bool)->((real^N->bool)->bool)->bool)
                                (d :(real^N->bool)->bool))
                               (d1 :(real^N->bool)->bool)))
                             ((((/\) :bool->bool->bool)
                               (((~) :bool->bool)
                                ((((=) :(real^N->bool)->(real^N->bool)->bool)
                                  (a :real^N->bool))
                                 (a' :real^N->bool))))
                              ((((=) :((real^N->bool)->bool)->((real^N->bool)->bool)->bool)
                                (d :(real^N->bool)->bool))
                               ((((INSERT) :(real^N->bool)->((real^N->bool)->bool)->(real^N->bool)->bool)
                                 (a :real^N->bool))
                                ((((INSERT) :(real^N->bool)->((real^N->bool)->bool)->(real^N->bool)->bool)
                                  (a' :real^N->bool))
                                 (EMPTY :(real^N->bool)->bool)))))))))))))
                     (((real_ge :real->real->bool)
                       (((root :num->real->real)
                         ((dimindex :(N->bool)->num) (UNIV :N->bool)))
                        ((measure :(real^N->bool)->real)
                         ((GSPEC :(real^N->bool)->real^N->bool)
                          (\(v :real^N).
                           (((?) :(real^N->bool)->bool)
                            (\(y :real^N).
                             (((?) :(real^N->bool)->bool)
                              (\(x :real^N).
                               ((((SETSPEC :real^N->bool->real^N->bool)
                                  (v :real^N))
                                 ((((/\) :bool->bool->bool)
                                   ((((IN) :real^N->(real^N->bool)->bool)
                                     (x :real^N)) (s :real^N->bool)))
                                  ((((IN) :real^N->(real^N->bool)->bool)
                                    (y :real^N)) (t :real^N->bool))))
                                (((vector_add :real^N->real^N->real^N)
                                  (x :real^N)) (y :real^N))))))))))))
                      (((real_add :real->real->real)
                        (((root :num->real->real)
                          ((dimindex :(N->bool)->num) (UNIV :N->bool)))
                         ((measure :(real^N->bool)->real)
                          (s :real^N->bool))))
                       (((root :num->real->real)
                         ((dimindex :(N->bool)->num) (UNIV :N->bool)))
                        ((measure :(real^N->bool)->real)
                         (t :real^N->bool)))))) [914]
                      by MIZ3_HOL_BRANCHES ["+"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "i:real^N->bool") MP_TAC)),775,784,783,782,781,780,779,778,777,865,867;
                    (?d a a'. d SUBSET d1 /\ ~(a = a') /\ d = {a, a'})
                    ==> real_ge
                        (root (dimindex (:N))
                        (measure {vector_add x y | x IN s /\ y IN t}))
                        (real_add (root (dimindex (:N)) (measure s))
                        (root (dimindex (:N)) (measure t))) [915]
                      by MIZ3_HOL_BRANCHES ["+"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SWAP_EXISTS_THM]),775,784,783,782,781,780,779,778,777,865,914;
                    (?d.
                         d SUBSET d1 /\
                         (?a a'. ~(a = a') /\ d = {a, a'}))
                    ==> real_ge
                        (root (dimindex (:N))
                        (measure {vector_add x y | x IN s /\ y IN t}))
                        (real_add (root (dimindex (:N)) (measure s))
                        (root (dimindex (:N)) (measure t))) [916]
                      by MIZ3_HOL_BRANCHES ["+"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_AND_EXISTS_THM]),775,784,783,782,781,780,779,778,777,865,915;
                    (?d. d SUBSET d1 /\ d HAS_SIZE 2)
                    ==> real_ge
                        (root (dimindex (:N))
                        (measure {vector_add x y | x IN s /\ y IN t}))
                        (real_add (root (dimindex (:N)) (measure s))
                        (root (dimindex (:N)) (measure t))) [917]
                      by MIZ3_HOL_BRANCHES ["+"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC (LAND_CONV (ONCE_DEPTH_CONV HAS_SIZE_CONV))),775,784,783,782,781,780,779,778,777,865,916;
                    real_ge
                    (root (dimindex (:N))
                    (measure {vector_add x y | x IN s /\ y IN t}))
                    (real_add (root (dimindex (:N)) (measure s))
                    (root (dimindex (:N)) (measure t))) [918]
                      by MIZ3_HOL_BRANCHES ["+"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "?d:(real^N->bool)->bool. d SUBSET d1 /\\ d HAS_SIZE 2") MP_TAC),775,784,783,782,781,780,779,778,777,865,866,917;
                  qed
                    by MIZ3_HOL_BRANCHES ["*"; "+"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REMOVE_THEN "*" (K ALL_TAC)),16,775,784,783,782,781,780,779,778,777,865,918;
                  (!i. ~(i IN d1 /\ interior i = {}))
                  ==> real_ge
                      (root (dimindex (:N))
                      (measure {vector_add x y | x IN s /\ y IN t}))
                      (real_add (root (dimindex (:N)) (measure s))
                      (root (dimindex (:N)) (measure t))) [919]
                    by MIZ3_HOL_BRANCHES ["*"; "+"; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "~(a /\\ b) <=> a ==> ~b")]),16,775,784,783,782,781,780,779,778,777,864;
                qed
                  by MIZ3_HOL_BRANCHES ["*"; "+"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [NOT_EXISTS_THM]))),16,775,784,783,782,781,780,779,778,777,863,919;
              qed
                by MIZ3_HOL_BRANCHES ["*"; "+"; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "?i:real^N->bool. i IN d1 /\\ interior i = {}")),16,775,784,783,782,781,780,779,778,777,785,862;
            qed
              by MIZ3_HOL_BRANCHES ["*"; "+"] 1 (REPEAT STRIP_TAC),16,775,776;
            (!(d1 :(real^N->bool)->bool).
             !d2 s t.
                 2 <= CARD d1 /\
                 ~negligible s /\
                 ~negligible t /\
                 CARD d1 + CARD d2 = n /\
                 ~(s = {}) /\
                 ~(t = {}) /\
                 d1 division_of s /\
                 d2 division_of t
                 ==> real_ge
                     (root (dimindex (:N))
                     (measure {vector_add x y | x IN s /\ y IN t}))
                     (real_add (root (dimindex (:N)) (measure s))
                     (root (dimindex (:N)) (measure t)))) [920] by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term
     "!d1 d2 s t i j k.\n        CARD d1 + CARD d2 = n /\\\n        1 <= k /\\ k <= dimindex(:N) /\\ ~(i = j) /\\\n        i IN d1 /\\ i SUBSET {x:real^N | x$k <= &0} /\\\n        j IN d1 /\\ j SUBSET {x | x$k >= &0} /\\\n        ~(negligible i) /\\ ~(negligible j) /\\\n        ~(s = {}) /\\ ~(t = {}) /\\ ~(negligible s) /\\ ~(negligible t) /\\\n        d1 division_of s /\\ d2 division_of t\n        ==> root(dimindex (:N)) (measure {x + y | x IN s /\\ y IN t}) >=\n            root(dimindex (:N)) (measure s) + root(dimindex (:N)) (measure t)")
  MP_TAC),16,773,774;
            (!(d1 :(real^N->bool)->bool).
             !d2 s t.
                 2 <= CARD d1 /\ ~negligible s /\ ~negligible t
                 ==> CARD d1 + CARD d2 = n /\
                     ~(s = {}) /\
                     ~(t = {}) /\
                     d1 division_of s /\
                     d2 division_of t
                 ==> real_ge
                     (root (dimindex (:N))
                     (measure {vector_add x y | x IN s /\ y IN t}))
                     (real_add (root (dimindex (:N)) (measure s))
                     (root (dimindex (:N)) (measure t)))) [921]
              by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IMP_IMP; GSYM CONJ_ASSOC]),16,920;
            (!(d1 :(real^N->bool)->bool).
             !d2 s t.
                 (CARD d1 + CARD d2 = n /\
                  ~(s = {}) /\
                  ~(t = {}) /\
                  d1 division_of s /\
                  d2 division_of t
                  ==> real_ge
                      (root (dimindex (:N))
                      (measure {vector_add x y | x IN s /\ y IN t}))
                      (real_add (root (dimindex (:N)) (measure s))
                      (root (dimindex (:N)) (measure t))))
                 ==> CARD d2 + CARD d1 = n /\
                     ~(t = {}) /\
                     ~(s = {}) /\
                     d2 division_of t /\
                     d1 division_of s
                 ==> real_ge
                     (root (dimindex (:N))
                     (measure {vector_add x y | x IN t /\ y IN s}))
                     (real_add (root (dimindex (:N)) (measure t))
                     (root (dimindex (:N)) (measure s)))) /\
            (!(d1 :(real^N->bool)->bool).
             !d2 s t.
                 ~(2 <= CARD d1) /\ ~(2 <= CARD d2)
                 ==> CARD d1 + CARD d2 = n /\
                     ~(s = {}) /\
                     ~(t = {}) /\
                     d1 division_of s /\
                     d2 division_of t
                 ==> real_ge
                     (root (dimindex (:N))
                     (measure {vector_add x y | x IN s /\ y IN t}))
                     (real_add (root (dimindex (:N)) (measure s))
                     (root (dimindex (:N)) (measure t)))) /\
            (!(d1 :(real^N->bool)->bool).
             !d2 s t.
                 negligible s
                 ==> CARD d1 + CARD d2 = n /\
                     ~(s = {}) /\
                     ~(t = {}) /\
                     d1 division_of s /\
                     d2 division_of t
                 ==> real_ge
                     (root (dimindex (:N))
                     (measure {vector_add x y | x IN s /\ y IN t}))
                     (real_add (root (dimindex (:N)) (measure s))
                     (root (dimindex (:N)) (measure t)))) /\
            (!(d1 :(real^N->bool)->bool).
             !d2 s t.
                 2 <= CARD d1 /\ ~negligible s /\ ~negligible t
                 ==> CARD d1 + CARD d2 = n /\
                     ~(s = {}) /\
                     ~(t = {}) /\
                     d1 division_of s /\
                     d2 division_of t
                 ==> real_ge
                     (root (dimindex (:N))
                     (measure {vector_add x y | x IN s /\ y IN t}))
                     (real_add (root (dimindex (:N)) (measure s))
                     (root (dimindex (:N)) (measure t)))) [922]
              by MIZ3_HOL_BRANCHES [""] 4 (REPEAT CONJ_TAC),16,25,26,112,921;
          qed
            by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC
  (MESON []
     (parse_term
        "(!d d' s s'. P d d' s s' ==> P d' d s' s) /\\\n    (!d d' s s'. ~(2 <= CARD d) /\\ ~(2 <= CARD d') ==> P d d' s s') /\\\n    (!d d' s s'. negligible s ==>  P d d' s s') /\\\n    (!d d' s s'. 2 <= CARD d /\\ ~(negligible s) /\\ ~(negligible s')\n                 ==> P d d' s s')\n    ==> !d d' s s'.  P d d' s s'"))),16,922;
        qed
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [MESON []
     (parse_term
        "(!m. m < n ==> !a b c d. f a b = m /\\ stuff a b c d ==> other a b c d) <=>\n    (!a b c d. f a b:num < n /\\ stuff a b c d ==> other a b c d)")]),15;
        !n (d1 :(real^N->bool)->bool) d2 s t.
            CARD (d1 :(real^N->bool)->bool) + CARD d2 = n /\
            ~(s = {}) /\
            ~(t = {}) /\
            (d1 :(real^N->bool)->bool) division_of s /\
            d2 division_of t
            ==> real_ge
                (root (dimindex (:N))
                (measure {vector_add x y | x IN s /\ y IN t}))
                (real_add (root (dimindex (:N)) (measure s))
                (root (dimindex (:N)) (measure t))) [923]
          by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC num_WF),14;
        CARD d1 + CARD d2 = n /\
        ~(s = {}) /\
        ~(t = {}) /\
        d1 division_of s /\
        d2 division_of t
        ==> real_ge
            (root (dimindex (:N))
            (measure {vector_add x y | x IN s /\ y IN t}))
            (real_add (root (dimindex (:N)) (measure s))
            (root (dimindex (:N)) (measure t))) [924] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY (fun t -> SPEC_TAC (t, t))
  [parse_term "t:real^N->bool";
  parse_term "s:real^N->bool";
  parse_term "d2:(real^N->bool)->bool";
  parse_term "d1:(real^N->bool)->bool";
  parse_term "n:num"]),923;
      qed
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_IMP; GSYM CONJ_ASSOC]),924;
      ~(s = {}) /\ ~(t = {}) /\ d1 division_of s /\ d2 division_of t
      ==> real_ge
          (root (dimindex (:N))
          (measure {vector_add x y | x IN s /\ y IN t}))
          (real_add (root (dimindex (:N)) (measure s))
          (root (dimindex (:N)) (measure t))) [925] by MIZ3_HOL_BRANCHES [] 1 (X_CHOOSE_THEN (parse_term "n:num") MP_TAC
  (ISPEC
     (parse_term
        "CARD(d1:(real^N->bool)->bool) + CARD(d2:(real^N->bool)->bool)")
     (GSYM EXISTS_REFL))),13;
      ~(t = {})
      ==> ~(s = {}) /\ d1 division_of s /\ d2 division_of t
      ==> real_ge
          (root (dimindex (:N))
          (measure {vector_add x y | x IN s /\ y IN t}))
          (real_add (root (dimindex (:N)) (measure s))
          (root (dimindex (:N)) (measure t))) [926] by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC
  [TAUT (parse_term "p ==> q /\\ r ==> s <=> q /\\ p /\\ r ==> s")]),925;
      ~(s = {}) /\ d1 division_of s /\ d2 division_of t
      ==> real_ge
          (root (dimindex (:N))
          (measure {vector_add x y | x IN s /\ y IN t}))
          (real_add (root (dimindex (:N)) (measure s))
          (root (dimindex (:N)) (measure t))) [927]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),12,926;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),12,927;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "t:real^N->bool = {}")),3,11;
  (!(s :real^N->bool).
   !t d d'.
       (s = {}) = t = {} /\ d division_of s /\ d' division_of t
       ==> real_ge
           (root (dimindex (:N))
           (measure {vector_add x y | x IN s /\ y IN t}))
           (real_add (root (dimindex (:N)) (measure s))
           (root (dimindex (:N)) (measure t)))) [928] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "s:real^N->bool";
  parse_term "t:real^N->bool";
  parse_term "d1:(real^N->bool)->bool";
  parse_term "d2:(real^N->bool)->bool"]),2;
  (!(s :real^N->bool).
   !t.
       (s = {}) = t = {} /\
       (?d. d division_of s /\ (?d. d division_of t))
       ==> real_ge
           (root (dimindex (:N))
           (measure {vector_add x y | x IN s /\ y IN t}))
           (real_add (root (dimindex (:N)) (measure s))
           (root (dimindex (:N)) (measure t)))) [929]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM]),928;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LEFT_AND_EXISTS_THM]),929;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now for open sets.                                                        *)
(* ------------------------------------------------------------------------- *)

let BRUNN_MINKOWSKI_OPEN = Miz3_inline.prove
 (`!s t:real^N->bool.
    (s = {} <=> t = {}) /\ bounded s /\ open s /\ bounded t /\ open t
    ==> root (dimindex(:N)) (measure {x + y | x IN s /\ y IN t})
        >= root (dimindex(:N)) (measure s) + root (dimindex(:N)) (measure t)`,
  ("@binding:Examples/brunn_minkowski.ml:973:4:BRUNN_MINKOWSKI_OPEN:0", {miz|!(s:real^N->bool) t. ((s = {} <=> t = {}) /\ bounded s /\ open s /\ bounded t /\ open t
==> root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t}) >=
    root (dimindex (:N)) (measure s) + root (dimindex (:N)) (measure t))
proof
  let s t be real^N->bool;
  cases;
  suppose t = {} [case_hyp];
  qed by ASM_SIMP_TAC
    [SET_RULE `{x + y:real^N | x IN {} /\ y IN {}} = {}`;
    REAL_LE_REFL;
    MEASURE_EMPTY;
    ROOT_0;
    DIMINDEX_NONZERO;
    real_ge;
    REAL_ADD_LID], case_hyp;
  suppose ~(t = {}) [case_hyp2];
    ~(s = {}) /\ bounded s /\ open s /\ bounded t /\ open t
    ==> root (dimindex (:N)) (measure s) + root (dimindex (:N)) (measure t) <=
        root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t}) [sufficient]
    proof
      assume ~(s = {}) /\ bounded s /\ open s /\ bounded t /\ open t [hyp];
      exists f.
          (f --->
           root (dimindex (:N)) (measure s) +
           root (dimindex (:N)) (measure t))
          (atreal (&0) within {e | &0 <= e}) /\
          ~trivial_limit (atreal (&0) within {e | &0 <= e}) /\
          eventually
          (\x.
               f x <=
               root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t}))
          (atreal (&0) within {e | &0 <= e}) [sufficient2]
      proof
        take \e.
            root (dimindex (:N)) (measure s - e) +
            root (dimindex (:N)) (measure t - e);
        ((\e.
              root (dimindex (:N)) (measure s - e) +
              root (dimindex (:N)) (measure t - e)) --->
         root (dimindex (:N)) (measure s) + root (dimindex (:N)) (measure t))
        (atreal (&0) within {e | &0 <= e}) [branch]
        proof
          exists f.
              eventually
              (\x.
                   f x =
                   (\e.
                        root (dimindex (:N)) (measure s - e) +
                        root (dimindex (:N)) (measure t - e))
                   x)
              (atreal (&0) within {e | &0 <= e}) /\
              (f --->
               root (dimindex (:N)) (measure s) +
               root (dimindex (:N)) (measure t))
              (atreal (&0) within {e | &0 <= e}) [sufficient3]
          proof
            take \e.
                (measure s - e) rpow inv (&(dimindex (:N))) +
                (measure t - e) rpow inv (&(dimindex (:N)));
            eventually
            (\x.
                 (measure s - x) rpow inv (&(dimindex (:N))) +
                 (measure t - x) rpow inv (&(dimindex (:N))) =
                 root (dimindex (:N)) (measure s - x) +
                 root (dimindex (:N)) (measure t - x))
            (atreal (&0) within {e | &0 <= e}) /\
            ((\e.
                  (measure s - e) rpow inv (&(dimindex (:N))) +
                  (measure t - e) rpow inv (&(dimindex (:N)))) --->
             root (dimindex (:N)) (measure s) + root (dimindex (:N)) (measure t))
            (atreal (&0) within {e | &0 <= e}) [sufficient4]
            proof
              thus eventually
              (\x.
                   (measure s - x) rpow inv (&(dimindex (:N))) +
                   (measure t - x) rpow inv (&(dimindex (:N))) =
                   root (dimindex (:N)) (measure s - x) +
                   root (dimindex (:N)) (measure t - x))
              (atreal (&0) within {e | &0 <= e})
              proof
                exists d.
                    &0 < d /\
                    (forall x.
                         x IN {e | &0 <= e} /\ &0 < abs (x - &0) /\ abs (x - &0) < d
                         ==> (measure s - x) rpow inv (&(dimindex (:N))) +
                             (measure t - x) rpow inv (&(dimindex (:N))) =
                             root (dimindex (:N)) (measure s - x) +
                             root (dimindex (:N)) (measure t - x)) [sufficient19]
                proof
                  take min (measure s) (measure t);
                  forall x.
                      &0 <= x /\ &0 < abs x /\ abs x < measure s /\ abs x < measure t
                      ==> (measure s - x) rpow inv (&(dimindex (:N))) +
                          (measure t - x) rpow inv (&(dimindex (:N))) =
                          root (dimindex (:N)) (measure s - x) +
                          root (dimindex (:N)) (measure t - x) [sufficient20]
                  proof
                    let x be real;
                    assume &0 <= x /\ &0 < abs x /\ abs x < measure s /\ abs x < measure t [hyp2];
                    (measure s - x) rpow inv (&(dimindex (:N))) =
                    root (dimindex (:N)) (measure s - x) [first]
                    proof
                      ~(dimindex (:N) = 0) /\ (&0 <= measure s - x \/ ODD (dimindex (:N))) [sufficient22] by (REWRITE_TAC [DIMINDEX_NONZERO] THEN ASM_REAL_ARITH_TAC), case_hyp2, hyp, hyp2;
                      root (dimindex (:N)) (measure s - x) =
                      (measure s - x) rpow inv (&(dimindex (:N))) [sufficient21] by MATCH_MP_TAC REAL_ROOT_RPOW, sufficient22;
                    qed by CONV_TAC SYM_CONV, case_hyp2, hyp, hyp2, sufficient21;
                    (measure t - x) rpow inv (&(dimindex (:N))) =
                    root (dimindex (:N)) (measure t - x) [second]
                    proof
                      ~(dimindex (:N) = 0) /\ (&0 <= measure t - x \/ ODD (dimindex (:N))) [sufficient24] by (REWRITE_TAC [DIMINDEX_NONZERO] THEN ASM_REAL_ARITH_TAC), case_hyp2, hyp, hyp2;
                      root (dimindex (:N)) (measure t - x) =
                      (measure t - x) rpow inv (&(dimindex (:N))) [sufficient23] by MATCH_MP_TAC REAL_ROOT_RPOW, sufficient24;
                    qed by CONV_TAC SYM_CONV, case_hyp2, hyp, hyp2, sufficient23;
                  qed by BINOP_TAC, case_hyp2, hyp, hyp2, first, second;
                qed by ASM_SIMP_TAC [REAL_LT_MIN; IN_ELIM_THM; REAL_SUB_RZERO; MEASURE_OPEN_POS_LT], case_hyp2, hyp, sufficient20;
              qed by REWRITE_TAC [EVENTUALLY_WITHINREAL], sufficient19;
              thus ((\e.
                    (measure s - e) rpow inv (&(dimindex (:N))) +
                    (measure t - e) rpow inv (&(dimindex (:N)))) --->
               root (dimindex (:N)) (measure s) + root (dimindex (:N)) (measure t))
              (atreal (&0) within {e | &0 <= e})
              proof
                ((\e. (measure s - e) rpow inv (&(dimindex (:N)))) --->
                 measure s rpow inv (&(dimindex (:N))))
                (atreal (&0) within {e | &0 <= e}) /\
                ((\e. (measure t - e) rpow inv (&(dimindex (:N)))) --->
                 measure t rpow inv (&(dimindex (:N))))
                (atreal (&0) within {e | &0 <= e}) [sufficient6]
                proof
                  thus ((\e. (measure s - e) rpow inv (&(dimindex (:N)))) --->
                   measure s rpow inv (&(dimindex (:N))))
                  (atreal (&0) within {e | &0 <= e})
                  proof
                    measure s - &0 = &0 ==> &0 <= inv (&(dimindex (:N))) [sufficient18] by REWRITE_TAC [REAL_LE_INV_EQ; REAL_POS];
                    (\e. e rpow inv (&(dimindex (:N)))) real_continuous
                    atreal (measure s - &0) within IMAGE (\e. measure s - e) {e | &0 <= e} [sufficient17] by MATCH_MP_TAC REAL_CONTINUOUS_WITHIN_RPOW, sufficient18;
                    (\e. measure s - e) real_continuous atreal (&0) within {e | &0 <= e} /\
                    (\e. e rpow inv (&(dimindex (:N)))) real_continuous
                    atreal ((\e. measure s - e) (&0)) within
                    IMAGE (\e. measure s - e) {e | &0 <= e} [sufficient16] by ASM_SIMP_TAC
                      [REAL_CONTINUOUS_SUB; REAL_CONTINUOUS_WITHIN_ID; REAL_CONTINUOUS_CONST], case_hyp2, hyp, sufficient17;
                    (\e. e rpow inv (&(dimindex (:N)))) o (\e. measure s - e) real_continuous
                    atreal (&0) within {e | &0 <= e} [sufficient15] by MATCH_MP_TAC REAL_CONTINUOUS_WITHINREAL_COMPOSE, sufficient16;
                    (\e. (measure s - e) rpow inv (&(dimindex (:N)))) real_continuous
                    atreal (&0) within {e | &0 <= e} [sufficient14] by REWRITE_TAC
                      [GSYM (REWRITE_CONV [o_DEF] `(\x. x rpow y) o (\e. s - e)`)], sufficient15;
                    ((\e. (measure s - e) rpow inv (&(dimindex (:N)))) --->
                     (measure s - &0) rpow inv (&(dimindex (:N))))
                    (atreal (&0) within {e | &0 <= e}) [sufficient13] by REWRITE_TAC [GSYM REAL_CONTINUOUS_WITHINREAL], sufficient14;
                  qed by GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV)
                    [REAL_ARITH `measure(s:real^N->bool) = measure s - &0`], case_hyp2, hyp, sufficient13;
                  thus ((\e. (measure t - e) rpow inv (&(dimindex (:N)))) --->
                   measure t rpow inv (&(dimindex (:N))))
                  (atreal (&0) within {e | &0 <= e})
                  proof
                    measure t - &0 = &0 ==> &0 <= inv (&(dimindex (:N))) [sufficient12] by REWRITE_TAC [REAL_LE_INV_EQ; REAL_POS];
                    (\e. e rpow inv (&(dimindex (:N)))) real_continuous
                    atreal (measure t - &0) within IMAGE (\e. measure t - e) {e | &0 <= e} [sufficient11] by MATCH_MP_TAC REAL_CONTINUOUS_WITHIN_RPOW, sufficient12;
                    (\e. measure t - e) real_continuous atreal (&0) within {e | &0 <= e} /\
                    (\e. e rpow inv (&(dimindex (:N)))) real_continuous
                    atreal ((\e. measure t - e) (&0)) within
                    IMAGE (\e. measure t - e) {e | &0 <= e} [sufficient10] by ASM_SIMP_TAC
                      [REAL_CONTINUOUS_SUB; REAL_CONTINUOUS_WITHIN_ID; REAL_CONTINUOUS_CONST], case_hyp2, hyp, sufficient11;
                    (\e. e rpow inv (&(dimindex (:N)))) o (\e. measure t - e) real_continuous
                    atreal (&0) within {e | &0 <= e} [sufficient9] by MATCH_MP_TAC REAL_CONTINUOUS_WITHINREAL_COMPOSE, sufficient10;
                    (\e. (measure t - e) rpow inv (&(dimindex (:N)))) real_continuous
                    atreal (&0) within {e | &0 <= e} [sufficient8] by REWRITE_TAC
                      [GSYM (REWRITE_CONV [o_DEF] `(\x. x rpow y) o (\e. s - e)`)], sufficient9;
                    ((\e. (measure t - e) rpow inv (&(dimindex (:N)))) --->
                     (measure t - &0) rpow inv (&(dimindex (:N))))
                    (atreal (&0) within {e | &0 <= e}) [sufficient7] by REWRITE_TAC [GSYM REAL_CONTINUOUS_WITHINREAL], sufficient8;
                  qed by GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV)
                    [REAL_ARITH `measure(s:real^N->bool) = measure s - &0`], case_hyp2, hyp, sufficient7;
                end;
                ((\e.
                      (measure s - e) rpow inv (&(dimindex (:N))) +
                      (measure t - e) rpow inv (&(dimindex (:N)))) --->
                 measure s rpow inv (&(dimindex (:N))) +
                 measure t rpow inv (&(dimindex (:N))))
                (atreal (&0) within {e | &0 <= e}) [sufficient5] by MATCH_MP_TAC REALLIM_ADD, sufficient6;
              qed by ASM_SIMP_TAC
                [REAL_ROOT_RPOW; MEASURE_OPEN_POS_LT; DIMINDEX_NONZERO; REAL_LT_IMP_LE], case_hyp2, hyp, sufficient5;
            end;
          qed by REWRITE_TAC [], sufficient4;
        qed by MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY, sufficient3;
        ~trivial_limit (atreal (&0) within {e | &0 <= e}) [branch2]
        proof
          is_realinterval {e | &0 <= e} /\ &0 IN {e | &0 <= e} [first2] by (REWRITE_TAC [is_realinterval; IN_ELIM_THM] THEN REAL_ARITH_TAC), case_hyp2, hyp;
          (trivial_limit (atreal (&0) within {e | &0 <= e}) <=>
           {e | &0 <= e} = {&0})
          ==> ~trivial_limit (atreal (&0) within {e | &0 <= e}) [second2]
          proof
            (&1 IN {e | &0 <= e} <=> &1 = &0) ==> false [sufficient28] by (REWRITE_TAC [IN_ELIM_THM] THEN REAL_ARITH_TAC), case_hyp2, hyp;
            ~(forall x. x IN {e | &0 <= e} <=> x = &0) [sufficient27] by DISCH_THEN ((o) MP_TAC (SPEC `&1`)), case_hyp2, hyp, sufficient28;
            ~({e | &0 <= e} = {&0}) [sufficient26] by REWRITE_TAC [EXTENSION; IN_SING], sufficient27;
          qed by DISCH_THEN SUBST1_TAC, case_hyp2, hyp, sufficient26;
          (is_realinterval {e | &0 <= e} /\ &0 IN {e | &0 <= e}
           ==> (trivial_limit (atreal (&0) within {e | &0 <= e}) <=>
                {e | &0 <= e} = {&0}))
          ==> ~trivial_limit (atreal (&0) within {e | &0 <= e}) [sufficient25] by ANTS_TAC, case_hyp2, hyp, first2, second2;
        qed by W
          ((o)
             ((o)
                ((o) MP_TAC
                   (PART_MATCH ((o) lhand rand) TRIVIAL_LIMIT_WITHIN_REALINTERVAL))
                rand) snd), case_hyp2, hyp, sufficient25;
        eventually
        (\x.
             (\e.
                  root (dimindex (:N)) (measure s - e) +
                  root (dimindex (:N)) (measure t - e))
             x <=
             root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t}))
        (atreal (&0) within {e | &0 <= e}) [branch3]
        proof
          exists d.
              &0 < d /\
              (forall x.
                   x IN {e | &0 <= e} /\ &0 < abs (x - &0) /\ abs (x - &0) < d
                   ==> root (dimindex (:N)) (measure s - x) +
                       root (dimindex (:N)) (measure t - x) <=
                       root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t})) [sufficient29]
          proof
            take min (measure s) (measure t);
            now [sufficient31]
              let e be real;
              thus &0 <= e /\ &0 < abs e /\ abs e < measure s /\ abs e < measure t
              ==> root (dimindex (:N)) (measure s - e) +
                  root (dimindex (:N)) (measure t - e) <=
                  root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t})
              proof
                &0 <= e /\
                &0 < (if &0 <= e then e else --e) /\
                (if &0 <= e then e else --e) < measure s /\
                (if &0 <= e then e else --e) < measure t
                ==> root (dimindex (:N)) (measure s - e) +
                    root (dimindex (:N)) (measure t - e) <=
                    root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t}) [sufficient32]
                proof
                  cases;
                  suppose &0 <= e [case_hyp3];
                    &0 < e /\ e < measure s /\ e < measure t
                    ==> root (dimindex (:N)) (measure s - e) +
                        root (dimindex (:N)) (measure t - e) <=
                        root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t}) [sufficient33]
                    proof
                      assume &0 < e /\ e < measure s /\ e < measure t [hyp3];
                      now [sufficient36]
                        let D be (real^N->bool)->bool;
                        assume D division_of UNIONS D [hyp4];
                        assume UNIONS D SUBSET s [hyp5];
                        assume measure s - e < measure (UNIONS D) [hyp6];
                        thus (exists D.
                             D division_of UNIONS D /\
                             UNIONS D SUBSET t /\
                             measure t - e < measure (UNIONS D))
                        ==> root (dimindex (:N)) (measure s - e) +
                            root (dimindex (:N)) (measure t - e) <=
                            root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t})
                        proof
                          now [sufficient37]
                            let E be (real^N->bool)->bool;
                            assume E division_of UNIONS E [hyp7];
                            assume UNIONS E SUBSET t [hyp8];
                            assume measure t - e < measure (UNIONS E) [hyp9];
                            thus root (dimindex (:N)) (measure s - e) +
                            root (dimindex (:N)) (measure t - e) <=
                            root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t})
                            proof
                              (UNIONS D = {} <=> UNIONS E = {}) /\
                              (exists d. d division_of UNIONS D) /\
                              (exists d. d division_of UNIONS E) [first3] by ASM_MESON_TAC
                                [MEASURE_EMPTY; REAL_ARITH `e < s ==> ~(s - e < &0)`], case_hyp2, hyp, case_hyp3, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9;
                              root (dimindex (:N)) (measure {x + y | x IN UNIONS D /\ y IN UNIONS E}) >=
                              root (dimindex (:N)) (measure (UNIONS D)) +
                              root (dimindex (:N)) (measure (UNIONS E))
                              ==> root (dimindex (:N)) (measure s - e) +
                                  root (dimindex (:N)) (measure t - e) <=
                                  root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t}) [second3]
                              proof
                                root (dimindex (:N)) (measure s - e) <=
                                root (dimindex (:N)) (measure (UNIONS D)) [branch4]
                                proof
                                  measure s - e <= measure (UNIONS D) [sufficient40] by ASM_SIMP_TAC [DIMINDEX_NONZERO; REAL_SUB_LE; REAL_LT_IMP_LE], case_hyp2, hyp, case_hyp3, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9;
                                qed by MATCH_MP_TAC ROOT_MONO_LE, sufficient40;
                                root (dimindex (:N)) (measure t - e) <=
                                root (dimindex (:N)) (measure (UNIONS E)) [branch5]
                                proof
                                  measure t - e <= measure (UNIONS E) [sufficient41] by ASM_SIMP_TAC [DIMINDEX_NONZERO; REAL_SUB_LE; REAL_LT_IMP_LE], case_hyp2, hyp, case_hyp3, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9;
                                qed by MATCH_MP_TAC ROOT_MONO_LE, sufficient41;
                                root (dimindex (:N)) (measure {x + y | x IN UNIONS D /\ y IN UNIONS E}) <=
                                root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t}) [branch6]
                                proof
                                  measurable {x + y | x IN UNIONS D /\ y IN UNIONS E} [fact]
                                  proof
                                    compact (UNIONS D) /\ compact (UNIONS E) [sufficient47] by ASM_MESON_TAC [ELEMENTARY_COMPACT], case_hyp2, hyp, case_hyp3, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9;
                                    compact {x + y | x IN UNIONS D /\ y IN UNIONS E} [sufficient46] by MATCH_MP_TAC COMPACT_SUMS, sufficient47;
                                  qed by MATCH_MP_TAC MEASURABLE_COMPACT, sufficient46;
                                  measurable {x + y | x IN s /\ y IN t} /\
                                  {x + y | x IN UNIONS D /\ y IN UNIONS E} SUBSET
                                  {x + y | x IN s /\ y IN t} [sufficient44]
                                  proof
                                    thus measurable {x + y | x IN s /\ y IN t}
                                    proof
                                      bounded {x + y | x IN s /\ y IN t} /\ open {x + y | x IN s /\ y IN t} [sufficient45] by ASM_SIMP_TAC [BOUNDED_SUMS; OPEN_SUMS], case_hyp2, hyp, case_hyp3, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fact;
                                    qed by MATCH_MP_TAC MEASURABLE_OPEN, sufficient45;
                                    thus {x + y | x IN UNIONS D /\ y IN UNIONS E} SUBSET
                                    {x + y | x IN s /\ y IN t} by ASM SET_TAC [], case_hyp2, hyp, case_hyp3, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fact;
                                  end;
                                  measurable {x + y | x IN UNIONS D /\ y IN UNIONS E} /\
                                  measurable {x + y | x IN s /\ y IN t} /\
                                  {x + y | x IN UNIONS D /\ y IN UNIONS E} SUBSET
                                  {x + y | x IN s /\ y IN t} [sufficient43] by ASM_REWRITE_TAC [], case_hyp2, hyp, case_hyp3, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, fact, sufficient44;
                                  measure {x + y | x IN UNIONS D /\ y IN UNIONS E} <=
                                  measure {x + y | x IN s /\ y IN t} [sufficient42] by MATCH_MP_TAC MEASURE_SUBSET, sufficient43;
                                qed by MATCH_MP_TAC ROOT_MONO_LE, sufficient42;
                                root (dimindex (:N)) (measure s - e) <=
                                root (dimindex (:N)) (measure (UNIONS D)) /\
                                root (dimindex (:N)) (measure t - e) <=
                                root (dimindex (:N)) (measure (UNIONS E)) /\
                                root (dimindex (:N)) (measure {x + y | x IN UNIONS D /\ y IN UNIONS E}) <=
                                root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t}) [sufficient39] by REPEAT CONJ_TAC, case_hyp2, hyp, case_hyp3, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, branch4, branch5, branch6;
                              qed by MATCH_MP_TAC
                                (REAL_ARITH
                                   `s1 <= r1 /\ s2 <= r2 /\ rs <= s
                                    ==> rs >= r1 + r2 ==> s1 + s2 <= s`), sufficient39;
                              ((UNIONS D = {} <=> UNIONS E = {}) /\
                               (exists d. d division_of UNIONS D) /\
                               (exists d. d division_of UNIONS E)
                               ==> root (dimindex (:N))
                                   (measure {x + y | x IN UNIONS D /\ y IN UNIONS E}) >=
                                   root (dimindex (:N)) (measure (UNIONS D)) +
                                   root (dimindex (:N)) (measure (UNIONS E)))
                              ==> root (dimindex (:N)) (measure s - e) +
                                  root (dimindex (:N)) (measure t - e) <=
                                  root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t}) [sufficient38] by ANTS_TAC, case_hyp2, hyp, case_hyp3, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, first3, second3;
                            qed by MP_TAC
                              (ISPECL
                                 [`UNIONS D:real^N->bool`; `UNIONS E:real^N->bool`]
                                 BRUNN_MINKOWSKI_ELEMENTARY), case_hyp2, hyp, case_hyp3, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8, hyp9, sufficient38;
                          end;
                        qed by DISCH_THEN
                          (X_CHOOSE_THEN `E:(real^N->bool)->bool` STRIP_ASSUME_TAC), case_hyp2, hyp, case_hyp3, hyp3, hyp4, hyp5, hyp6, sufficient37;
                      end;
                      (exists D.
                           D division_of UNIONS D /\
                           UNIONS D SUBSET s /\
                           measure s - e < measure (UNIONS D))
                      ==> (exists D.
                               D division_of UNIONS D /\
                               UNIONS D SUBSET t /\
                               measure t - e < measure (UNIONS D))
                      ==> root (dimindex (:N)) (measure s - e) +
                          root (dimindex (:N)) (measure t - e) <=
                          root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t}) [sufficient35] by DISCH_THEN
                        (X_CHOOSE_THEN `D:(real^N->bool)->bool` STRIP_ASSUME_TAC), case_hyp2, hyp, case_hyp3, hyp3, sufficient36;
                      (open s /\ measurable s /\ &0 < e
                       ==> (exists D.
                                D division_of UNIONS D /\
                                UNIONS D SUBSET s /\
                                measure s < measure (UNIONS D) + e))
                      ==> (open t /\ measurable t /\ &0 < e
                           ==> (exists D.
                                    D division_of UNIONS D /\
                                    UNIONS D SUBSET t /\
                                    measure t < measure (UNIONS D) + e))
                      ==> root (dimindex (:N)) (measure s - e) +
                          root (dimindex (:N)) (measure t - e) <=
                          root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t}) [sufficient34] by ASM_SIMP_TAC [MEASURABLE_OPEN; GSYM REAL_LT_SUB_RADD], case_hyp2, hyp, case_hyp3, hyp3, sufficient35;
                    qed by MAP_EVERY (fun l -> MP_TAC (ISPECL l OPEN_MEASURABLE_INNER_DIVISION))
                      [[`t:real^N->bool`; `e:real`];
                      [`s:real^N->bool`; `e:real`]], case_hyp2, hyp, case_hyp3, hyp3, sufficient34;
                  qed by ASM_REWRITE_TAC [], case_hyp2, hyp, case_hyp3, sufficient33;
                  suppose ~(&0 <= e) [case_hyp4];
                  qed by ASM_REWRITE_TAC [], case_hyp2, hyp, case_hyp4;
                end;
              qed by REWRITE_TAC [real_abs], sufficient32;
            end;
            forall x.
                &0 <= x /\ &0 < abs x /\ abs x < measure s /\ abs x < measure t
                ==> root (dimindex (:N)) (measure s - x) +
                    root (dimindex (:N)) (measure t - x) <=
                    root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t}) [sufficient30] by X_GEN_TAC `e:real`, case_hyp2, hyp, sufficient31;
          qed by ASM_SIMP_TAC [REAL_LT_MIN; IN_ELIM_THM; REAL_SUB_RZERO; MEASURE_OPEN_POS_LT], case_hyp2, hyp, sufficient30;
        qed by REWRITE_TAC [EVENTUALLY_WITHINREAL], sufficient29;
      qed by REPEAT CONJ_TAC, case_hyp2, hyp, branch, branch2, branch3;
    qed by MATCH_MP_TAC
      (ISPEC `atreal(&0) within {e | &0 <= e}` REALLIM_UBOUND), sufficient2;
  qed by ASM_SIMP_TAC
    [SET_RULE `{x + y:real^N | x IN {} /\ y IN {}} = {}`;
    REAL_LE_REFL;
    MEASURE_EMPTY;
    ROOT_0;
    DIMINDEX_NONZERO;
    real_ge;
    REAL_ADD_LID], case_hyp2, sufficient;
end;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now for convex sets.                                                      *)
(* ------------------------------------------------------------------------- *)

let BRUNN_MINKOWSKI_CONVEX = Miz3_inline.prove
 (`!s t:real^N->bool.
    (s = {} <=> t = {}) /\ bounded s /\ convex s /\ bounded t /\ convex t
    ==> root (dimindex(:N)) (measure {x + y | x IN s /\ y IN t})
        >= root (dimindex(:N)) (measure s) + root (dimindex(:N)) (measure t)`,
  ("@binding:Examples/brunn_minkowski.ml:1054:4:BRUNN_MINKOWSKI_CONVEX:0", {miz|!(s:real^N->bool) t. ((s = {} <=> t = {}) /\ bounded s /\ convex s /\ bounded t /\ convex t
==> root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t}) >=
    root (dimindex (:N)) (measure s) + root (dimindex (:N)) (measure t))
proof
  let s t be real^N->bool;
  cases;
  suppose t = {} [case_hyp];
  qed by ASM_SIMP_TAC [BRUNN_MINKOWSKI_OPEN; OPEN_EMPTY], case_hyp;
  suppose ~(t = {}) [case_hyp2];
    ~(s = {}) /\ bounded s /\ convex s /\ bounded t /\ convex t
    ==> root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t}) >=
        root (dimindex (:N)) (measure s) + root (dimindex (:N)) (measure t) [sufficient]
    proof
      assume ~(s = {}) /\ bounded s /\ convex s /\ bounded t /\ convex t [hyp];
      root (dimindex (:N)) (measure (interior s)) +
      root (dimindex (:N)) (measure (interior t)) <=
      root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t}) [sufficient2]
      proof
        cases;
        suppose interior s = {} [case_hyp3];
          exists a. a IN s [first] by ASM SET_TAC [], case_hyp2, hyp, case_hyp3;
          now [second]
            let a be real^N;
            assume a IN s [hyp2];
            thus measure (interior t) <= measure {x + y | x IN s /\ y IN t}
            proof
              exists y.
                  measure (interior t) <= y /\
                  y <= measure {x + y | x IN s /\ y IN t} [sufficient5]
              proof
                take measure (IMAGE (\x. a + x) t);
                thus measure (interior t) <= measure (IMAGE (\x. a + x) t) by ASM_SIMP_TAC
                  [MEASURE_TRANSLATION;
                  MEASURE_INTERIOR;
                  NEGLIGIBLE_CONVEX_FRONTIER;
                  REAL_LE_REFL], case_hyp2, hyp, case_hyp3, hyp2;
                thus measure (IMAGE (\x. a + x) t) <= measure {x + y | x IN s /\ y IN t}
                proof
                  measurable (IMAGE (\x. a + x) t) /\
                  measurable {x + y | x IN s /\ y IN t} /\
                  IMAGE (\x. a + x) t SUBSET {x + y | x IN s /\ y IN t} [sufficient6] by (ASM_SIMP_TAC
                    [MEASURABLE_TRANSLATION_EQ; MEASURABLE_CONVEX; CONVEX_SUMS; BOUNDED_SUMS] THEN ASM SET_TAC []), case_hyp2, hyp, case_hyp3, hyp2;
                qed by MATCH_MP_TAC MEASURE_SUBSET, sufficient6;
              end;
            qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient5;
          end;
          measure (interior t) <= measure {x + y | x IN s /\ y IN t} [sufficient4] by SUBGOAL_THEN `?a:real^N. a IN s` STRIP_ASSUME_TAC, case_hyp2, hyp, case_hyp3, first, second;
          root (dimindex (:N)) (measure (interior t)) <=
          root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t}) [sufficient3] by MATCH_MP_TAC ROOT_MONO_LE, sufficient4;
        qed by ASM_SIMP_TAC [MEASURE_EMPTY; ROOT_0; DIMINDEX_NONZERO; REAL_ADD_LID], case_hyp2, hyp, case_hyp3, sufficient3;
        suppose ~(interior s = {}) [case_hyp4];
          cases;
          suppose interior t = {} [case_hyp5];
            exists a. a IN t [first2] by ASM SET_TAC [], case_hyp2, hyp, case_hyp4, case_hyp5;
            now [second2]
              let a be real^N;
              assume a IN t [hyp3];
              thus measure (interior s) <= measure {x + y | x IN s /\ y IN t}
              proof
                exists y.
                    measure (interior s) <= y /\
                    y <= measure {x + y | x IN s /\ y IN t} [sufficient9]
                proof
                  take measure (IMAGE (\x. a + x) s);
                  thus measure (interior s) <= measure (IMAGE (\x. a + x) s) by ASM_SIMP_TAC
                    [MEASURE_TRANSLATION;
                    MEASURE_INTERIOR;
                    NEGLIGIBLE_CONVEX_FRONTIER;
                    REAL_LE_REFL], case_hyp2, hyp, case_hyp4, case_hyp5, hyp3;
                  thus measure (IMAGE (\x. a + x) s) <= measure {x + y | x IN s /\ y IN t}
                  proof
                    IMAGE (\x. a + x) s SUBSET {x + y | x IN s /\ y IN t} [sufficient11] by (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [VECTOR_ADD_SYM] THEN ASM SET_TAC []), case_hyp2, hyp, case_hyp4, case_hyp5, hyp3;
                    measurable (IMAGE (\x. a + x) s) /\
                    measurable {x + y | x IN s /\ y IN t} /\
                    IMAGE (\x. a + x) s SUBSET {x + y | x IN s /\ y IN t} [sufficient10] by ASM_SIMP_TAC
                      [MEASURABLE_TRANSLATION_EQ; MEASURABLE_CONVEX; CONVEX_SUMS; BOUNDED_SUMS], case_hyp2, hyp, case_hyp4, case_hyp5, hyp3, sufficient11;
                  qed by MATCH_MP_TAC MEASURE_SUBSET, sufficient10;
                end;
              qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient9;
            end;
            measure (interior s) <= measure {x + y | x IN s /\ y IN t} [sufficient8] by SUBGOAL_THEN `?a:real^N. a IN t` STRIP_ASSUME_TAC, case_hyp2, hyp, case_hyp4, case_hyp5, first2, second2;
            root (dimindex (:N)) (measure (interior s)) <=
            root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t}) [sufficient7] by MATCH_MP_TAC ROOT_MONO_LE, sufficient8;
          qed by ASM_SIMP_TAC [MEASURE_EMPTY; ROOT_0; DIMINDEX_NONZERO; REAL_ADD_RID], case_hyp2, hyp, case_hyp4, case_hyp5, sufficient7;
          suppose ~(interior t = {}) [case_hyp6];
            exists y.
                root (dimindex (:N)) (measure (interior s)) +
                root (dimindex (:N)) (measure (interior t)) <=
                y /\
                y <= root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t}) [sufficient12]
            proof
              take root (dimindex (:N))
              (measure {x + y | x IN interior s /\ y IN interior t});
              interior s SUBSET s /\ interior t SUBSET t [sufficient18] by REWRITE_TAC [INTERIOR_SUBSET];
              {x + y | x IN interior s /\ y IN interior t} SUBSET
              {x + y | x IN s /\ y IN t} [sufficient17] by MATCH_MP_TAC
                (SET_RULE
                   `s' SUBSET s /\ t' SUBSET t
                  ==> {x + y:real^N | x IN s' /\ y IN t'} SUBSET
                      {x + y | x IN s /\ y IN t}`), sufficient18;
              measurable {x + y | x IN interior s /\ y IN interior t} /\
              measurable {x + y | x IN s /\ y IN t} /\
              {x + y | x IN interior s /\ y IN interior t} SUBSET
              {x + y | x IN s /\ y IN t} [sufficient16] by ASM_SIMP_TAC
                [DIMINDEX_NONZERO;
                MEASURE_POS_LE;
                BOUNDED_SUMS;
                MEASURABLE_CONVEX;
                BOUNDED_INTERIOR;
                CONVEX_SUMS;
                CONVEX_INTERIOR], case_hyp2, hyp, case_hyp4, case_hyp6, sufficient17;
              measure {x + y | x IN interior s /\ y IN interior t} <=
              measure {x + y | x IN s /\ y IN t} [sufficient15] by MATCH_MP_TAC MEASURE_SUBSET, sufficient16;
              root (dimindex (:N))
              (measure {x + y | x IN interior s /\ y IN interior t}) <=
              root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t}) [sufficient14] by MATCH_MP_TAC ROOT_MONO_LE, sufficient15;
              root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t}) >=
              root (dimindex (:N))
              (measure {x + y | x IN interior s /\ y IN interior t}) [sufficient13] by REWRITE_TAC [real_ge], sufficient14;
            qed by ASM_SIMP_TAC
              [GSYM real_ge; BRUNN_MINKOWSKI_OPEN; BOUNDED_INTERIOR; OPEN_INTERIOR], case_hyp2, hyp, case_hyp4, case_hyp6, sufficient13;
          qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient12;
        end;
      end;
    qed by ASM_SIMP_TAC [GSYM MEASURE_INTERIOR; NEGLIGIBLE_CONVEX_FRONTIER; real_ge], case_hyp2, hyp, sufficient2;
  qed by ASM_SIMP_TAC [BRUNN_MINKOWSKI_OPEN; OPEN_EMPTY], case_hyp2, sufficient;
end;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now for compact sets.                                                     *)
(* ------------------------------------------------------------------------- *)

let INTERS_SUMS_CLOSED_BALL_SEQUENTIAL = Miz3_inline.prove
 (`!s:real^N->bool.
        closed s
        ==> INTERS {{x + d | x IN s /\ d IN ball(vec 0,inv(&n + &1))} |
                    n IN (:num)} = s`,
  ("@binding:Examples/brunn_minkowski.ml:1112:4:INTERS_SUMS_CLOSED_BALL_SEQUENTIAL:0", {miz|!(s:real^N->bool).
    (closed:(real^N->bool)->bool) (s:real^N->bool)
    ==> (INTERS:((real^N->bool)->bool)->real^N->bool)
        {{(vector_add:real^N->real^N->real^N) (x:real^N) (d:real^N) | 
        (x:real^N) IN (s:real^N->bool) /\
        (d:real^N) IN
        (ball:real^N#real->real^N->bool)
        ((vec:num->real^N) 0,
         (real_inv:real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
         ((real_of_num:num->real)1)))} | (n:num) IN (:num)} =
        (s:real^N->bool) [1]
proof
  let s be real^N->bool;
  assume (closed:(real^N->bool)->bool) (s:real^N->bool) [2];
  !(x:real^N).
      (!(n:num).
           ?(x':real^N) (d:real^N).
               ((x':real^N) IN (s:real^N->bool) /\
                (d:real^N) IN
                (ball:real^N#real->real^N->bool)
                ((vec:num->real^N) 0,
                 (real_inv:real->real)
                 ((real_add:real->real->real)
                  ((real_of_num:num->real)(n:num))
                 ((real_of_num:num->real)1)))) /\
               (x:real^N) =
               (vector_add:real^N->real^N->real^N) (x':real^N)
               (d:real^N)) =
      ((x:real^N) IN (s:real^N->bool)) [3]
  proof
    let x be real^N;
    (x:real^N) IN (s:real^N->bool)
    ==> (!(n:num).
    ?(x':real^N) (d:real^N).
       ((x':real^N) IN (s:real^N->bool) /\
        (d:real^N) IN
        (ball:real^N#real->real^N->bool)
        ((vec:num->real^N) 0,
         (real_inv:real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
         ((real_of_num:num->real)1)))) /\
       (x:real^N) =
       (vector_add:real^N->real^N->real^N) (x':real^N) (d:real^N))
    ==> (x:real^N) IN (s:real^N->bool) [4]
    proof
      assume (x:real^N) IN (s:real^N->bool) [5];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),2,5;
    ~((x:real^N) IN (s:real^N->bool))
    ==> (!(n:num).
    ?(x':real^N) (d:real^N).
       ((x':real^N) IN (s:real^N->bool) /\
        (d:real^N) IN
        (ball:real^N#real->real^N->bool)
        ((vec:num->real^N) 0,
         (real_inv:real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
         ((real_of_num:num->real)1)))) /\
       (x:real^N) =
       (vector_add:real^N->real^N->real^N) (x':real^N) (d:real^N))
    ==> (x:real^N) IN (s:real^N->bool) [6]
    proof
      assume ~((x:real^N) IN (s:real^N->bool)) [7];
      !(d:real).
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (d:real) /\
          (!(x':real^N).
               (x':real^N) IN (s:real^N->bool)
               ==> (real_le:real->real->bool) (d:real)
                   ((distance:real^N#real^N->real)
                   ((x:real^N),(x':real^N))))
          ==> ~(!(n:num).
                    ?(x':real^N) (d:real^N).
                        ((x':real^N) IN (s:real^N->bool) /\
                         (d:real^N) IN
                         (ball:real^N#real->real^N->bool)
                         ((vec:num->real^N) 0,
                          (real_inv:real->real)
                          ((real_add:real->real->real)
                           ((real_of_num:num->real)(n:num))
                          ((real_of_num:num->real)1)))) /\
                        (x:real^N) =
                        (vector_add:real^N->real^N->real^N) (x':real^N)
                        (d:real^N)) [8]
      proof
        let d be real;
        (!(x':real^N).
             (x':real^N) IN (s:real^N->bool)
             ==> (real_le:real->real->bool) (d:real)
                 ((distance:real^N#real^N->real)
                 ((x:real^N),(x':real^N))))
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (d:real)
        ==> ~(!(n:num).
                  ?(x':real^N) (d:real^N).
                      ((x':real^N) IN (s:real^N->bool) /\
                       (d:real^N) IN
                       (ball:real^N#real->real^N->bool)
                       ((vec:num->real^N) 0,
                        (real_inv:real->real)
                        ((real_add:real->real->real)
                         ((real_of_num:num->real)(n:num))
                        ((real_of_num:num->real)1)))) /\
                      (x:real^N) =
                      (vector_add:real^N->real^N->real^N) (x':real^N)
                      (d:real^N)) [9]
        proof
          assume !(x':real^N).
                     (x':real^N) IN (s:real^N->bool)
                     ==> (real_le:real->real->bool) (d:real)
                         ((distance:real^N#real^N->real)
                         ((x:real^N),(x':real^N))) [10];
          !(n:num).
              (real_lt:real->real->bool)
              ((real_inv:real->real) ((real_of_num:num->real)(n:num)))
              (d:real)
              ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_inv:real->real)
                  ((real_of_num:num->real)(n:num)))
              ==> ~((n:num) = 0)
              ==> ~(!(n:num).
                        ?(x':real^N) (d:real^N).
                            ((x':real^N) IN (s:real^N->bool) /\
                             (d:real^N) IN
                             (ball:real^N#real->real^N->bool)
                             ((vec:num->real^N) 0,
                              (real_inv:real->real)
                              ((real_add:real->real->real)
                               ((real_of_num:num->real)(n:num))
                              ((real_of_num:num->real)1)))) /\
                            (x:real^N) =
                            (vector_add:real^N->real^N->real^N)
                            (x':real^N)
                            (d:real^N)) [11]
          proof
            let n be num;
            assume (real_lt:real->real->bool)
                   ((real_inv:real->real)
                   ((real_of_num:num->real)(n:num)))
                   (d:real) [12];
            assume (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((real_inv:real->real)
                   ((real_of_num:num->real)(n:num))) [13];
            assume ~((n:num) = 0) [14];
            !(y:real^N) (e:real^N).
                ~(((y:real^N) IN (s:real^N->bool) /\
                   (e:real^N) IN
                   (ball:real^N#real->real^N->bool)
                   ((vec:num->real^N) 0,
                    (real_inv:real->real)
                    ((real_add:real->real->real)
                     ((real_of_num:num->real)(n:num))
                    ((real_of_num:num->real)1)))) /\
                  (x:real^N) =
                  (vector_add:real^N->real^N->real^N) (y:real^N)
                  (e:real^N)) [15]
            proof
              let y e be real^N;
              (x:real^N) =
              (vector_add:real^N->real^N->real^N) (y:real^N) (e:real^N)
              ==> (real_lt:real->real->bool)
                  ((vector_norm:real^N->real) (e:real^N))
                  ((real_inv:real->real)
                  ((real_add:real->real->real)
                   ((real_of_num:num->real)(n:num))
                  ((real_of_num:num->real)1)))
              ==> (y:real^N) IN (s:real^N->bool)
              ==> (F:bool) [16]
              proof
                assume (x:real^N) =
                       (vector_add:real^N->real^N->real^N) (y:real^N)
                       (e:real^N) [17];
                assume (real_lt:real->real->bool)
                       ((vector_norm:real^N->real) (e:real^N))
                       ((real_inv:real->real)
                       ((real_add:real->real->real)
                        ((real_of_num:num->real)(n:num))
                       ((real_of_num:num->real)1))) [18];
                assume (y:real^N) IN (s:real^N->bool) [19];
                (real_lt:real->real->bool)
                ((vector_norm:real^N->real) (e:real^N))
                ((real_inv:real->real)
                ((real_add:real->real->real)
                 ((real_of_num:num->real)(n:num))
                ((real_of_num:num->real)1)))
                ==> (y:real^N) IN (s:real^N->bool)
                ==> (real_lt:real->real->bool)
                    ((real_inv:real->real)
                    ((real_of_num:num->real)(n:num)))
                    (d:real)
                ==> (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_inv:real->real)
                    ((real_of_num:num->real)(n:num)))
                ==> ~((n:num) = 0)
                ==> (!(x':real^N).
                         (x':real^N) IN (s:real^N->bool)
                         ==> (real_le:real->real->bool) (d:real)
                             ((distance:real^N#real^N->real)
                             ((vector_add:real^N->real^N->real^N)
                              (y:real^N)
                              (e:real^N),
                              (x':real^N))))
                ==> ~((vector_add:real^N->real^N->real^N) (y:real^N)
                      (e:real^N) IN
                      (s:real^N->bool))
                ==> (F:bool) [20]
                proof
                  assume (real_lt:real->real->bool)
                         ((vector_norm:real^N->real) (e:real^N))
                         ((real_inv:real->real)
                         ((real_add:real->real->real)
                          ((real_of_num:num->real)(n:num))
                         ((real_of_num:num->real)1))) [21];
                  assume (y:real^N) IN (s:real^N->bool) [22];
                  assume (real_lt:real->real->bool)
                         ((real_inv:real->real)
                         ((real_of_num:num->real)(n:num)))
                         (d:real) [23];
                  assume (real_lt:real->real->bool)
                         ((real_of_num:num->real)0)
                         ((real_inv:real->real)
                         ((real_of_num:num->real)(n:num))) [24];
                  assume ~((n:num) = 0) [25];
                  assume !(x':real^N).
                             (x':real^N) IN (s:real^N->bool)
                             ==> (real_le:real->real->bool) (d:real)
                                 ((distance:real^N#real^N->real)
                                 ((vector_add:real^N->real^N->real^N)
                                  (y:real^N)
                                  (e:real^N),
                                  (x':real^N))) [26];
                  assume ~((vector_add:real^N->real^N->real^N)
                           (y:real^N)
                           (e:real^N) IN
                           (s:real^N->bool)) [27];
                  0 < (n:num) /\ (n:num) <= (n:num) + 1 [28]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),2,27,25,24,23,22,21;
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_of_num:num->real)(n:num)) /\
                  (real_le:real->real->bool)
                  ((real_of_num:num->real)(n:num))
                  ((real_add:real->real->real)
                   ((real_of_num:num->real)(n:num))
                  ((real_of_num:num->real)1)) [29]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_ADD; REAL_OF_NUM_LE; REAL_OF_NUM_LT]),2,27,25,24,23,22,21,28;
                  (real_le:real->real->bool)
                  ((real_inv:real->real)
                  ((real_add:real->real->real)
                   ((real_of_num:num->real)(n:num))
                  ((real_of_num:num->real)1)))
                  ((real_inv:real->real)
                  ((real_of_num:num->real)(n:num))) [30]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_INV2),2,27,25,24,23,22,21,29;
                  (real_le:real->real->bool)
                  ((real_inv:real->real)
                  ((real_add:real->real->real)
                   ((real_of_num:num->real)(n:num))
                  ((real_of_num:num->real)1)))
                  ((real_inv:real->real)
                  ((real_of_num:num->real)(n:num)))
                  ==> ~(real_le:real->real->bool) (d:real)
                       ((vector_norm:real^N->real) (e:real^N)) [31]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),2,27,25,24,23,22,21;
                  ~(real_le:real->real->bool) (d:real)
                   ((vector_norm:real^N->real) (e:real^N)) [32]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "inv(&n + &1) <= inv(&n)") MP_TAC),2,27,25,24,23,22,21,30,31;
                  ((y:real^N) IN (s:real^N->bool)
                   ==> (real_le:real->real->bool) (d:real)
                       ((distance:real^N#real^N->real)
                       ((vector_add:real^N->real^N->real^N) (y:real^N)
                        (e:real^N),
                        (y:real^N))))
                  ==> (F:bool) [33]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [NORM_ARITH (parse_term "dist(y + e:real^N,y) = norm e")]),2,27,25,24,23,22,21,32;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "y:real^N")))),2,27,26,25,24,23,22,21,33;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM SUBST_ALL_TAC),2,7,10,14,13,12,19,18,17,20;
              ~(((y:real^N) IN (s:real^N->bool) /\
                 (real_lt:real->real->bool)
                 ((vector_norm:real^N->real) (e:real^N))
                 ((real_inv:real->real)
                 ((real_add:real->real->real)
                  ((real_of_num:num->real)(n:num))
                 ((real_of_num:num->real)1)))) /\
                (x:real^N) =
                (vector_add:real^N->real^N->real^N) (y:real^N)
                (e:real^N)) [34]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),2,7,10,14,13,12,16;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_BALL_0]),2,7,10,14,13,12,34;
            !(x':real^N) (d:real^N).
                ~(((x':real^N) IN (s:real^N->bool) /\
                   (d:real^N) IN
                   (ball:real^N#real->real^N->bool)
                   ((vec:num->real^N) 0,
                    (real_inv:real->real)
                    ((real_add:real->real->real)
                     ((real_of_num:num->real)(n:num))
                    ((real_of_num:num->real)1)))) /\
                  (x:real^N) =
                  (vector_add:real^N->real^N->real^N) (x':real^N)
                  (d:real^N)) [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "y:real^N"; parse_term "e:real^N"]),2,7,10,14,13,12,15;
            (?(x':real^N) (d:real^N).
                 ((x':real^N) IN (s:real^N->bool) /\
                  (d:real^N) IN
                  (ball:real^N#real->real^N->bool)
                  ((vec:num->real^N) 0,
                   (real_inv:real->real)
                   ((real_add:real->real->real)
                    ((real_of_num:num->real)(n:num))
                   ((real_of_num:num->real)1)))) /\
                 (x:real^N) =
                 (vector_add:real^N->real^N->real^N) (x':real^N)
                 (d:real^N))
            ==> (F:bool) [36]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_EXISTS_THM]),2,7,10,14,13,12,35;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "n:num")))),2,7,10,14,13,12,36;
          (?(n:num).
               ~((n:num) = 0) /\
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               ((real_inv:real->real) ((real_of_num:num->real)(n:num))) /\
               (real_lt:real->real->bool)
               ((real_inv:real->real) ((real_of_num:num->real)(n:num)))
               (d:real))
          ==> ~(!(n:num).
                    ?(x':real^N) (d:real^N).
                        ((x':real^N) IN (s:real^N->bool) /\
                         (d:real^N) IN
                         (ball:real^N#real->real^N->bool)
                         ((vec:num->real^N) 0,
                          (real_inv:real->real)
                          ((real_add:real->real->real)
                           ((real_of_num:num->real)(n:num))
                          ((real_of_num:num->real)1)))) /\
                        (x:real^N) =
                        (vector_add:real^N->real^N->real^N) (x':real^N)
                        (d:real^N)) [37]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "n:num") STRIP_ASSUME_TAC)),2,7,10,11;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [REAL_ARCH_INV]),2,7,10,37;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)),2,7,9;
      ((closed:(real^N->bool)->bool) (s:real^N->bool) /\
       ~((x:real^N) IN (s:real^N->bool))
       ==> (?(d:real).
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                (d:real) /\
                (!(x':real^N).
                     (x':real^N) IN (s:real^N->bool)
                     ==> (real_le:real->real->bool) (d:real)
                         ((distance:real^N#real^N->real)
                         ((x:real^N),(x':real^N))))))
      ==> ~(!(n:num).
                ?(x':real^N) (d:real^N).
                    ((x':real^N) IN (s:real^N->bool) /\
                     (d:real^N) IN
                     (ball:real^N#real->real^N->bool)
                     ((vec:num->real^N) 0,
                      (real_inv:real->real)
                      ((real_add:real->real->real)
                       ((real_of_num:num->real)(n:num))
                      ((real_of_num:num->real)1)))) /\
                    (x:real^N) =
                    (vector_add:real^N->real^N->real^N) (x':real^N)
                    (d:real^N)) [38]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [LEFT_IMP_EXISTS_THM]),2,7,8;
      ~(!(n:num).
            ?(x':real^N) (d:real^N).
                ((x':real^N) IN (s:real^N->bool) /\
                 (d:real^N) IN
                 (ball:real^N#real->real^N->bool)
                 ((vec:num->real^N) 0,
                  (real_inv:real->real)
                  ((real_add:real->real->real)
                   ((real_of_num:num->real)(n:num))
                  ((real_of_num:num->real)1)))) /\
                (x:real^N) =
                (vector_add:real^N->real^N->real^N) (x':real^N)
                (d:real^N)) [39] by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPECL [parse_term "s:real^N->bool"; parse_term "x:real^N"]
     SEPARATE_POINT_CLOSED)),2,7,38;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),2,7,39;
    (!(n:num).
    ?(x':real^N) (d:real^N).
    ((x':real^N) IN (s:real^N->bool) /\
    (d:real^N) IN
    (ball:real^N#real->real^N->bool)
    ((vec:num->real^N) 0,
     (real_inv:real->real)
     ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
     ((real_of_num:num->real)1)))) /\
    (x:real^N) =
    (vector_add:real^N->real^N->real^N) (x':real^N) (d:real^N))
    ==> (x:real^N) IN (s:real^N->bool) [40]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "(x:real^N) IN s")),2,4,6;
    (x:real^N) IN (s:real^N->bool)
    ==> (!(n:num).
    ?(x':real^N) (d:real^N).
       ((x':real^N) IN (s:real^N->bool) /\
        (d:real^N) IN
        (ball:real^N#real->real^N->bool)
        ((vec:num->real^N) 0,
         (real_inv:real->real)
         ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
         ((real_of_num:num->real)1)))) /\
       (x:real^N) =
       (vector_add:real^N->real^N->real^N) (x':real^N) (d:real^N)) [41]
    proof
      assume (x:real^N) IN (s:real^N->bool) [42];
      !(n:num).
          ?(x':real^N) (d:real^N).
              ((x':real^N) IN (s:real^N->bool) /\
               (d:real^N) IN
               (ball:real^N#real->real^N->bool)
               ((vec:num->real^N) 0,
                (real_inv:real->real)
                ((real_add:real->real->real)
                 ((real_of_num:num->real)(n:num))
                ((real_of_num:num->real)1)))) /\
              (x:real^N) =
              (vector_add:real^N->real^N->real^N) (x':real^N)
              (d:real^N) [43]
      proof
        let n be num;
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)1)) [44]
          by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),2,42;
        ((x:real^N) IN (s:real^N->bool) /\
         (vec:num->real^N) 0 IN
         (ball:real^N#real->real^N->bool)
         ((vec:num->real^N) 0,
          (real_inv:real->real)
          ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
          ((real_of_num:num->real)1)))) /\
        (x:real^N) =
        (vector_add:real^N->real^N->real^N) (x:real^N)
        ((vec:num->real^N) 0) [45]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [CENTRE_IN_BALL; VECTOR_ADD_RID; REAL_LT_INV_EQ]),2,42,44;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "x:real^N"; parse_term "vec 0:real^N"]),2,42,45;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "n:num")),2,42,43;
  qed by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),2,40,41;
  !(x:real^N).
      ((x:real^N) IN
       (INTERS:((real^N->bool)->bool)->real^N->bool)
       {{(vector_add:real^N->real^N->real^N) (x:real^N) (d:real^N) | (x:real^N) IN
                                                                     (s:real^N->bool) /\
                                                                     (d:real^N) IN
                                                                     (ball:real^N#real->real^N->bool)
                                                                     ((vec:num->real^N)
                                                                      0,
                                                                      (real_inv:real->real)
                                                                      (
                                                                      (real_add:real->real->real)
                                                                      (
                                                                      (real_of_num:num->real)
                                                                      (n:num))
                                                                      (
                                                                      (real_of_num:num->real)1)))} | 
       (n:num) IN
       (:num)}) =
      ((x:real^N) IN (s:real^N->bool)) [46]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INTERS_GSPEC; IN_ELIM_THM; IN_UNIV]),2,3;
qed by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC I [EXTENSION]),2,46;
|miz}));;

let MEASURE_SUMS_COMPACT_EPSILON = Miz3_inline.prove
 (`!s:real^N->bool.
        compact s
        ==> ((\e. measure {x + d | x IN s /\ d IN ball(vec 0,e)})
             ---> measure s)
            (atreal (&0) within {e | &0 <= e})`,
  ("@binding:Examples/brunn_minkowski.ml:1142:4:MEASURE_SUMS_COMPACT_EPSILON:0", {miz|!(s:real^N->bool). (compact s
==> ((\e. measure {x + d | x IN s /\ d IN ball (vec 0,e)}) --->
     measure s)
    (atreal (&0) within {e | &0 <= e}))
proof
  let s be real^N->bool;
  assume compact s [hyp];
  (forall n.
       measurable {x + d | x IN s /\ d IN ball (vec 0,inv (&n + &1))}) /\
  (forall n.
       {x + d | x IN s /\ d IN ball (vec 0,inv (&(SUC n) + &1))} SUBSET
       {x + d | x IN s /\ d IN ball (vec 0,inv (&n + &1))}) [first]
  proof
    forall n.
        {x + d | x IN s /\ d IN ball (vec 0,inv (&(SUC n) + &1))} SUBSET
        {x + d | x IN s /\ d IN ball (vec 0,inv (&n + &1))} [sufficient3]
    proof
      let n be num;
      &0 < &n + &1 /\ &n + &1 <= &(SUC n) + &1 [sufficient6] by (REWRITE_TAC [REAL_OF_NUM_ADD; REAL_OF_NUM_LE; REAL_OF_NUM_LT] THEN ARITH_TAC), hyp;
      inv (&(SUC n) + &1) <= inv (&n + &1) [sufficient5] by MATCH_MP_TAC REAL_LE_INV2, sufficient6;
      (ball :real^N#real->real^N->bool) (vec 0,inv (&(SUC n) + &1)) SUBSET
      (ball :real^N#real->real^N->bool) (vec 0,inv (&n + &1)) [sufficient4] by MATCH_MP_TAC SUBSET_BALL, sufficient5;
    qed by MATCH_MP_TAC
      (SET_RULE
         `t' SUBSET t
          ==> {x + y:real^N | x IN s /\ y IN t'} SUBSET
              {x + y | x IN s /\ y IN t}`), sufficient4;
  qed by ASM_SIMP_TAC
    [MEASURABLE_OPEN;
    BOUNDED_SUMS;
    OPEN_SUMS;
    COMPACT_IMP_BOUNDED;
    BOUNDED_BALL;
    OPEN_BALL], hyp, sufficient3;
  measurable s /\
  ((\n.
        lift
        (measure {x + d | x IN s /\ d IN ball (vec 0,inv (&n + &1))})) -->
   lift (measure s))
  sequentially
  ==> ((\e. measure {x + d | x IN s /\ d IN ball (vec 0,e)}) --->
       measure s)
      (atreal (&0) within {e | &0 <= e}) [second]
  proof
    measurable s /\
    (forall e.
         &0 < e
         ==> (exists N.
                  forall n.
                      N <= n
                      ==> abs
                          (measure
                           {x + d | x IN s /\
                                    d IN ball (vec 0,inv (&n + &1))} -
                           measure s) <
                          e))
    ==> (forall e.
             &0 < e
             ==> (exists d.
                      &0 < d /\
                      (forall x.
                           x IN {e | &0 <= e} /\
                           &0 < abs (x - &0) /\
                           abs (x - &0) < d
                           ==> abs
                               (measure
                                {x' + d | x' IN s /\ d IN ball (vec 0,x)} -
                                measure s) <
                               e))) [sufficient8]
    proof
      assume measurable s /\
      (forall e.
           &0 < e
           ==> (exists N.
                    forall n.
                        N <= n
                        ==> abs
                            (measure
                             {x + d | x IN s /\
                                      d IN ball (vec 0,inv (&n + &1))} -
                             measure s) <
                            e)) [hyp2];
      measurable s [part] by MESON_TAC, hyp2;
      forall e.
          &0 < e
          ==> (exists N.
                   forall n.
                       N <= n
                       ==> abs
                           (measure
                            {x + d | x IN s /\
                                     d IN ball (vec 0,inv (&n + &1))} -
                            measure s) <
                           e) [part2] by MESON_TAC, hyp2;
      let e be real;
      assume &0 < e [hyp3];
      &0 < e
      ==> (exists N.
               forall n.
                   N <= n
                   ==> abs
                       (measure
                        {x + d | x IN s /\ d IN ball (vec 0,inv (&n + &1))} -
                        measure s) <
                       e) [fact] by SPEC `e:real`, part2;
      (exists N.
           forall n.
               N <= n
               ==> abs
                   (measure
                    {x + d | x IN s /\ d IN ball (vec 0,inv (&n + &1))} -
                    measure s) <
                   e)
      ==> (exists d.
               &0 < d /\
               (forall x.
                    x IN {e | &0 <= e} /\
                    &0 < abs (x - &0) /\
                    abs (x - &0) < d
                    ==> abs
                        (measure {x' + d | x' IN s /\ d IN ball (vec 0,x)} -
                         measure s) <
                        e)) [sufficient10]
      proof
        assume exists N.
            forall n.
                N <= n
                ==> abs
                    (measure
                     {x + d | x IN s /\ d IN ball (vec 0,inv (&n + &1))} -
                     measure s) <
                    e [given];
        consider N such that forall n.
            N <= n
            ==> abs
                (measure {x + d | x IN s /\ d IN ball (vec 0,inv (&n + &1))} -
                 measure s) <
                e [given_fact] by MESON_TAC, given;
        take inv (&N + &1);
        &0 < &N + &1 /\
        (forall x.
             x IN {e | &0 <= e} /\
             &0 < abs (x - &0) /\
             abs (x - &0) < inv (&N + &1)
             ==> abs
                 (measure {x' + d | x' IN s /\ d IN ball (vec 0,x)} -
                  measure s) <
                 e) [sufficient11]
        proof
          thus &0 < &N + &1 by REAL_ARITH_TAC, hyp, part, hyp3, given_fact;
          thus forall x.
              x IN {e | &0 <= e} /\
              &0 < abs (x - &0) /\
              abs (x - &0) < inv (&N + &1)
              ==> abs
                  (measure {x' + d | x' IN s /\ d IN ball (vec 0,x)} - measure s) <
                  e
          proof
            now [sufficient12]
              let d be real;
              thus d IN {e | &0 <= e} /\ &0 < abs (d - &0) /\ abs (d - &0) < inv (&N + &1)
              ==> abs (measure {x + d' | x IN s /\ d' IN ball (vec 0,d)} - measure s) <
                  e
              proof
                &0 <= d /\ &0 < abs d /\ abs d < inv (&N + &1)
                ==> abs (measure {x + d' | x IN s /\ d' IN ball (vec 0,d)} - measure s) <
                    e [sufficient13]
                proof
                  cases;
                  suppose abs d = d [case_hyp];
                    &0 <= d /\ &0 < d /\ d < inv (&N + &1)
                    ==> abs (measure {x + d' | x IN s /\ d' IN ball (vec 0,d)} - measure s) <
                        e [sufficient14]
                    proof
                      assume &0 <= d /\ &0 < d /\ d < inv (&N + &1) [hyp4];
                      &0 <= d [part3] by MESON_TAC, hyp4;
                      &0 < d [part4] by MESON_TAC, hyp4;
                      d < inv (&N + &1) [part5] by MESON_TAC, hyp4;
                      N <= N
                      ==> abs
                          (measure {x + d | x IN s /\ d IN ball (vec 0,inv (&N + &1))} -
                           measure s) <
                          e [fact2] by SPEC `N:num`, given_fact;
                      measure s <= measure {x + d' | x IN s /\ d' IN ball (vec 0,d)} /\
                      measure {x + d' | x IN s /\ d' IN ball (vec 0,d)} <=
                      measure {x + d | x IN s /\ d IN ball (vec 0,inv (&N + &1))} [sufficient17]
                      proof
                        thus measure s <= measure {x + d' | x IN s /\ d' IN ball (vec 0,d)}
                        proof
                          forall x.
                              x IN s
                              ==> (exists x' d'.
                                       (x' IN s /\ d' IN ball (vec 0,d)) /\ x = x' + d') [sufficient24]
                          proof
                            let x be real^N;
                            assume x IN s [hyp5];
                          qed by (MAP_EVERY EXISTS_TAC [`x:real^N`; `vec 0:real^N`] THEN ASM_REWRITE_TAC [CENTRE_IN_BALL; VECTOR_ADD_RID]), hyp, part, hyp3, part3, part4, part5, hyp5;
                          s SUBSET {x + d' | x IN s /\ d' IN ball (vec 0,d)} [sufficient23] by REWRITE_TAC [SUBSET; IN_ELIM_THM], sufficient24;
                          measurable s /\
                          measurable {x + d' | x IN s /\ d' IN ball (vec 0,d)} /\
                          s SUBSET {x + d' | x IN s /\ d' IN ball (vec 0,d)} [sufficient22] by ASM_SIMP_TAC
                            [MEASURABLE_OPEN;
                            BOUNDED_SUMS;
                            OPEN_SUMS;
                            COMPACT_IMP_BOUNDED;
                            BOUNDED_BALL;
                            OPEN_BALL], hyp, part, hyp3, part3, part4, part5, sufficient23;
                        qed by MATCH_MP_TAC MEASURE_SUBSET, sufficient22;
                        thus measure {x + d' | x IN s /\ d' IN ball (vec 0,d)} <=
                        measure {x + d | x IN s /\ d IN ball (vec 0,inv (&N + &1))}
                        proof
                          d <= inv (&N + &1) [sufficient21] by ASM_SIMP_TAC [REAL_LT_IMP_LE], hyp, part, hyp3, part3, part4, part5;
                          (ball :real^N#real->real^N->bool) (vec 0,d) SUBSET
                          (ball :real^N#real->real^N->bool) (vec 0,inv (&N + &1)) [sufficient20] by MATCH_MP_TAC SUBSET_BALL, sufficient21;
                          {x + d' | x IN s /\ d' IN ball (vec 0,d)} SUBSET
                          {x + d | x IN s /\ d IN ball (vec 0,inv (&N + &1))} [sufficient19] by MATCH_MP_TAC
                            (SET_RULE
                               `t' SUBSET t
                                ==> {x + y:real^N | x IN s /\ y IN t'} SUBSET
                                    {x + y | x IN s /\ y IN t}`), sufficient20;
                          measurable {x + d' | x IN s /\ d' IN ball (vec 0,d)} /\
                          measurable {x + d | x IN s /\ d IN ball (vec 0,inv (&N + &1))} /\
                          {x + d' | x IN s /\ d' IN ball (vec 0,d)} SUBSET
                          {x + d | x IN s /\ d IN ball (vec 0,inv (&N + &1))} [sufficient18] by ASM_SIMP_TAC
                            [MEASURABLE_OPEN;
                            BOUNDED_SUMS;
                            OPEN_SUMS;
                            COMPACT_IMP_BOUNDED;
                            BOUNDED_BALL;
                            OPEN_BALL], hyp, part, hyp3, part3, part4, part5, sufficient19;
                        qed by MATCH_MP_TAC MEASURE_SUBSET, sufficient18;
                      end;
                      abs
                      (measure {x + d | x IN s /\ d IN ball (vec 0,inv (&N + &1))} -
                       measure s) <
                      e
                      ==> abs (measure {x + d' | x IN s /\ d' IN ball (vec 0,d)} - measure s) <
                          e [sufficient16] by MATCH_MP_TAC
                        (REAL_ARITH
                           `m <= m1 /\ m1 <= m2
                          ==> abs(m2 - m) < e ==> abs(m1 - m) < e`), sufficient17;
                      (N <= N
                       ==> abs
                           (measure {x + d | x IN s /\ d IN ball (vec 0,inv (&N + &1))} -
                            measure s) <
                           e)
                      ==> abs (measure {x + d' | x IN s /\ d' IN ball (vec 0,d)} - measure s) <
                          e [sufficient15] by REWRITE_TAC [LE_REFL], sufficient16;
                    qed by MATCH_MP_TAC, sufficient15, fact2;
                  qed by FIRST_X_ASSUM SUBST1_TAC, hyp, part, hyp3, given_fact, case_hyp, sufficient14;
                  suppose ~(abs d = d) [case_hyp2];
                  qed by ASM_REAL_ARITH_TAC, case_hyp2;
                end;
              qed by REWRITE_TAC [IN_ELIM_THM; REAL_SUB_RZERO], sufficient13;
            end;
          qed by X_GEN_TAC `d:real`, hyp, part, hyp3, given_fact, sufficient12;
        end;
      qed by ASM_REWRITE_TAC [REAL_LT_INV_EQ], hyp, part, hyp3, given_fact, sufficient11;
      (&0 < e
       ==> (exists N.
                forall n.
                    N <= n
                    ==> abs
                        (measure
                         {x + d | x IN s /\ d IN ball (vec 0,inv (&n + &1))} -
                         measure s) <
                        e))
      ==> (exists d.
               &0 < d /\
               (forall x.
                    x IN {e | &0 <= e} /\
                    &0 < abs (x - &0) /\
                    abs (x - &0) < d
                    ==> abs
                        (measure {x' + d | x' IN s /\ d IN ball (vec 0,x)} -
                         measure s) <
                        e)) [sufficient9] by ASM_REWRITE_TAC [], hyp, part, hyp3, sufficient10;
    qed by MATCH_MP_TAC, sufficient9, fact;
    measurable s /\
    ((\n. measure {x + d | x IN s /\ d IN ball (vec 0,inv (&n + &1))}) --->
     measure s)
    sequentially
    ==> ((\e. measure {x + d | x IN s /\ d IN ball (vec 0,e)}) --->
         measure s)
        (atreal (&0) within {e | &0 <= e}) [sufficient7] by REWRITE_TAC [REALLIM_SEQUENTIALLY; REALLIM_WITHINREAL], sufficient8;
  qed by REWRITE_TAC [GSYM (REWRITE_RULE [o_DEF] TENDSTO_REAL)], sufficient7;
  ((forall n.
        measurable {x + d | x IN s /\ d IN ball (vec 0,inv (&n + &1))}) /\
   (forall n.
        {x + d | x IN s /\ d IN ball (vec 0,inv (&(SUC n) + &1))} SUBSET
        {x + d | x IN s /\ d IN ball (vec 0,inv (&n + &1))})
   ==> measurable s /\
       ((\n.
             lift
             (measure
             {x + d | x IN s /\ d IN ball (vec 0,inv (&n + &1))})) -->
        lift (measure s))
       sequentially)
  ==> ((\e. measure {x + d | x IN s /\ d IN ball (vec 0,e)}) --->
       measure s)
      (atreal (&0) within {e | &0 <= e}) [sufficient2] by ANTS_TAC, hyp, first, second;
  ((forall n.
        measurable
        ((\n. {x + d | x IN s /\ d IN ball (vec 0,inv (&n + &1))}) n)) /\
   (forall n.
        (\n. {x + d | x IN s /\ d IN ball (vec 0,inv (&n + &1))}) (SUC n) SUBSET
        (\n. {x + d | x IN s /\ d IN ball (vec 0,inv (&n + &1))}) n)
   ==> measurable
       (INTERS
       {(\n. {x + d | x IN s /\ d IN ball (vec 0,inv (&n + &1))}) n | n IN
                                                                      (:num)}) /\
       ((\n.
             lift
             (measure
             ((\n. {x + d | x IN s /\ d IN ball (vec 0,inv (&n + &1))})
             n))) -->
        lift
        (measure
        (INTERS
        {(\n. {x + d | x IN s /\ d IN ball (vec 0,inv (&n + &1))}) n | 
        n IN
        (:num)})))
       sequentially)
  ==> ((\e. measure {x + d | x IN s /\ d IN ball (vec 0,e)}) --->
       measure s)
      (atreal (&0) within {e | &0 <= e}) [sufficient] by ASM_SIMP_TAC [INTERS_SUMS_CLOSED_BALL_SEQUENTIAL; COMPACT_IMP_CLOSED], hyp, sufficient2;
qed by MP_TAC
  (ISPEC
     `\n. {x + d:real^N | x IN s /\ d IN ball(vec 0,inv(&n + &1))}`
     HAS_MEASURE_NESTED_INTERS), hyp, sufficient;
|miz}));;

let BRUNN_MINKOWSKI_COMPACT = Miz3_inline.prove
 (`!s t:real^N->bool.
    (s = {} <=> t = {}) /\ compact s /\ compact t
    ==> root (dimindex(:N)) (measure {x + y | x IN s /\ y IN t})
        >= root (dimindex(:N)) (measure s) + root (dimindex(:N)) (measure t)`,
  ("@binding:Examples/brunn_minkowski.ml:1191:4:BRUNN_MINKOWSKI_COMPACT:0", {miz|(!(s :real^N->bool).
 !t.
     (s = {}) = t = {} /\ compact s /\ compact t
     ==> real_ge
         (root (dimindex (:N))
         (measure {vector_add x y | x IN s /\ y IN t}))
         (real_add (root (dimindex (:N)) (measure s))
         (root (dimindex (:N)) (measure t)))) [1]
proof
  let s t be real^N->bool;
  t = {}
  ==> (s = {}) = t = {} /\ compact s /\ compact t
  ==> real_ge
      (root (dimindex (:N))
      (measure {vector_add x y | x IN s /\ y IN t}))
      (real_add (root (dimindex (:N)) (measure s))
      (root (dimindex (:N)) (measure t))) [2]
  proof
    assume t = {} [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [BRUNN_MINKOWSKI_OPEN; OPEN_EMPTY; BOUNDED_EMPTY]),3;
  ~(t = {})
  ==> (s = {}) = t = {} /\ compact s /\ compact t
  ==> real_ge
      (root (dimindex (:N))
      (measure {vector_add x y | x IN s /\ y IN t}))
      (real_add (root (dimindex (:N)) (measure s))
      (root (dimindex (:N)) (measure t))) [4]
  proof
    assume ~(t = {}) [5];
    compact t
    ==> compact s
    ==> ~(s = {})
    ==> real_ge
    (root (dimindex (:N)) (measure {vector_add x y | x IN s /\ y IN t}))
    (real_add (root (dimindex (:N)) (measure s))
    (root (dimindex (:N)) (measure t))) [6]
    proof
      assume compact t [7];
      assume compact s [8];
      assume ~(s = {}) [9];
      ((\e. measure {vector_add x d | x IN s /\ d IN ball (vec 0,e)}) --->
       measure s)
      (atreal (real_of_num 0) within {e | real_le (real_of_num 0) e}) [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC MEASURE_SUMS_COMPACT_EPSILON),5,9,8,7,8;
      ((\e. measure {vector_add x d | x IN s /\ d IN ball (vec 0,e)}) --->
       measure s)
      (atreal (real_of_num 0) within {e | real_le (real_of_num 0) e}) /\
      (measure s = (real_of_num 0)
       ==> real_le (real_of_num 0)
           (real_inv (real_of_num (dimindex (:N))))) [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [REAL_LE_INV_EQ; REAL_POS]),5,9,8,7,10;
      ((\e.
            measure {vector_add x d | x IN s /\ d IN ball (vec 0,e)} rpow
            real_inv (real_of_num (dimindex (:N)))) --->
       measure s rpow real_inv (real_of_num (dimindex (:N))))
      (atreal (real_of_num 0) within {e | real_le (real_of_num 0) e}) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REALLIM_RPOW),5,9,8,7,11;
      ((\e. measure {vector_add x d | x IN t /\ d IN ball (vec 0,e)}) --->
       measure t)
      (atreal (real_of_num 0) within {e | real_le (real_of_num 0) e}) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC MEASURE_SUMS_COMPACT_EPSILON),5,9,8,7,7;
      ((\e. measure {vector_add x d | x IN t /\ d IN ball (vec 0,e)}) --->
       measure t)
      (atreal (real_of_num 0) within {e | real_le (real_of_num 0) e}) /\
      (measure t = (real_of_num 0)
       ==> real_le (real_of_num 0)
           (real_inv (real_of_num (dimindex (:N))))) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [REAL_LE_INV_EQ; REAL_POS]),5,9,8,7,13;
      ((\e.
            measure {vector_add x d | x IN t /\ d IN ball (vec 0,e)} rpow
            real_inv (real_of_num (dimindex (:N)))) --->
       measure t rpow real_inv (real_of_num (dimindex (:N))))
      (atreal (real_of_num 0) within {e | real_le (real_of_num 0) e}) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REALLIM_RPOW),5,9,8,7,14;
      ((\e.
            measure {vector_add x d | x IN s /\ d IN ball (vec 0,e)} rpow
            real_inv (real_of_num (dimindex (:N)))) --->
       measure s rpow real_inv (real_of_num (dimindex (:N))))
      (atreal (real_of_num 0) within {e | real_le (real_of_num 0) e}) /\
      ((\e.
            measure {vector_add x d | x IN t /\ d IN ball (vec 0,e)} rpow
            real_inv (real_of_num (dimindex (:N)))) --->
       measure t rpow real_inv (real_of_num (dimindex (:N))))
      (atreal (real_of_num 0) within {e | real_le (real_of_num 0) e}) [16]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),5,9,8,7,12,15;
      ((\e.
            real_add
            (measure {vector_add x d | x IN s /\ d IN ball (vec 0,e)} rpow
             real_inv (real_of_num (dimindex (:N))))
            (measure {vector_add x d | x IN t /\ d IN ball (vec 0,e)} rpow
             real_inv (real_of_num (dimindex (:N))))) --->
       real_add (measure s rpow real_inv (real_of_num (dimindex (:N))))
       (measure t rpow real_inv (real_of_num (dimindex (:N)))))
      (atreal (real_of_num 0) within {e | real_le (real_of_num 0) e}) [17]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REALLIM_ADD),5,9,8,7,16;
      ((\e.
            real_add
            (root (dimindex (:N))
            (measure {vector_add x d | x IN s /\ d IN ball (vec 0,e)}))
            (root (dimindex (:N))
            (measure {vector_add x d | x IN t /\ d IN ball (vec 0,e)}))) --->
       real_add (root (dimindex (:N)) (measure s))
       (root (dimindex (:N)) (measure t)))
      (atreal (real_of_num 0) within {e | real_le (real_of_num 0) e}) [18] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM ((o) CONV_TAC (GEN_SIMPLIFY_CONV TOP_DEPTH_SQCONV (basic_ss []) 5))
  [REAL_ROOT_RPOW;
  DIMINDEX_NONZERO;
  MEASURE_POS_LE;
  MEASURABLE_COMPACT;
  MEASURABLE_OPEN;
  BOUNDED_SUMS;
  OPEN_SUMS;
  COMPACT_IMP_BOUNDED;
  BOUNDED_BALL;
  OPEN_BALL]),5,9,8,7,17;
      compact {vector_add x y | x IN s /\ y IN t} [19]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [COMPACT_SUMS]),5,9,8,7;
      ((\(_3752873:real).
            (measure:(real^N->bool)->real)
            {(vector_add:real^N->real^N->real^N) (z:real^N) (d:real^N) | 
            (z:real^N) IN
            {(vector_add:real^N->real^N->real^N) (x:real^N) (y:real^N) | 
            (x:real^N) IN (s:real^N->bool) /\
            (y:real^N) IN (t:real^N->bool)} /\
            (d:real^N) IN
            (ball:real^N#real->real^N->bool)
            ((vec:num->real^N) 0,(_3752873:real))}) --->
       (measure:(real^N->bool)->real)
       {(vector_add:real^N->real^N->real^N) (x:real^N) (y:real^N) | 
       (x:real^N) IN (s:real^N->bool) /\
       (y:real^N) IN (t:real^N->bool)})
      ((atreal:real->(real)net) ((real_of_num:num->real) 0) within
       {(e:real) | (real_le:real->real->bool)
                   ((real_of_num:num->real) 0)
                   (e:real)}) [20]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC MEASURE_SUMS_COMPACT_EPSILON),5,9,8,7,19;
      ((\(_3752873:real).
            (measure:(real^N->bool)->real)
            {(vector_add:real^N->real^N->real^N) (z:real^N) (d:real^N) | 
            (z:real^N) IN
            {(vector_add:real^N->real^N->real^N) (x:real^N) (y:real^N) | 
            (x:real^N) IN (s:real^N->bool) /\
            (y:real^N) IN (t:real^N->bool)} /\
            (d:real^N) IN
            (ball:real^N#real->real^N->bool)
            ((vec:num->real^N) 0,(_3752873:real))}) --->
       (measure:(real^N->bool)->real)
       {(vector_add:real^N->real^N->real^N) (x:real^N) (y:real^N) | 
       (x:real^N) IN (s:real^N->bool) /\
       (y:real^N) IN (t:real^N->bool)})
      ((atreal:real->(real)net) ((real_of_num:num->real) 0) within
       {(e:real) | (real_le:real->real->bool)
                   ((real_of_num:num->real) 0)
                   (e:real)}) /\
      ((measure:(real^N->bool)->real)
       {(vector_add:real^N->real^N->real^N) (x:real^N) (y:real^N) | 
       (x:real^N) IN (s:real^N->bool) /\
       (y:real^N) IN (t:real^N->bool)} =
       ((real_of_num:num->real) 0)
       ==> (real_le:real->real->bool) ((real_of_num:num->real) 0)
           ((real_inv:real->real)
           ((real_of_num:num->real) ((dimindex:(N->bool)->num) (:N))))) [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [REAL_LE_INV_EQ; REAL_POS]),5,9,8,7,20;
      ((\(_3752873:real).
            (measure:(real^N->bool)->real)
            {(vector_add:real^N->real^N->real^N) (z:real^N) (d:real^N) | 
            (z:real^N) IN
            {(vector_add:real^N->real^N->real^N) (x:real^N) (y:real^N) | 
            (x:real^N) IN (s:real^N->bool) /\
            (y:real^N) IN (t:real^N->bool)} /\
            (d:real^N) IN
            (ball:real^N#real->real^N->bool)
            ((vec:num->real^N) 0,(_3752873:real))} rpow
            (real_inv:real->real)
            ((real_of_num:num->real) ((dimindex:(N->bool)->num) (:N)))) --->
       (measure:(real^N->bool)->real)
       {(vector_add:real^N->real^N->real^N) (x:real^N) (y:real^N) | 
       (x:real^N) IN (s:real^N->bool) /\
       (y:real^N) IN (t:real^N->bool)} rpow
       (real_inv:real->real)
       ((real_of_num:num->real) ((dimindex:(N->bool)->num) (:N))))
      ((atreal:real->(real)net) ((real_of_num:num->real) 0) within
       {(e:real) | (real_le:real->real->bool)
                   ((real_of_num:num->real) 0)
                   (e:real)}) [22]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REALLIM_RPOW),5,9,8,7,21;
      ((\(_3752873:real).
            (root:num->real->real) ((dimindex:(N->bool)->num) (:N))
            ((measure:(real^N->bool)->real)
            {(vector_add:real^N->real^N->real^N) (z:real^N) (d:real^N) | 
            (z:real^N) IN
            {(vector_add:real^N->real^N->real^N) (x:real^N) (y:real^N) | 
            (x:real^N) IN (s:real^N->bool) /\
            (y:real^N) IN (t:real^N->bool)} /\
            (d:real^N) IN
            (ball:real^N#real->real^N->bool)
            ((vec:num->real^N) 0,(_3752873:real))})) --->
       (root:num->real->real) ((dimindex:(N->bool)->num) (:N))
       ((measure:(real^N->bool)->real)
       {(vector_add:real^N->real^N->real^N) (x:real^N) (y:real^N) | 
       (x:real^N) IN (s:real^N->bool) /\
       (y:real^N) IN (t:real^N->bool)}))
      ((atreal:real->(real)net) ((real_of_num:num->real) 0) within
       {(e:real) | (real_le:real->real->bool)
                   ((real_of_num:num->real) 0)
                   (e:real)}) [23] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM ((o) CONV_TAC (GEN_SIMPLIFY_CONV TOP_DEPTH_SQCONV (basic_ss []) 6))
  [REAL_ROOT_RPOW;
  DIMINDEX_NONZERO;
  MEASURE_POS_LE;
  MEASURABLE_COMPACT;
  MEASURABLE_OPEN;
  BOUNDED_SUMS;
  OPEN_SUMS;
  COMPACT_SUMS;
  COMPACT_IMP_BOUNDED;
  BOUNDED_BALL;
  OPEN_BALL]),5,9,8,7,22;
      ((\e.
            root (dimindex (:N))
            (measure
            {vector_add z d | z IN {vector_add x y | x IN s /\ y IN t} /\
                              d IN
                              ball (vec 0,real_mul (real_of_num 2) e)})) --->
       root (dimindex (:N))
       (measure {vector_add x y | x IN s /\ y IN t}))
      (atreal (real_of_num 0) within {e | real_le (real_of_num 0) e}) [24]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (exec_tactic "let lemma2 =\n  prove\n    ((parse_term\n        \"(f ---> l) (atreal (&0) within {e | &0 <= e})\\n     ==> ((\\\\e. f(&2 * e)) ---> l) (atreal (&0) within {e | &0 <= e})\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (then_\n                           (then_\n                              (then_\n                                 (then_\n                                    (then_\n                                       (then_\n                                          (REWRITE_TAC [REALLIM_WITHINREAL])\n                                          DISCH_TAC)\n                                       (X_GEN_TAC (parse_term \"e:real\")))\n                                    DISCH_TAC)\n                                 (FIRST_X_ASSUM\n                                    ((o) MP_TAC (SPEC (parse_term \"e:real\")))))\n                              (ASM_REWRITE_TAC []))\n                           (REWRITE_TAC [IN_ELIM_THM; REAL_SUB_RZERO]))\n                        (DISCH_THEN\n                           (X_CHOOSE_THEN (parse_term \"d:real\")\n                              STRIP_ASSUME_TAC)))\n                     (EXISTS_TAC (parse_term \"d / &2\")))\n                  (ASM_REWRITE_TAC [REAL_HALF])) (REPEAT STRIP_TAC))\n            (FIRST_X_ASSUM MATCH_MP_TAC)) ASM_REAL_ARITH_TAC)) in\nMATCH_MP_TAC lemma2"),5,9,8,7,23;
      ((\e.
            root (dimindex (:N))
            (measure
            {vector_add x y | x IN
                              {vector_add x d | x IN s /\
                                                d IN ball (vec 0,e)} /\
                              y IN
                              {vector_add y d | y IN t /\
                                                d IN ball (vec 0,e)}})) --->
       root (dimindex (:N))
       (measure {vector_add x y | x IN s /\ y IN t}))
      (atreal (real_of_num 0) within {e | real_le (real_of_num 0) e}) [25]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (exec_tactic "let lemma1 =\n  prove\n    ((parse_term\n        \"{ x + y:real^N | x IN {x + d | x IN s /\\\\ d IN ball(vec 0,e)} /\\\\\\n                      y IN {y + d | y IN t /\\\\ d IN ball(vec 0,e)}} =\\n     { z + d | z IN {x + y | x IN s /\\\\ y IN t} /\\\\ d IN ball(vec 0,&2 * e) }\"),\n      (thenl_\n         (then_\n            (then_\n               (then_ (MATCH_MP_TAC SUBSET_ANTISYM)\n                  (REWRITE_TAC\n                     [SUBSET;\n                     FORALL_IN_GSPEC;\n                     RIGHT_FORALL_IMP_THM;\n                     IMP_CONJ])) (REWRITE_TAC [IN_ELIM_THM; IN_BALL_0]))\n            CONJ_TAC)\n         [then_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (thenl_\n                           (then_\n                              (then_\n                                 (then_\n                                    (then_\n                                       (then_\n                                          (then_\n                                             (then_\n                                                (then_\n                                                   (then_\n                                                      (then_\n                                                         (X_GEN_TAC\n                                                            (parse_term\n                                                               \"x:real^N\"))\n                                                         DISCH_TAC)\n                                                      (X_GEN_TAC\n                                                         (parse_term\n                                                            \"d:real^N\")))\n                                                   DISCH_TAC)\n                                                (X_GEN_TAC\n                                                   (parse_term \"y:real^N\")))\n                                             DISCH_TAC)\n                                          (X_GEN_TAC (parse_term \"k:real^N\")))\n                                       DISCH_TAC)\n                                    (EXISTS_TAC (parse_term \"x + y:real^N\")))\n                                 (EXISTS_TAC (parse_term \"d + k:real^N\")))\n                              CONJ_TAC) [ALL_TAC; VECTOR_ARITH_TAC])\n                        (ASM_SIMP_TAC\n                           [NORM_ARITH\n                              (parse_term\n                                 \"norm(d:real^N) < e /\\\\ norm(k) < e ==> norm(d + k) < &2 * e\")]))\n                     (EXISTS_TAC (parse_term \"x:real^N\")))\n                  (EXISTS_TAC (parse_term \"y:real^N\"))) (ASM_REWRITE_TAC []))\n            VECTOR_ARITH_TAC;\n         then_\n           (then_\n              (then_\n                 (thenl_\n                    (then_\n                       (thenl_\n                          (then_\n                             (then_\n                                (then_\n                                   (then_\n                                      (then_\n                                         (then_\n                                            (then_\n                                               (then_\n                                                  (X_GEN_TAC\n                                                     (parse_term \"x:real^N\"))\n                                                  DISCH_TAC)\n                                               (X_GEN_TAC\n                                                  (parse_term \"y:real^N\")))\n                                            DISCH_TAC)\n                                         (X_GEN_TAC (parse_term \"d:real^N\")))\n                                      DISCH_TAC)\n                                   (EXISTS_TAC\n                                      (parse_term \"x + inv(&2) % d:real^N\")))\n                                (EXISTS_TAC\n                                   (parse_term \"y + inv(&2) % d:real^N\")))\n                             CONJ_TAC) [ALL_TAC; VECTOR_ARITH_TAC]) CONJ_TAC)\n                    [EXISTS_TAC (parse_term \"x:real^N\");\n                    EXISTS_TAC (parse_term \"y:real^N\")])\n                 (EXISTS_TAC (parse_term \"inv(&2) % d:real^N\")))\n              (ASM_REWRITE_TAC [NORM_MUL])) ASM_REAL_ARITH_TAC])) in\nREWRITE_TAC [lemma1]"),5,9,8,7,24;
      (!a b c.
           real_le (real_of_num 0) a /\
           real_le (real_of_num 0) b /\
           real_le a c /\
           real_le c b
           ==> real_le (real_of_num 0) c) /\
      real_le (real_of_num 0) (real_of_num 0) [26]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REAL_ARITH_TAC),5,9,8,7;
      is_realinterval {e | real_le (real_of_num 0) e} /\
      (real_of_num 0) IN {e | real_le (real_of_num 0) e} [27]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [is_realinterval; IN_ELIM_THM]),5,9,8,7,26;
      ~(real_le (real_of_num 0) (real_of_num 1) =
        (real_of_num 1) =
        (real_of_num 0)) [28]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REAL_ARITH_TAC),5,9,8,7;
      ((real_of_num 1) IN {e | real_le (real_of_num 0) e}) =
      (real_of_num 1) =
      (real_of_num 0)
      ==> F [29]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),5,9,8,7,28;
      ~(!x.
            (x IN {e | real_le (real_of_num 0) e}) =
            x =
            (real_of_num 0)) [30]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "&1")))),5,9,8,7,29;
      ~({e | real_le (real_of_num 0) e} = {(real_of_num 0)}) [31]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_SING]),5,9,8,7,30;
      trivial_limit
      (atreal (real_of_num 0) within {e | real_le (real_of_num 0) e}) =
      {e | real_le (real_of_num 0) e} =
      {(real_of_num 0)}
      ==> ~trivial_limit
           (atreal (real_of_num 0) within
            {e | real_le (real_of_num 0) e}) [32]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),5,9,8,7,31;
      (is_realinterval {e | real_le (real_of_num 0) e} /\
       (real_of_num 0) IN {e | real_le (real_of_num 0) e}
       ==> trivial_limit
           (atreal (real_of_num 0) within
            {e | real_le (real_of_num 0) e}) =
           {e | real_le (real_of_num 0) e} =
           {(real_of_num 0)})
      ==> ~trivial_limit
           (atreal (real_of_num 0) within
            {e | real_le (real_of_num 0) e}) [33]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ANTS_TAC),5,9,8,7,27,32;
      ~trivial_limit
       (atreal (real_of_num 0) within {e | real_le (real_of_num 0) e}) [34] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (W
  ((o)
     ((o)
        ((o) MP_TAC
           (PART_MATCH ((o) lhand rand) TRIVIAL_LIMIT_WITHIN_REALINTERVAL))
        rand) snd)),5,9,8,7,33;
      !e.
          (\x.
               real_le
               (real_add
                (root (dimindex (:N))
                (measure
                {vector_add x' d | x' IN s /\ d IN ball (vec 0,x)}))
               (root (dimindex (:N))
               (measure
               {vector_add x' d | x' IN t /\ d IN ball (vec 0,x)})))
               (root (dimindex (:N))
               (measure
               {vector_add x' y | x' IN
                                  {vector_add x' d | x' IN s /\
                                                     d IN
                                                     ball (vec 0,x)} /\
                                  y IN
                                  {vector_add y d | y IN t /\
                                                    d IN ball (vec 0,x)}})))
          e [35]
      proof
        let e be real;
        ({vector_add x d | x IN s /\ d IN ball (vec 0,e)} = {}) =
        {vector_add y d | y IN t /\ d IN ball (vec 0,e)} =
        {} [36]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM SET_TAC []),5,9,8,7;
        ({vector_add x d | x IN s /\ d IN ball (vec 0,e)} = {}) =
        {vector_add y d | y IN t /\ d IN ball (vec 0,e)} =
        {} /\
        bounded {vector_add x d | x IN s /\ d IN ball (vec 0,e)} /\
        bounded {vector_add y d | y IN t /\ d IN ball (vec 0,e)} [37]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [BOUNDED_SUMS; BOUNDED_BALL; COMPACT_IMP_BOUNDED]),5,9,8,7,36;
        ({vector_add x d | x IN s /\ d IN ball (vec 0,e)} = {}) =
        {vector_add y d | y IN t /\ d IN ball (vec 0,e)} =
        {} /\
        bounded {vector_add x d | x IN s /\ d IN ball (vec 0,e)} /\
        open {vector_add x d | x IN s /\ d IN ball (vec 0,e)} /\
        bounded {vector_add y d | y IN t /\ d IN ball (vec 0,e)} /\
        open {vector_add y d | y IN t /\ d IN ball (vec 0,e)} [38]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [OPEN_SUMS; OPEN_BALL]),5,9,8,7,37;
        real_ge
        (root (dimindex (:N))
        (measure
        {vector_add x y | x IN
                          {vector_add x d | x IN s /\
                                            d IN ball (vec 0,e)} /\
                          y IN
                          {vector_add y d | y IN t /\
                                            d IN ball (vec 0,e)}}))
        (real_add
         (root (dimindex (:N))
         (measure {vector_add x d | x IN s /\ d IN ball (vec 0,e)}))
        (root (dimindex (:N))
        (measure {vector_add x d | x IN t /\ d IN ball (vec 0,e)}))) [39]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC BRUNN_MINKOWSKI_OPEN),5,9,8,7,38;
      qed
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM real_ge])),5,9,8,7,39;
      !x.
          (\x.
               real_le
               (real_add
                (root (dimindex (:N))
                (measure
                {vector_add x' d | x' IN s /\ d IN ball (vec 0,x)}))
               (root (dimindex (:N))
               (measure
               {vector_add x' d | x' IN t /\ d IN ball (vec 0,x)})))
               (root (dimindex (:N))
               (measure
               {vector_add x' y | x' IN
                                  {vector_add x' d | x' IN s /\
                                                     d IN
                                                     ball (vec 0,x)} /\
                                  y IN
                                  {vector_add y d | y IN t /\
                                                    d IN ball (vec 0,x)}})))
          x [40]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "e:real"))),5,9,8,7,35;
      eventually
      (\x.
           real_le
           (real_add
            (root (dimindex (:N))
            (measure
            {vector_add x' d | x' IN s /\ d IN ball (vec 0,x)}))
           (root (dimindex (:N))
           (measure {vector_add x' d | x' IN t /\ d IN ball (vec 0,x)})))
           (root (dimindex (:N))
           (measure
           {vector_add x' y | x' IN
                              {vector_add x' d | x' IN s /\
                                                 d IN ball (vec 0,x)} /\
                              y IN
                              {vector_add y d | y IN t /\
                                                d IN ball (vec 0,x)}})))
      (atreal (real_of_num 0) within {e | real_le (real_of_num 0) e}) [41]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC ALWAYS_EVENTUALLY),5,9,8,7,40;
      ((\e.
            real_add
            (root (dimindex (:N))
            (measure {vector_add x d | x IN s /\ d IN ball (vec 0,e)}))
            (root (dimindex (:N))
            (measure {vector_add x d | x IN t /\ d IN ball (vec 0,e)}))) --->
       real_add (root (dimindex (:N)) (measure s))
       (root (dimindex (:N)) (measure t)))
      (atreal (real_of_num 0) within {e | real_le (real_of_num 0) e}) /\
      ((\e.
            root (dimindex (:N))
            (measure
            {vector_add x y | x IN
                              {vector_add x d | x IN s /\
                                                d IN ball (vec 0,e)} /\
                              y IN
                              {vector_add y d | y IN t /\
                                                d IN ball (vec 0,e)}})) --->
       root (dimindex (:N))
       (measure {vector_add x y | x IN s /\ y IN t}))
      (atreal (real_of_num 0) within {e | real_le (real_of_num 0) e}) /\
      ~trivial_limit
       (atreal (real_of_num 0) within {e | real_le (real_of_num 0) e}) /\
      eventually
      (\x.
           real_le
           (real_add
            (root (dimindex (:N))
            (measure
            {vector_add x' d | x' IN s /\ d IN ball (vec 0,x)}))
           (root (dimindex (:N))
           (measure {vector_add x' d | x' IN t /\ d IN ball (vec 0,x)})))
           (root (dimindex (:N))
           (measure
           {vector_add x' y | x' IN
                              {vector_add x' d | x' IN s /\
                                                 d IN ball (vec 0,x)} /\
                              y IN
                              {vector_add y d | y IN t /\
                                                d IN ball (vec 0,x)}})))
      (atreal (real_of_num 0) within {e | real_le (real_of_num 0) e}) [42]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 4 (REPEAT CONJ_TAC),5,9,8,7,18,25,34,41;
      ((\e.
            real_add
            (root (dimindex (:N))
            (measure {vector_add x d | x IN s /\ d IN ball (vec 0,e)}))
            (root (dimindex (:N))
            (measure {vector_add x d | x IN t /\ d IN ball (vec 0,e)}))) --->
       real_add (root (dimindex (:N)) (measure s))
       (root (dimindex (:N)) (measure t)))
      (atreal (real_of_num 0) within {e | real_le (real_of_num 0) e}) /\
      ((\e.
            root (dimindex (:N))
            (measure
            {vector_add x y | x IN
                              {vector_add x d | x IN s /\
                                                d IN ball (vec 0,e)} /\
                              y IN
                              {vector_add y d | y IN t /\
                                                d IN ball (vec 0,e)}})) --->
       root (dimindex (:N))
       (measure {vector_add x y | x IN s /\ y IN t}))
      (atreal (real_of_num 0) within {e | real_le (real_of_num 0) e}) /\
      ~trivial_limit
       (atreal (real_of_num 0) within {e | real_le (real_of_num 0) e}) /\
      eventually
      (\x.
           real_le
           ((\e.
                 real_add
                 (root (dimindex (:N))
                 (measure
                 {vector_add x d | x IN s /\ d IN ball (vec 0,e)}))
                 (root (dimindex (:N))
                 (measure
                 {vector_add x d | x IN t /\ d IN ball (vec 0,e)})))
           x)
           ((\e.
                 root (dimindex (:N))
                 (measure
                 {vector_add x y | x IN
                                   {vector_add x d | x IN s /\
                                                     d IN
                                                     ball (vec 0,e)} /\
                                   y IN
                                   {vector_add y d | y IN t /\
                                                     d IN
                                                     ball (vec 0,e)}}))
           x))
      (atreal (real_of_num 0) within {e | real_le (real_of_num 0) e}) [43]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [])),5,9,8,7,42;
      ?g.
          ((\e.
                real_add
                (root (dimindex (:N))
                (measure
                {vector_add x d | x IN s /\ d IN ball (vec 0,e)}))
                (root (dimindex (:N))
                (measure
                {vector_add x d | x IN t /\ d IN ball (vec 0,e)}))) --->
           real_add (root (dimindex (:N)) (measure s))
           (root (dimindex (:N)) (measure t)))
          (atreal (real_of_num 0) within
           {e | real_le (real_of_num 0) e}) /\
          (g --->
           root (dimindex (:N))
           (measure {vector_add x y | x IN s /\ y IN t}))
          (atreal (real_of_num 0) within
           {e | real_le (real_of_num 0) e}) /\
          ~trivial_limit
           (atreal (real_of_num 0) within
            {e | real_le (real_of_num 0) e}) /\
          eventually
          (\x.
               real_le
               ((\e.
                     real_add
                     (root (dimindex (:N))
                     (measure
                     {vector_add x d | x IN s /\ d IN ball (vec 0,e)}))
                     (root (dimindex (:N))
                     (measure
                     {vector_add x d | x IN t /\ d IN ball (vec 0,e)})))
               x)
               (g x))
          (atreal (real_of_num 0) within
           {e | real_le (real_of_num 0) e}) [44]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "\\e. root (dimindex(:N))\n             (measure { x + y:real^N |\n                   x IN {x + d | x IN s /\\ d IN ball(vec 0,e)} /\\\n                   y IN {y + d | y IN t /\\ d IN ball(vec 0,e)}})"))),5,9,8,7,43;
      ?f g.
          (f --->
           real_add (root (dimindex (:N)) (measure s))
           (root (dimindex (:N)) (measure t)))
          (atreal (real_of_num 0) within
           {e | real_le (real_of_num 0) e}) /\
          (g --->
           root (dimindex (:N))
           (measure {vector_add x y | x IN s /\ y IN t}))
          (atreal (real_of_num 0) within
           {e | real_le (real_of_num 0) e}) /\
          ~trivial_limit
           (atreal (real_of_num 0) within
            {e | real_le (real_of_num 0) e}) /\
          eventually (\x. real_le (f x) (g x))
          (atreal (real_of_num 0) within
           {e | real_le (real_of_num 0) e}) [45]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "\\e. root (dimindex(:N))\n             (measure {x + d:real^N | x IN s /\\ d IN ball(vec 0,e)}) +\n        root (dimindex(:N))\n             (measure {x + d:real^N | x IN t /\\ d IN ball(vec 0,e)})")),5,9,8,7,44;
      real_le
      (real_add (root (dimindex (:N)) (measure s))
      (root (dimindex (:N)) (measure t)))
      (root (dimindex (:N))
      (measure {vector_add x y | x IN s /\ y IN t})) [46]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ISPEC (parse_term "atreal (&0) within {e | &0 <= e}") REALLIM_LE)),5,9,8,7,45;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [real_ge]),5,9,8,7,46;
    ~(s = {}) /\ compact s /\ compact t
    ==> real_ge
    (root (dimindex (:N)) (measure {vector_add x y | x IN s /\ y IN t}))
    (real_add (root (dimindex (:N)) (measure s))
    (root (dimindex (:N)) (measure t))) [47]
      by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),5,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [BRUNN_MINKOWSKI_OPEN; OPEN_EMPTY; BOUNDED_EMPTY]),5,47;
qed
  by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "t:real^N->bool = {}")),2,4;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Finally, for an arbitrary measurable set. In this general case, the       *)
(* measurability of the sum-set is needed as an additional hypothesis.       *)
(* ------------------------------------------------------------------------- *)

let BRUNN_MINKOWSKI_MEASURABLE = Miz3_inline.prove
 (`!s t:real^N->bool.
    (s = {} <=> t = {}) /\ measurable s /\ measurable t /\
    measurable {x + y | x IN s /\ y IN t}
    ==> root (dimindex(:N)) (measure {x + y | x IN s /\ y IN t})
        >= root (dimindex(:N)) (measure s) + root (dimindex(:N)) (measure t)`,
  ("@binding:Examples/brunn_minkowski.ml:1283:4:BRUNN_MINKOWSKI_MEASURABLE:0", {miz|!(s:real^N->bool) t. ((s = {} <=> t = {}) /\
measurable s /\
measurable t /\
measurable {x + y | x IN s /\ y IN t}
==> root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t}) >=
    root (dimindex (:N)) (measure s) + root (dimindex (:N)) (measure t))
proof
  let s t be real^N->bool;
  cases;
  suppose t = {} [case_hyp];
  qed by ASM_SIMP_TAC [BRUNN_MINKOWSKI_OPEN; OPEN_EMPTY; BOUNDED_EMPTY], case_hyp;
  suppose ~(t = {}) [case_hyp2];
    ~(s = {}) /\
    measurable s /\
    measurable t /\
    measurable {x + y | x IN s /\ y IN t}
    ==> root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t}) >=
        root (dimindex (:N)) (measure s) + root (dimindex (:N)) (measure t) [sufficient]
    proof
      assume ~(s = {}) /\
      measurable s /\
      measurable t /\
      measurable {x + y | x IN s /\ y IN t} [hyp];
      root (dimindex (:N)) (measure s) + root (dimindex (:N)) (measure t) <=
      root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t}) [sufficient2]
      proof
        cases;
        suppose measure s = &0 [case_hyp3];
          exists a. a IN s [first] by ASM SET_TAC [], case_hyp2, hyp, case_hyp3;
          now [second]
            let a be real^N;
            assume a IN s [hyp2];
            thus measure t <= measure {x + y | x IN s /\ y IN t}
            proof
              exists y. measure t <= y /\ y <= measure {x + y | x IN s /\ y IN t} [sufficient5]
              proof
                take measure (IMAGE (\x. a + x) t);
                thus measure t <= measure (IMAGE (\x. a + x) t) by ASM_SIMP_TAC [MEASURE_TRANSLATION; REAL_LE_REFL];
                thus measure (IMAGE (\x. a + x) t) <= measure {x + y | x IN s /\ y IN t}
                proof
                  measurable (IMAGE (\x. a + x) t) /\
                  measurable {x + y | x IN s /\ y IN t} /\
                  IMAGE (\x. a + x) t SUBSET {x + y | x IN s /\ y IN t} [sufficient6] by (ASM_REWRITE_TAC [MEASURABLE_TRANSLATION_EQ] THEN ASM SET_TAC []), case_hyp2, hyp, case_hyp3, hyp2;
                qed by MATCH_MP_TAC MEASURE_SUBSET, sufficient6;
              end;
            qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient5;
          end;
          measure t <= measure {x + y | x IN s /\ y IN t} [sufficient4] by SUBGOAL_THEN `?a:real^N. a IN s` STRIP_ASSUME_TAC, case_hyp2, hyp, case_hyp3, first, second;
          root (dimindex (:N)) (measure t) <=
          root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t}) [sufficient3] by MATCH_MP_TAC ROOT_MONO_LE, sufficient4;
        qed by ASM_SIMP_TAC [ROOT_0; DIMINDEX_NONZERO; REAL_ADD_LID], case_hyp2, hyp, case_hyp3, sufficient3;
        suppose ~(measure s = &0) [case_hyp4];
          cases;
          suppose measure t = &0 [case_hyp5];
            exists a. a IN t [first2] by ASM SET_TAC [], case_hyp2, hyp, case_hyp4, case_hyp5;
            now [second2]
              let a be real^N;
              assume a IN t [hyp3];
              thus measure s <= measure {x + y | x IN s /\ y IN t}
              proof
                exists y. measure s <= y /\ y <= measure {x + y | x IN s /\ y IN t} [sufficient9]
                proof
                  take measure (IMAGE (\x. a + x) s);
                  thus measure s <= measure (IMAGE (\x. a + x) s) by ASM_SIMP_TAC [MEASURE_TRANSLATION; REAL_LE_REFL];
                  thus measure (IMAGE (\x. a + x) s) <= measure {x + y | x IN s /\ y IN t}
                  proof
                    IMAGE (\x. a + x) s SUBSET {x + y | x IN s /\ y IN t} [sufficient11] by (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [VECTOR_ADD_SYM] THEN ASM SET_TAC []), case_hyp2, hyp, case_hyp4, case_hyp5, hyp3;
                    measurable (IMAGE (\x. a + x) s) /\
                    measurable {x + y | x IN s /\ y IN t} /\
                    IMAGE (\x. a + x) s SUBSET {x + y | x IN s /\ y IN t} [sufficient10] by ASM_REWRITE_TAC [MEASURABLE_TRANSLATION_EQ], case_hyp2, hyp, case_hyp4, case_hyp5, hyp3, sufficient11;
                  qed by MATCH_MP_TAC MEASURE_SUBSET, sufficient10;
                end;
              qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient9;
            end;
            measure s <= measure {x + y | x IN s /\ y IN t} [sufficient8] by SUBGOAL_THEN `?a:real^N. a IN t` STRIP_ASSUME_TAC, case_hyp2, hyp, case_hyp4, case_hyp5, first2, second2;
            root (dimindex (:N)) (measure s) <=
            root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t}) [sufficient7] by MATCH_MP_TAC ROOT_MONO_LE, sufficient8;
          qed by ASM_SIMP_TAC [ROOT_0; DIMINDEX_NONZERO; REAL_ADD_RID], case_hyp2, hyp, case_hyp4, case_hyp5, sufficient7;
          suppose ~(measure t = &0) [case_hyp6];
            &0 < measure s /\ &0 < measure t [first3] by ASM_MESON_TAC [MEASURABLE_MEASURE_POS_LT; MEASURABLE_MEASURE_EQ_0], case_hyp2, hyp, case_hyp4, case_hyp6;
            now [second3]
              assume &0 < measure s [hyp4];
              assume &0 < measure t [hyp5];
              thus root (dimindex (:N)) (measure s) + root (dimindex (:N)) (measure t) <=
              root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t})
              proof
                exists f.
                    (f --->
                     root (dimindex (:N)) (measure s) +
                     root (dimindex (:N)) (measure t))
                    (atreal (&0) within {e | &0 <= e}) /\
                    ~trivial_limit (atreal (&0) within {e | &0 <= e}) /\
                    eventually
                    (\x.
                         f x <=
                         root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t}))
                    (atreal (&0) within {e | &0 <= e}) [sufficient12]
                proof
                  take \e.
                      root (dimindex (:N)) (measure s - e) +
                      root (dimindex (:N)) (measure t - e);
                  ((\e.
                        root (dimindex (:N)) (measure s - e) +
                        root (dimindex (:N)) (measure t - e)) --->
                   root (dimindex (:N)) (measure s) + root (dimindex (:N)) (measure t))
                  (atreal (&0) within {e | &0 <= e}) [branch]
                  proof
                    exists f.
                        eventually
                        (\x.
                             f x =
                             (\e.
                                  root (dimindex (:N)) (measure s - e) +
                                  root (dimindex (:N)) (measure t - e))
                             x)
                        (atreal (&0) within {e | &0 <= e}) /\
                        (f --->
                         root (dimindex (:N)) (measure s) +
                         root (dimindex (:N)) (measure t))
                        (atreal (&0) within {e | &0 <= e}) [sufficient13]
                    proof
                      take \e.
                          (measure s - e) rpow inv (&(dimindex (:N))) +
                          (measure t - e) rpow inv (&(dimindex (:N)));
                      eventually
                      (\x.
                           (measure s - x) rpow inv (&(dimindex (:N))) +
                           (measure t - x) rpow inv (&(dimindex (:N))) =
                           root (dimindex (:N)) (measure s - x) +
                           root (dimindex (:N)) (measure t - x))
                      (atreal (&0) within {e | &0 <= e}) /\
                      ((\e.
                            (measure s - e) rpow inv (&(dimindex (:N))) +
                            (measure t - e) rpow inv (&(dimindex (:N)))) --->
                       root (dimindex (:N)) (measure s) + root (dimindex (:N)) (measure t))
                      (atreal (&0) within {e | &0 <= e}) [sufficient14]
                      proof
                        thus eventually
                        (\x.
                             (measure s - x) rpow inv (&(dimindex (:N))) +
                             (measure t - x) rpow inv (&(dimindex (:N))) =
                             root (dimindex (:N)) (measure s - x) +
                             root (dimindex (:N)) (measure t - x))
                        (atreal (&0) within {e | &0 <= e})
                        proof
                          exists d.
                              &0 < d /\
                              (forall x.
                                   x IN {e | &0 <= e} /\ &0 < abs (x - &0) /\ abs (x - &0) < d
                                   ==> (measure s - x) rpow inv (&(dimindex (:N))) +
                                       (measure t - x) rpow inv (&(dimindex (:N))) =
                                       root (dimindex (:N)) (measure s - x) +
                                       root (dimindex (:N)) (measure t - x)) [sufficient29]
                          proof
                            take min (measure s) (measure t);
                            forall x.
                                &0 <= x /\ &0 < abs x /\ abs x < measure s /\ abs x < measure t
                                ==> (measure s - x) rpow inv (&(dimindex (:N))) +
                                    (measure t - x) rpow inv (&(dimindex (:N))) =
                                    root (dimindex (:N)) (measure s - x) +
                                    root (dimindex (:N)) (measure t - x) [sufficient30]
                            proof
                              let x be real;
                              assume &0 <= x /\ &0 < abs x /\ abs x < measure s /\ abs x < measure t [hyp6];
                              (measure s - x) rpow inv (&(dimindex (:N))) =
                              root (dimindex (:N)) (measure s - x) [first4]
                              proof
                                ~(dimindex (:N) = 0) /\ (&0 <= measure s - x \/ ODD (dimindex (:N))) [sufficient32] by (REWRITE_TAC [DIMINDEX_NONZERO] THEN ASM_REAL_ARITH_TAC), case_hyp2, hyp, case_hyp4, case_hyp6, hyp4, hyp5, hyp6;
                                root (dimindex (:N)) (measure s - x) =
                                (measure s - x) rpow inv (&(dimindex (:N))) [sufficient31] by MATCH_MP_TAC REAL_ROOT_RPOW, sufficient32;
                              qed by CONV_TAC SYM_CONV, case_hyp2, hyp, case_hyp4, case_hyp6, hyp4, hyp5, hyp6, sufficient31;
                              (measure t - x) rpow inv (&(dimindex (:N))) =
                              root (dimindex (:N)) (measure t - x) [second4]
                              proof
                                ~(dimindex (:N) = 0) /\ (&0 <= measure t - x \/ ODD (dimindex (:N))) [sufficient34] by (REWRITE_TAC [DIMINDEX_NONZERO] THEN ASM_REAL_ARITH_TAC), case_hyp2, hyp, case_hyp4, case_hyp6, hyp4, hyp5, hyp6;
                                root (dimindex (:N)) (measure t - x) =
                                (measure t - x) rpow inv (&(dimindex (:N))) [sufficient33] by MATCH_MP_TAC REAL_ROOT_RPOW, sufficient34;
                              qed by CONV_TAC SYM_CONV, case_hyp2, hyp, case_hyp4, case_hyp6, hyp4, hyp5, hyp6, sufficient33;
                            qed by BINOP_TAC, case_hyp2, hyp, case_hyp4, case_hyp6, hyp4, hyp5, hyp6, first4, second4;
                          qed by ASM_SIMP_TAC [REAL_LT_MIN; IN_ELIM_THM; REAL_SUB_RZERO; MEASURE_OPEN_POS_LT], case_hyp2, hyp, case_hyp4, case_hyp6, hyp4, hyp5, sufficient30;
                        qed by REWRITE_TAC [EVENTUALLY_WITHINREAL], sufficient29;
                        thus ((\e.
                              (measure s - e) rpow inv (&(dimindex (:N))) +
                              (measure t - e) rpow inv (&(dimindex (:N)))) --->
                         root (dimindex (:N)) (measure s) + root (dimindex (:N)) (measure t))
                        (atreal (&0) within {e | &0 <= e})
                        proof
                          ((\e. (measure s - e) rpow inv (&(dimindex (:N)))) --->
                           measure s rpow inv (&(dimindex (:N))))
                          (atreal (&0) within {e | &0 <= e}) /\
                          ((\e. (measure t - e) rpow inv (&(dimindex (:N)))) --->
                           measure t rpow inv (&(dimindex (:N))))
                          (atreal (&0) within {e | &0 <= e}) [sufficient16]
                          proof
                            thus ((\e. (measure s - e) rpow inv (&(dimindex (:N)))) --->
                             measure s rpow inv (&(dimindex (:N))))
                            (atreal (&0) within {e | &0 <= e})
                            proof
                              measure s - &0 = &0 ==> &0 <= inv (&(dimindex (:N))) [sufficient28] by REWRITE_TAC [REAL_LE_INV_EQ; REAL_POS];
                              (\e. e rpow inv (&(dimindex (:N)))) real_continuous
                              atreal (measure s - &0) within IMAGE (\e. measure s - e) {e | &0 <= e} [sufficient27] by MATCH_MP_TAC REAL_CONTINUOUS_WITHIN_RPOW, sufficient28;
                              (\e. measure s - e) real_continuous atreal (&0) within {e | &0 <= e} /\
                              (\e. e rpow inv (&(dimindex (:N)))) real_continuous
                              atreal ((\e. measure s - e) (&0)) within
                              IMAGE (\e. measure s - e) {e | &0 <= e} [sufficient26] by ASM_SIMP_TAC
                                [REAL_CONTINUOUS_SUB; REAL_CONTINUOUS_WITHIN_ID; REAL_CONTINUOUS_CONST], case_hyp2, hyp, case_hyp4, case_hyp6, hyp4, hyp5, sufficient27;
                              (\e. e rpow inv (&(dimindex (:N)))) o (\e. measure s - e) real_continuous
                              atreal (&0) within {e | &0 <= e} [sufficient25] by MATCH_MP_TAC REAL_CONTINUOUS_WITHINREAL_COMPOSE, sufficient26;
                              (\e. (measure s - e) rpow inv (&(dimindex (:N)))) real_continuous
                              atreal (&0) within {e | &0 <= e} [sufficient24] by REWRITE_TAC
                                [GSYM (REWRITE_CONV [o_DEF] `(\x. x rpow y) o (\e. s - e)`)], sufficient25;
                              ((\e. (measure s - e) rpow inv (&(dimindex (:N)))) --->
                               (measure s - &0) rpow inv (&(dimindex (:N))))
                              (atreal (&0) within {e | &0 <= e}) [sufficient23] by REWRITE_TAC [GSYM REAL_CONTINUOUS_WITHINREAL], sufficient24;
                            qed by GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV)
                              [REAL_ARITH `measure(s:real^N->bool) = measure s - &0`], case_hyp2, hyp, case_hyp4, case_hyp6, hyp4, hyp5, sufficient23;
                            thus ((\e. (measure t - e) rpow inv (&(dimindex (:N)))) --->
                             measure t rpow inv (&(dimindex (:N))))
                            (atreal (&0) within {e | &0 <= e})
                            proof
                              measure t - &0 = &0 ==> &0 <= inv (&(dimindex (:N))) [sufficient22] by REWRITE_TAC [REAL_LE_INV_EQ; REAL_POS];
                              (\e. e rpow inv (&(dimindex (:N)))) real_continuous
                              atreal (measure t - &0) within IMAGE (\e. measure t - e) {e | &0 <= e} [sufficient21] by MATCH_MP_TAC REAL_CONTINUOUS_WITHIN_RPOW, sufficient22;
                              (\e. measure t - e) real_continuous atreal (&0) within {e | &0 <= e} /\
                              (\e. e rpow inv (&(dimindex (:N)))) real_continuous
                              atreal ((\e. measure t - e) (&0)) within
                              IMAGE (\e. measure t - e) {e | &0 <= e} [sufficient20] by ASM_SIMP_TAC
                                [REAL_CONTINUOUS_SUB; REAL_CONTINUOUS_WITHIN_ID; REAL_CONTINUOUS_CONST], case_hyp2, hyp, case_hyp4, case_hyp6, hyp4, hyp5, sufficient21;
                              (\e. e rpow inv (&(dimindex (:N)))) o (\e. measure t - e) real_continuous
                              atreal (&0) within {e | &0 <= e} [sufficient19] by MATCH_MP_TAC REAL_CONTINUOUS_WITHINREAL_COMPOSE, sufficient20;
                              (\e. (measure t - e) rpow inv (&(dimindex (:N)))) real_continuous
                              atreal (&0) within {e | &0 <= e} [sufficient18] by REWRITE_TAC
                                [GSYM (REWRITE_CONV [o_DEF] `(\x. x rpow y) o (\e. s - e)`)], sufficient19;
                              ((\e. (measure t - e) rpow inv (&(dimindex (:N)))) --->
                               (measure t - &0) rpow inv (&(dimindex (:N))))
                              (atreal (&0) within {e | &0 <= e}) [sufficient17] by REWRITE_TAC [GSYM REAL_CONTINUOUS_WITHINREAL], sufficient18;
                            qed by GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV)
                              [REAL_ARITH `measure(s:real^N->bool) = measure s - &0`], case_hyp2, hyp, case_hyp4, case_hyp6, hyp4, hyp5, sufficient17;
                          end;
                          ((\e.
                                (measure s - e) rpow inv (&(dimindex (:N))) +
                                (measure t - e) rpow inv (&(dimindex (:N)))) --->
                           measure s rpow inv (&(dimindex (:N))) +
                           measure t rpow inv (&(dimindex (:N))))
                          (atreal (&0) within {e | &0 <= e}) [sufficient15] by MATCH_MP_TAC REALLIM_ADD, sufficient16;
                        qed by ASM_SIMP_TAC
                          [REAL_ROOT_RPOW; MEASURE_OPEN_POS_LT; DIMINDEX_NONZERO; REAL_LT_IMP_LE], case_hyp2, hyp, case_hyp4, case_hyp6, hyp4, hyp5, sufficient15;
                      end;
                    qed by REWRITE_TAC [], sufficient14;
                  qed by MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY, sufficient13;
                  ~trivial_limit (atreal (&0) within {e | &0 <= e}) [branch2]
                  proof
                    is_realinterval {e | &0 <= e} /\ &0 IN {e | &0 <= e} [first5] by (REWRITE_TAC [is_realinterval; IN_ELIM_THM] THEN REAL_ARITH_TAC), case_hyp2, hyp, case_hyp4, case_hyp6, hyp4, hyp5;
                    (trivial_limit (atreal (&0) within {e | &0 <= e}) <=>
                     {e | &0 <= e} = {&0})
                    ==> ~trivial_limit (atreal (&0) within {e | &0 <= e}) [second5]
                    proof
                      (&1 IN {e | &0 <= e} <=> &1 = &0) ==> false [sufficient38] by (REWRITE_TAC [IN_ELIM_THM] THEN REAL_ARITH_TAC), case_hyp2, hyp, case_hyp4, case_hyp6, hyp4, hyp5;
                      ~(forall x. x IN {e | &0 <= e} <=> x = &0) [sufficient37] by DISCH_THEN ((o) MP_TAC (SPEC `&1`)), case_hyp2, hyp, case_hyp4, case_hyp6, hyp4, hyp5, sufficient38;
                      ~({e | &0 <= e} = {&0}) [sufficient36] by REWRITE_TAC [EXTENSION; IN_SING], sufficient37;
                    qed by DISCH_THEN SUBST1_TAC, case_hyp2, hyp, case_hyp4, case_hyp6, hyp4, hyp5, sufficient36;
                    (is_realinterval {e | &0 <= e} /\ &0 IN {e | &0 <= e}
                     ==> (trivial_limit (atreal (&0) within {e | &0 <= e}) <=>
                          {e | &0 <= e} = {&0}))
                    ==> ~trivial_limit (atreal (&0) within {e | &0 <= e}) [sufficient35] by ANTS_TAC, case_hyp2, hyp, case_hyp4, case_hyp6, hyp4, hyp5, first5, second5;
                  qed by W
                    ((o)
                       ((o)
                          ((o) MP_TAC
                             (PART_MATCH ((o) lhand rand) TRIVIAL_LIMIT_WITHIN_REALINTERVAL))
                          rand) snd), case_hyp2, hyp, case_hyp4, case_hyp6, hyp4, hyp5, sufficient35;
                  eventually
                  (\x.
                       (\e.
                            root (dimindex (:N)) (measure s - e) +
                            root (dimindex (:N)) (measure t - e))
                       x <=
                       root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t}))
                  (atreal (&0) within {e | &0 <= e}) [branch3]
                  proof
                    exists d.
                        &0 < d /\
                        (forall x.
                             x IN {e | &0 <= e} /\ &0 < abs (x - &0) /\ abs (x - &0) < d
                             ==> root (dimindex (:N)) (measure s - x) +
                                 root (dimindex (:N)) (measure t - x) <=
                                 root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t})) [sufficient39]
                    proof
                      take min (measure s) (measure t);
                      now [sufficient41]
                        let e be real;
                        thus &0 <= e /\ &0 < abs e /\ abs e < measure s /\ abs e < measure t
                        ==> root (dimindex (:N)) (measure s - e) +
                            root (dimindex (:N)) (measure t - e) <=
                            root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t})
                        proof
                          &0 <= e /\
                          &0 < (if &0 <= e then e else --e) /\
                          (if &0 <= e then e else --e) < measure s /\
                          (if &0 <= e then e else --e) < measure t
                          ==> root (dimindex (:N)) (measure s - e) +
                              root (dimindex (:N)) (measure t - e) <=
                              root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t}) [sufficient42]
                          proof
                            cases;
                            suppose &0 <= e [case_hyp7];
                              &0 < e /\ e < measure s /\ e < measure t
                              ==> root (dimindex (:N)) (measure s - e) +
                                  root (dimindex (:N)) (measure t - e) <=
                                  root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t}) [sufficient43]
                              proof
                                assume &0 < e /\ e < measure s /\ e < measure t [hyp7];
                                now [sufficient46]
                                  let s' be real^N->bool;
                                  assume compact s' [hyp8];
                                  assume s' SUBSET s [hyp9];
                                  assume measurable s' [hyp10];
                                  assume measure s - e < measure s' [hyp11];
                                  thus (exists t'.
                                       compact t' /\
                                       t' SUBSET t /\
                                       measurable t' /\
                                       measure t - e < measure t')
                                  ==> root (dimindex (:N)) (measure s - e) +
                                      root (dimindex (:N)) (measure t - e) <=
                                      root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t})
                                  proof
                                    now [sufficient47]
                                      let t' be real^N->bool;
                                      assume compact t' [hyp12];
                                      assume t' SUBSET t [hyp13];
                                      assume measurable t' [hyp14];
                                      assume measure t - e < measure t' [hyp15];
                                      thus root (dimindex (:N)) (measure s - e) +
                                      root (dimindex (:N)) (measure t - e) <=
                                      root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t})
                                      proof
                                        (s' = {} <=> t' = {}) /\ compact s' /\ compact t' [first6] by ASM_MESON_TAC
                                          [MEASURE_EMPTY; REAL_ARITH `e < s ==> ~(s - e < &0)`], case_hyp2, hyp, case_hyp4, case_hyp6, hyp4, hyp5, case_hyp7, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15;
                                        root (dimindex (:N)) (measure {x + y | x IN s' /\ y IN t'}) >=
                                        root (dimindex (:N)) (measure s') + root (dimindex (:N)) (measure t')
                                        ==> root (dimindex (:N)) (measure s - e) +
                                            root (dimindex (:N)) (measure t - e) <=
                                            root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t}) [second6]
                                        proof
                                          root (dimindex (:N)) (measure s - e) <=
                                          root (dimindex (:N)) (measure s') [branch4]
                                          proof
                                            measure s - e <= measure s' [sufficient50] by ASM_SIMP_TAC [DIMINDEX_NONZERO; REAL_SUB_LE; REAL_LT_IMP_LE], case_hyp2, hyp, case_hyp4, case_hyp6, hyp4, hyp5, case_hyp7, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15;
                                          qed by MATCH_MP_TAC ROOT_MONO_LE, sufficient50;
                                          root (dimindex (:N)) (measure t - e) <=
                                          root (dimindex (:N)) (measure t') [branch5]
                                          proof
                                            measure t - e <= measure t' [sufficient51] by ASM_SIMP_TAC [DIMINDEX_NONZERO; REAL_SUB_LE; REAL_LT_IMP_LE], case_hyp2, hyp, case_hyp4, case_hyp6, hyp4, hyp5, case_hyp7, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15;
                                          qed by MATCH_MP_TAC ROOT_MONO_LE, sufficient51;
                                          root (dimindex (:N)) (measure {x + y | x IN s' /\ y IN t'}) <=
                                          root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t}) [branch6]
                                          proof
                                            measurable {x + y | x IN s' /\ y IN t'} /\
                                            measurable {x + y | x IN s /\ y IN t} /\
                                            {x + y | x IN s' /\ y IN t'} SUBSET {x + y | x IN s /\ y IN t} [sufficient53] by (ASM_SIMP_TAC [MEASURE_POS_LE; COMPACT_SUMS; MEASURABLE_COMPACT] THEN ASM SET_TAC []), case_hyp2, hyp, case_hyp4, case_hyp6, hyp4, hyp5, case_hyp7, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15;
                                            measure {x + y | x IN s' /\ y IN t'} <=
                                            measure {x + y | x IN s /\ y IN t} [sufficient52] by MATCH_MP_TAC MEASURE_SUBSET, sufficient53;
                                          qed by MATCH_MP_TAC ROOT_MONO_LE, sufficient52;
                                          root (dimindex (:N)) (measure s - e) <=
                                          root (dimindex (:N)) (measure s') /\
                                          root (dimindex (:N)) (measure t - e) <=
                                          root (dimindex (:N)) (measure t') /\
                                          root (dimindex (:N)) (measure {x + y | x IN s' /\ y IN t'}) <=
                                          root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t}) [sufficient49] by REPEAT CONJ_TAC, case_hyp2, hyp, case_hyp4, case_hyp6, hyp4, hyp5, case_hyp7, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, branch4, branch5, branch6;
                                        qed by MATCH_MP_TAC
                                          (REAL_ARITH
                                             `s1 <= r1 /\ s2 <= r2 /\ rs <= s
                                              ==> rs >= r1 + r2 ==> s1 + s2 <= s`), sufficient49;
                                        ((s' = {} <=> t' = {}) /\ compact s' /\ compact t'
                                         ==> root (dimindex (:N)) (measure {x + y | x IN s' /\ y IN t'}) >=
                                             root (dimindex (:N)) (measure s') +
                                             root (dimindex (:N)) (measure t'))
                                        ==> root (dimindex (:N)) (measure s - e) +
                                            root (dimindex (:N)) (measure t - e) <=
                                            root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t}) [sufficient48] by ANTS_TAC, case_hyp2, hyp, case_hyp4, case_hyp6, hyp4, hyp5, case_hyp7, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, first6, second6;
                                      qed by MP_TAC
                                        (ISPECL [`s':real^N->bool`; `t':real^N->bool`]
                                           BRUNN_MINKOWSKI_COMPACT), case_hyp2, hyp, case_hyp4, case_hyp6, hyp4, hyp5, case_hyp7, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, hyp15, sufficient48;
                                    end;
                                  qed by DISCH_THEN (X_CHOOSE_THEN `t':real^N->bool` STRIP_ASSUME_TAC), case_hyp2, hyp, case_hyp4, case_hyp6, hyp4, hyp5, case_hyp7, hyp7, hyp8, hyp9, hyp10, hyp11, sufficient47;
                                end;
                                (exists t.
                                     compact t /\
                                     t SUBSET s /\
                                     measurable t /\
                                     measure s - e < measure t)
                                ==> (exists t'.
                                         compact t' /\
                                         t' SUBSET t /\
                                         measurable t' /\
                                         measure t - e < measure t')
                                ==> root (dimindex (:N)) (measure s - e) +
                                    root (dimindex (:N)) (measure t - e) <=
                                    root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t}) [sufficient45] by DISCH_THEN (X_CHOOSE_THEN `s':real^N->bool` STRIP_ASSUME_TAC), case_hyp2, hyp, case_hyp4, case_hyp6, hyp4, hyp5, case_hyp7, hyp7, sufficient46;
                                (measurable s /\ &0 < e
                                 ==> (exists t.
                                          compact t /\
                                          t SUBSET s /\
                                          measurable t /\
                                          measure s < measure t + e))
                                ==> (measurable t /\ &0 < e
                                     ==> (exists t'.
                                              compact t' /\
                                              t' SUBSET t /\
                                              measurable t' /\
                                              measure t < measure t' + e))
                                ==> root (dimindex (:N)) (measure s - e) +
                                    root (dimindex (:N)) (measure t - e) <=
                                    root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t}) [sufficient44] by ASM_SIMP_TAC [MEASURABLE_OPEN; GSYM REAL_LT_SUB_RADD], case_hyp2, hyp, case_hyp4, case_hyp6, hyp4, hyp5, case_hyp7, hyp7, sufficient45;
                              qed by MAP_EVERY (fun l -> MP_TAC (ISPECL l MEASURABLE_INNER_COMPACT))
                                [[`t:real^N->bool`; `e:real`];
                                [`s:real^N->bool`; `e:real`]], case_hyp2, hyp, case_hyp4, case_hyp6, hyp4, hyp5, case_hyp7, hyp7, sufficient44;
                            qed by ASM_REWRITE_TAC [], case_hyp2, hyp, case_hyp4, case_hyp6, hyp4, hyp5, case_hyp7, sufficient43;
                            suppose ~(&0 <= e) [case_hyp8];
                            qed by ASM_REWRITE_TAC [], case_hyp2, hyp, case_hyp4, case_hyp6, hyp4, hyp5, case_hyp8;
                          end;
                        qed by REWRITE_TAC [real_abs], sufficient42;
                      end;
                      forall x.
                          &0 <= x /\ &0 < abs x /\ abs x < measure s /\ abs x < measure t
                          ==> root (dimindex (:N)) (measure s - x) +
                              root (dimindex (:N)) (measure t - x) <=
                              root (dimindex (:N)) (measure {x + y | x IN s /\ y IN t}) [sufficient40] by X_GEN_TAC `e:real`, case_hyp2, hyp, case_hyp4, case_hyp6, hyp4, hyp5, sufficient41;
                    qed by ASM_SIMP_TAC [REAL_LT_MIN; IN_ELIM_THM; REAL_SUB_RZERO], case_hyp2, hyp, case_hyp4, case_hyp6, hyp4, hyp5, sufficient40;
                  qed by REWRITE_TAC [EVENTUALLY_WITHINREAL], sufficient39;
                qed by REPEAT CONJ_TAC, case_hyp2, hyp, case_hyp4, case_hyp6, hyp4, hyp5, branch, branch2, branch3;
              qed by MATCH_MP_TAC
                (ISPEC `atreal(&0) within {e | &0 <= e}` REALLIM_UBOUND), sufficient12;
            end;
          qed by SUBGOAL_THEN
            `&0 < measure(s:real^N->bool) /\
              &0 < measure(t:real^N->bool)`
            STRIP_ASSUME_TAC, case_hyp2, hyp, case_hyp4, case_hyp6, first3, second3;
        end;
      end;
    qed by REWRITE_TAC [real_ge], sufficient2;
  qed by ASM_SIMP_TAC [BRUNN_MINKOWSKI_OPEN; OPEN_EMPTY; BOUNDED_EMPTY], case_hyp2, sufficient;
end;
|miz}));;

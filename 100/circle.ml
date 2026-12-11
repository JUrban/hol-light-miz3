(* ========================================================================= *)
(* Area of a circle.                                                         *)
(* ========================================================================= *)

needs "Multivariate/measure.ml";;
needs "Multivariate/realanalysis.ml";;

(* ------------------------------------------------------------------------- *)
(* Circle area. Should maybe extend WLOG tactics for such scaling.           *)
(* ------------------------------------------------------------------------- *)

let AREA_UNIT_CBALL = Miz3_inline.prove
 (`measure(cball(vec 0:real^2,&1)) = pi`,
  ("@binding:100/circle.ml:12:4:AREA_UNIT_CBALL:0", {miz|(measure :(real^2->bool)->real) (cball (vec 0,&1)) = pi
proof
  (((?) :(num->bool)->bool)
   (\(k :num).
    ((((/\) :bool->bool->bool)
      ((((=) :num->num->bool)
        ((((+) :num->num->num)
          ((dimindex :(1->bool)->num) (UNIV :1->bool)))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
       ((dimindex :(2->bool)->num) (UNIV :2->bool))))
     ((((/\) :bool->bool->bool)
       ((((<=) :num->num->bool)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (k :num)))
      ((((/\) :bool->bool->bool)
        ((((<=) :num->num->bool) (k :num))
         ((dimindex :(2->bool)->num) (UNIV :2->bool))))
       ((((/\) :bool->bool->bool)
         ((compact :(real^2->bool)->bool)
          ((cball :real^2#real->real^2->bool)
           ((((,) :real^2->real->real^2#real)
             ((vec :num->real^2) ((NUMERAL :num->num) (_0 :num))))
            ((real_of_num :num->real)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
        (((((has_real_integral) :(real->real)->real->(real->bool)->bool)
           (\(t :real).
            ((measure :(real^1->bool)->real)
             ((((slice :num->real->(real^2->bool)->real^1->bool)
                (k :num)) (t :real))
              ((cball :real^2#real->real^2->bool)
               ((((,) :real^2->real->real^2#real)
                 ((vec :num->real^2) ((NUMERAL :num->num) (_0 :num))))
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
          (pi :real)) (UNIV :real->bool)))))))) [sufficient]
  proof
    take 1;
    (forall t. abs t <= &1 <=> t IN real_interval [-- &1,&1]) [first] by (REWRITE_TAC [IN_REAL_INTERVAL] THEN REAL_ARITH_TAC);
    ((\t.
          if t IN real_interval [-- &1,&1]
          then (measure :(real^1->bool)->real)
               (cball (vec 0,sqrt (&1 pow 2 - t pow 2)))
          else &0) has_real_integral
     pi)
    (:real) [second]
    proof
      exists f.
          (forall x.
               x IN real_interval [-- &1,&1]
               ==> f x =
                   (\t.
                        measure
                        (interval
                        [vec 0 - lift (sqrt (&1 pow 2 - t pow 2)),
                         vec 0 + lift (sqrt (&1 pow 2 - t pow 2))]))
                   x) /\
          (f has_real_integral pi) (real_interval [-- &1,&1]) [sufficient7]
      proof
        take \t. &2 * sqrt (&1 - t pow 2);
        thus forall x.
            x IN real_interval [-- &1,&1]
            ==> (\t. &2 * sqrt (&1 - t pow 2)) x =
                (\t.
                     measure
                     (interval
                     [vec 0 - lift (sqrt (&1 pow 2 - t pow 2)),
                      vec 0 + lift (sqrt (&1 pow 2 - t pow 2))]))
                x
        proof
          now [sufficient28]
            let t be real;
            thus t IN real_interval [-- &1,&1]
            ==> (\t. &2 * sqrt (&1 - t pow 2)) t =
                (\t.
                     measure
                     (interval
                     [vec 0 - lift (sqrt (&1 pow 2 - t pow 2)),
                      vec 0 + lift (sqrt (&1 pow 2 - t pow 2))]))
                t
            proof
              abs t <= &1
              ==> &2 * sqrt (&1 - t pow 2) =
                  content
                  (interval
                  [--lift (sqrt (&1 pow 2 - t pow 2)),
                   lift (sqrt (&1 pow 2 - t pow 2))]) [sufficient30]
              proof
                assume abs t <= &1 [hyp2];
                --sqrt (&1 pow 2 - t pow 2) <= sqrt (&1 pow 2 - t pow 2) [first2]
                proof
                  &0 <= sqrt (&1 pow 2 - t pow 2) [sufficient33] by ASM_SIMP_TAC
                    [SQRT_POS_LE; REAL_SUB_LE; GSYM REAL_LE_SQUARE_ABS; REAL_ABS_NUM], hyp2;
                qed by MATCH_MP_TAC (REAL_ARITH `&0 <= x ==> --x <= x`), sufficient33;
                content
                (interval
                [--lift (sqrt (&1 pow 2 - t pow 2)),lift (sqrt (&1 pow 2 - t pow 2))]) =
                sqrt (&1 pow 2 - t pow 2) - --sqrt (&1 pow 2 - t pow 2)
                ==> &2 * sqrt (&1 - t pow 2) =
                    content
                    (interval
                    [--lift (sqrt (&1 pow 2 - t pow 2)),
                     lift (sqrt (&1 pow 2 - t pow 2))]) [second2] by (SIMP_TAC [REAL_POW_ONE] THEN REAL_ARITH_TAC), hyp2;
                (--sqrt (&1 pow 2 - t pow 2) <= sqrt (&1 pow 2 - t pow 2)
                 ==> content
                     (interval
                     [--lift (sqrt (&1 pow 2 - t pow 2)),
                      lift (sqrt (&1 pow 2 - t pow 2))]) =
                     sqrt (&1 pow 2 - t pow 2) - --sqrt (&1 pow 2 - t pow 2))
                ==> &2 * sqrt (&1 - t pow 2) =
                    content
                    (interval
                    [--lift (sqrt (&1 pow 2 - t pow 2)),
                     lift (sqrt (&1 pow 2 - t pow 2))]) [sufficient32] by ANTS_TAC, hyp2, first2, second2;
                (drop (--lift (sqrt (&1 pow 2 - t pow 2))) <=
                 drop (lift (sqrt (&1 pow 2 - t pow 2)))
                 ==> content
                     (interval
                     [--lift (sqrt (&1 pow 2 - t pow 2)),
                      lift (sqrt (&1 pow 2 - t pow 2))]) =
                     drop (lift (sqrt (&1 pow 2 - t pow 2))) -
                     drop (--lift (sqrt (&1 pow 2 - t pow 2))))
                ==> &2 * sqrt (&1 - t pow 2) =
                    content
                    (interval
                    [--lift (sqrt (&1 pow 2 - t pow 2)),
                     lift (sqrt (&1 pow 2 - t pow 2))]) [sufficient31] by REWRITE_TAC [LIFT_DROP; DROP_NEG], sufficient32;
              qed by W ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) lhs rand) CONTENT_1)) rand) snd), hyp2, sufficient31;
              -- &1 <= t /\ t <= &1
              ==> &2 * sqrt (&1 - t pow 2) =
                  content
                  (interval
                  [vec 0 - lift (sqrt (&1 pow 2 - t pow 2)),
                   vec 0 + lift (sqrt (&1 pow 2 - t pow 2))]) [sufficient29] by REWRITE_TAC [REAL_BOUNDS_LE; VECTOR_ADD_LID; VECTOR_SUB_LZERO], sufficient30;
            qed by SIMP_TAC [IN_REAL_INTERVAL; MEASURE_INTERVAL], sufficient29;
          end;
        qed by X_GEN_TAC `t:real`, sufficient28;
        thus ((\t. &2 * sqrt (&1 - t pow 2)) has_real_integral pi)
        (real_interval [-- &1,&1])
        proof
          (\t. asn t + t * sqrt (&1 - t pow 2)) real_continuous_on
          real_interval [-- &1,&1] /\
          (forall t.
               t IN real_interval (-- &1,&1)
               ==> ((\x. asn x + x * sqrt (&1 - x pow 2)) has_real_derivative
                    &2 * sqrt (&1 - t pow 2))
                   (atreal t)) [sufficient13]
          proof
            thus ((\t. asn t + t * sqrt (&1 - t pow 2)) real_continuous_on
            real_interval [-- &1,&1])
            proof
              sqrt real_continuous_on
              IMAGE (\t. &1 - t pow 2) (real_interval [-- &1,&1]) [sufficient27] by REWRITE_TAC [REAL_CONTINUOUS_ON_SQRT];
              (\t. &1 - t pow 2) real_continuous_on real_interval [-- &1,&1] /\
              sqrt real_continuous_on
              IMAGE (\t. &1 - t pow 2) (real_interval [-- &1,&1]) [sufficient26] by SIMP_TAC
                [REAL_CONTINUOUS_ON_SUB;
                REAL_CONTINUOUS_ON_POW;
                REAL_CONTINUOUS_ON_ID;
                REAL_CONTINUOUS_ON_CONST], sufficient27;
              (sqrt o (\t. &1 - t pow 2) real_continuous_on real_interval [-- &1,&1]) [sufficient25] by MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE, sufficient26;
              ((\t. sqrt (&1 - t pow 2)) real_continuous_on real_interval [-- &1,&1]) [sufficient24] by GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF], sufficient25;
              ((\t. t) real_continuous_on real_interval [-- &1,&1] /\
              (\t. sqrt (&1 - t pow 2)) real_continuous_on real_interval [-- &1,&1]) [sufficient23] by REWRITE_TAC [REAL_CONTINUOUS_ON_ID], sufficient24;
              ((\t. t * sqrt (&1 - t pow 2)) real_continuous_on
              real_interval [-- &1,&1]) [sufficient22] by MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL, sufficient23;
              (asn real_continuous_on real_interval [-- &1,&1] /\
              (\t. t * sqrt (&1 - t pow 2)) real_continuous_on
              real_interval [-- &1,&1]) [sufficient21] by SIMP_TAC [REAL_CONTINUOUS_ON_ASN; IN_REAL_INTERVAL; REAL_BOUNDS_LE], sufficient22;
            qed by MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD, sufficient21;
            thus forall t.
                t IN real_interval (-- &1,&1)
                ==> ((\x. asn x + x * sqrt (&1 - x pow 2)) has_real_derivative
                     &2 * sqrt (&1 - t pow 2))
                    (atreal t)
            proof
              forall t.
                  abs t < &1
                  ==> ((\x. asn x + x * sqrt (&1 - x pow 2)) has_real_derivative
                       &2 * sqrt (&1 - t pow 2))
                      (atreal t) [sufficient14]
              proof
                let t be real;
                assume abs t < &1 [hyp];
                sqrt (&1 - t pow 2) pow 2 = &1 - t pow 2 /\ t pow 2 < &1 [sufficient20] by ASM_SIMP_TAC [ABS_SQUARE_LT_1; SQRT_POW_2; REAL_SUB_LE; REAL_LT_IMP_LE], hyp;
                inv (sqrt (&1 - t pow 2)) +
                t * --(&2 * t) * inv (&2) * inv (sqrt (&1 - t pow 2)) +
                sqrt (&1 - t pow 2) =
                &2 * sqrt (&1 - t pow 2) [sufficient19] by MATCH_MP_TAC
                  (REAL_FIELD
                     `s pow 2 = &1 - x pow 2 /\ x pow 2 < &1
                      ==> (inv s + x * --(&2 * x) * inv (&2) * inv s + s) = &2 * s`), sufficient20;
                (&0 < &1 - t pow 2 /\ abs t < &1) /\
                inv (sqrt (&1 - t pow 2)) +
                t * --(&2 * t) * inv (&2) * inv (sqrt (&1 - t pow 2)) +
                sqrt (&1 - t pow 2) =
                &2 * sqrt (&1 - t pow 2) [sufficient18] by ASM_REWRITE_TAC [REAL_SUB_LT; ABS_SQUARE_LT_1], hyp, sufficient19;
                (&0 < &1 - t pow 2 /\ abs t < &1) /\
                inv (sqrt (&1 - t pow 2)) +
                t * (&0 - &2 * t) * inv (&2 * sqrt (&1 - t pow 2)) +
                sqrt (&1 - t pow 2) =
                &2 * sqrt (&1 - t pow 2) [sufficient17] by REWRITE_TAC [REAL_SUB_LZERO; REAL_MUL_RNEG; REAL_INV_MUL], sufficient18;
                (&0 < &1 - t pow 2 /\ abs t < &1) /\
                &1 * inv (sqrt (&1 - t pow 2)) +
                t * (&0 - &2 * t pow 1 * &1) * inv (&2 * sqrt (&1 - t pow 2)) +
                &1 * sqrt (&1 - t pow 2) =
                &2 * sqrt (&1 - t pow 2) [sufficient16] by REWRITE_TAC [REAL_MUL_LID; REAL_POW_1; REAL_MUL_RID], sufficient17;
                (&0 < &1 - t pow 2 /\ abs t < &1) /\
                &1 * inv (sqrt (&1 - t pow 2)) +
                t * (&0 - &2 * t pow (2 - 1) * &1) * inv (&2 * sqrt (&1 - t pow 2)) +
                &1 * sqrt (&1 - t pow 2) =
                &2 * sqrt (&1 - t pow 2) [sufficient15] by CONV_TAC NUM_REDUCE_CONV, hyp, sufficient16;
              qed by REAL_DIFF_TAC, hyp, sufficient15;
            qed by REWRITE_TAC [IN_REAL_INTERVAL; REAL_BOUNDS_LT], sufficient14;
          end;
          ((\x. asn x + x * sqrt (&1 - x pow 2)) real_continuous_on
           real_interval [-- &1,&1] /\
           (forall x.
                x IN real_interval (-- &1,&1)
                ==> ((\x. asn x + x * sqrt (&1 - x pow 2)) has_real_derivative
                     &2 * sqrt (&1 - x pow 2))
                    (atreal x))
           ==> ((\x. &2 * sqrt (&1 - x pow 2)) has_real_integral pi)
               (real_interval [-- &1,&1]))
          ==> ((\t. &2 * sqrt (&1 - t pow 2)) has_real_integral pi)
              (real_interval [-- &1,&1]) [sufficient12] by DISCH_THEN MATCH_MP_TAC, sufficient13;
          ((\x. asn x + x * sqrt (&1 - x pow 2)) real_continuous_on
           real_interval [-- &1,&1] /\
           (forall x.
                x IN real_interval (-- &1,&1)
                ==> ((\x. asn x + x * sqrt (&1 - x pow 2)) has_real_derivative
                     &2 * sqrt (&1 - x pow 2))
                    (atreal x))
           ==> ((\x. &2 * sqrt (&1 - x pow 2)) has_real_integral
                pi / &2 - --(pi / &2))
               (real_interval [-- &1,&1]))
          ==> ((\t. &2 * sqrt (&1 - t pow 2)) has_real_integral pi)
              (real_interval [-- &1,&1]) [sufficient11] by REWRITE_TAC [REAL_ARITH `x / &2 - --(x / &2) = x`], sufficient12;
          ((\x. asn x + x * sqrt (&1 - x pow 2)) real_continuous_on
           real_interval [-- &1,&1] /\
           (forall x.
                x IN real_interval (-- &1,&1)
                ==> ((\x. asn x + x * sqrt (&1 - x pow 2)) has_real_derivative
                     &2 * sqrt (&1 - x pow 2))
                    (atreal x))
           ==> ((\x. &2 * sqrt (&1 - x pow 2)) has_real_integral
                (pi / &2 + &1 * sqrt (&0)) - (--(pi / &2) + -- &1 * sqrt (&0)))
               (real_interval [-- &1,&1]))
          ==> ((\t. &2 * sqrt (&1 - t pow 2)) has_real_integral pi)
              (real_interval [-- &1,&1]) [sufficient10] by REWRITE_TAC [SQRT_0; REAL_MUL_RZERO; REAL_ADD_RID], sufficient11;
          (-- &1 <= &1 /\
           (\x. asn x + x * sqrt (&1 - x pow 2)) real_continuous_on
           real_interval [-- &1,&1] /\
           (forall x.
                x IN real_interval (-- &1,&1)
                ==> ((\x. asn x + x * sqrt (&1 - x pow 2)) has_real_derivative
                     &2 * sqrt (&1 - x pow 2))
                    (atreal x))
           ==> ((\x. &2 * sqrt (&1 - x pow 2)) has_real_integral
                (pi / &2 + &1 * sqrt (&1 - &1 pow 2)) -
                (--(pi / &2) + -- &1 * sqrt (&1 - -- &1 pow 2)))
               (real_interval [-- &1,&1]))
          ==> ((\t. &2 * sqrt (&1 - t pow 2)) has_real_integral pi)
              (real_interval [-- &1,&1]) [sufficient9] by CONV_TAC REAL_RAT_REDUCE_CONV, sufficient10;
          (-- &1 <= &1 /\
           (\x. asn x + x * sqrt (&1 - x pow 2)) real_continuous_on
           real_interval [-- &1,&1] /\
           (forall x.
                x IN real_interval (-- &1,&1)
                ==> ((\x. asn x + x * sqrt (&1 - x pow 2)) has_real_derivative
                     (\x. &2 * sqrt (&1 - x pow 2)) x)
                    (atreal x))
           ==> ((\x. &2 * sqrt (&1 - x pow 2)) has_real_integral
                (\x. asn x + x * sqrt (&1 - x pow 2)) (&1) -
                (\x. asn x + x * sqrt (&1 - x pow 2)) (-- &1))
               (real_interval [-- &1,&1]))
          ==> ((\t. &2 * sqrt (&1 - t pow 2)) has_real_integral pi)
              (real_interval [-- &1,&1]) [sufficient8] by REWRITE_TAC [ASN_1; ASN_NEG_1], sufficient9;
        qed by MP_TAC
          (ISPECL
             [`\x.  asn(x) + x * sqrt(&1 - x pow 2)`;
             `\x. &2 * sqrt(&1 - x pow 2)`;
             `-- &1`;
             `&1`] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS_INTERIOR), sufficient8;
      end;
      ((\t.
            measure
            (interval
            [vec 0 - lift (sqrt (&1 pow 2 - t pow 2)),
             vec 0 + lift (sqrt (&1 pow 2 - t pow 2))])) has_real_integral
       pi)
      (real_interval [-- &1,&1]) [sufficient6] by MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ, sufficient7;
    qed by REWRITE_TAC [HAS_REAL_INTEGRAL_RESTRICT_UNIV; BALL_1], sufficient6;
    ((\t.
          if abs t <= &1
          then (measure :(real^1->bool)->real)
               (cball (vec 0,sqrt (&1 pow 2 - t pow 2)))
          else &0) has_real_integral
     pi)
    (:real) [sufficient5] by SUBGOAL_THEN `!t. abs(t) <= &1 <=> t IN real_interval[-- &1,&1]`
      (fun th -> REWRITE_TAC [th]), first, second;
    ((\t.
          if abs t <= &1
          then (measure :(real^1->bool)->real)
               (cball (vec 0,sqrt (&1 pow 2 - t pow 2)))
          else (measure :(real^1->bool)->real) {}) has_real_integral
     pi)
    (:real) [sufficient4] by REWRITE_TAC [MEASURE_EMPTY], sufficient5;
    ((\t.
          (measure :(real^1->bool)->real)
          (if abs t <= &1
           then cball (vec 0,sqrt (&1 pow 2 - t pow 2))
           else {})) has_real_integral
     pi)
    (:real) [sufficient3] by ONCE_REWRITE_TAC [COND_RAND], sufficient4;
    ((\t.
          (measure :(real^1->bool)->real)
          (if abs (t - (vec :num->real^2) 0$1) <= &1
           then cball
                (dropout 1 ((vec :num->real^2) 0),
                 sqrt (&1 pow 2 - (t - (vec :num->real^2) 0$1) pow 2))
           else {})) has_real_integral
     pi)
    (:real) [sufficient2] by REWRITE_TAC [VEC_COMPONENT; DROPOUT_0; REAL_SUB_RZERO], sufficient3;
  qed by SIMP_TAC [DIMINDEX_1; DIMINDEX_2; ARITH; COMPACT_CBALL; SLICE_CBALL], sufficient2;
qed by MATCH_MP_TAC
  (INST_TYPE
     [((parse_type "1"), (parse_type "M"));
     ((parse_type "2"), (parse_type "N"))] FUBINI_SIMPLE_COMPACT), sufficient;
|miz}));;

let AREA_CBALL = Miz3_inline.prove
 (`!z:real^2 r. &0 <= r ==> measure(cball(z,r)) = pi * r pow 2`,
  ("@binding:100/circle.ml:64:4:AREA_CBALL:0", {miz|!(z:real^2) (r:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (r:real)
    ==> (measure:(real^2->bool)->real)
        ((cball:real^2#real->real^2->bool) ((z:real^2),(r:real))) =
        (real_mul:real->real->real) (pi:real)
        ((real_pow:real->num->real) (r:real) 2) [1]
proof
  let z be real^2;
  let r be real;
  assume (real_le:real->real->bool) ((real_of_num:num->real)0) (r:real) [2];
  (r:real) = (real_of_num:num->real)0
  ==> (measure:(real^2->bool)->real)
      ((cball:real^2#real->real^2->bool) ((z:real^2),(r:real))) =
      (real_mul:real->real->real) (pi:real)
      ((real_pow:real->num->real) (r:real) 2) [3]
  proof
    assume (r:real) = (real_of_num:num->real)0 [4];
    {(z:real^2)} has_measure (real_of_num:num->real)0 [5]
      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [HAS_MEASURE_0; NEGLIGIBLE_SING]),2,4;
    (measure:(real^2->bool)->real) {(z:real^2)} = (real_of_num:num->real)0 [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MEASURE_UNIQUE),2,4,5;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [CBALL_SING; REAL_POW_2; REAL_MUL_RZERO]),2,4,6;
  ~((r:real) = (real_of_num:num->real)0)
  ==> (measure:(real^2->bool)->real)
      ((cball:real^2#real->real^2->bool) ((z:real^2),(r:real))) =
      (real_mul:real->real->real) (pi:real)
      ((real_pow:real->num->real) (r:real) 2) [7]
  proof
    assume ~((r:real) = (real_of_num:num->real)0) [8];
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (r:real) [9]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REAL_ARITH_TAC),2,8;
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (r:real)
    ==> (measure:(real^2->bool)->real)
    ((cball:real^2#real->real^2->bool) ((z:real^2),(r:real))) =
    (real_mul:real->real->real) (pi:real)
    ((real_pow:real->num->real) (r:real) 2) [10]
    proof
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (r:real) [11];
      !(w:real^2).
          (real_le:real->real->bool)
          ((vector_norm:real^2->real)
          ((vector_sub:real^2->real^2->real^2) (z:real^2) (w:real^2)))
          (r:real)
          ==> (?(x':real^2).
                   (w:real^2) =
                   (vector_add:real^2->real^2->real^2)
                   ((r:real) % (x':real^2))
                   (z:real^2) /\
                   (real_le:real->real->bool)
                   ((vector_norm:real^2->real) (x':real^2))
                   ((real_of_num:num->real)1)) [12]
      proof
        let w be real^2;
        (real_le:real->real->bool)
        ((vector_norm:real^2->real)
        ((vector_sub:real^2->real^2->real^2) (z:real^2) (w:real^2)))
        (r:real)
        ==> (?(x':real^2).
                 (w:real^2) =
                 (vector_add:real^2->real^2->real^2)
                 ((r:real) % (x':real^2))
                 (z:real^2) /\
                 (real_le:real->real->bool)
                 ((vector_norm:real^2->real) (x':real^2))
                 ((real_of_num:num->real)1)) [13]
        proof
          assume (real_le:real->real->bool)
                 ((vector_norm:real^2->real)
                 ((vector_sub:real^2->real^2->real^2) (z:real^2)
                 (w:real^2)))
                 (r:real) [14];
          (w:real^2) =
          (vector_add:real^2->real^2->real^2)
          ((real_of_num:num->real)1 %
           (vector_sub:real^2->real^2->real^2) (w:real^2) (z:real^2))
          (z:real^2) [15]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (NORM_ARITH_TAC),2,8,11,14;
          (real_le:real->real->bool)
          ((vector_norm:real^2->real)
          ((vector_sub:real^2->real^2->real^2) (w:real^2) (z:real^2)))
          (r:real) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [NORM_SUB]),2,8,11,14,14;
          (real_le:real->real->bool)
          ((real_mul:real->real->real)
           ((vector_norm:real^2->real)
           ((vector_sub:real^2->real^2->real^2) (w:real^2) (z:real^2)))
          ((real_inv:real->real) (r:real)))
          ((real_of_num:num->real)1) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM real_div; REAL_LE_LDIV_EQ; REAL_MUL_LID]),2,8,11,14,16;
          (real_le:real->real->bool)
          ((real_mul:real->real->real) ((real_inv:real->real) (r:real))
          ((vector_norm:real^2->real)
          ((vector_sub:real^2->real^2->real^2) (w:real^2) (z:real^2))))
          ((real_of_num:num->real)1) [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_MUL_SYM]),2,8,11,14,17;
          (real_le:real->real->bool)
          ((real_mul:real->real->real)
           ((real_inv:real->real) ((real_abs:real->real) (r:real)))
          ((vector_norm:real^2->real)
          ((vector_sub:real^2->real^2->real^2) (w:real^2) (z:real^2))))
          ((real_of_num:num->real)1) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [real_abs]),2,8,11,14,18;
          (real_le:real->real->bool)
          ((vector_norm:real^2->real)
          ((real_inv:real->real) (r:real) %
           (vector_sub:real^2->real^2->real^2) (w:real^2) (z:real^2)))
          ((real_of_num:num->real)1) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [NORM_MUL; REAL_ABS_INV]),2,8,11,14,19;
          (w:real^2) =
          (vector_add:real^2->real^2->real^2)
          ((real_of_num:num->real)1 %
           (vector_sub:real^2->real^2->real^2) (w:real^2) (z:real^2))
          (z:real^2) /\
          (real_le:real->real->bool)
          ((vector_norm:real^2->real)
          ((real_inv:real->real) (r:real) %
           (vector_sub:real^2->real^2->real^2) (w:real^2) (z:real^2)))
          ((real_of_num:num->real)1) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),2,8,11,14,15,20;
          (w:real^2) =
          (vector_add:real^2->real^2->real^2)
          ((r:real) %
           (real_inv:real->real) (r:real) %
           (vector_sub:real^2->real^2->real^2) (w:real^2) (z:real^2))
          (z:real^2) /\
          (real_le:real->real->bool)
          ((vector_norm:real^2->real)
          ((real_inv:real->real) (r:real) %
           (vector_sub:real^2->real^2->real^2) (w:real^2) (z:real^2)))
          ((real_of_num:num->real)1) [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [VECTOR_MUL_ASSOC; REAL_MUL_RINV]),2,8,11,14,21;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "inv(r) % (w - z):real^2")),2,8,11,14,22;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),2,8,11,13;
      !(x:real^2).
          (real_le:real->real->bool)
          ((vector_norm:real^2->real)
          ((vector_sub:real^2->real^2->real^2) (z:real^2) (x:real^2)))
          (r:real)
          ==> (?(x':real^2).
                   (x:real^2) =
                   (vector_add:real^2->real^2->real^2)
                   ((r:real) % (x':real^2))
                   (z:real^2) /\
                   (real_le:real->real->bool)
                   ((vector_norm:real^2->real) (x':real^2))
                   ((real_of_num:num->real)1)) [23]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "w:real^2")),2,8,11,12;
      (!(x:real^2).
           (real_le:real->real->bool)
           ((distance:real^2#real^2->real) ((z:real^2),(x:real^2)))
           (r:real)
           ==> (?(x':real^2).
                    (x:real^2) =
                    (vector_add:real^2->real^2->real^2)
                    ((r:real) % (x':real^2))
                    (z:real^2) /\
                    (real_le:real->real->bool)
                    ((vector_norm:real^2->real) (x':real^2))
                    ((real_of_num:num->real)1))) /\
      (!(x:real^2).
           (real_le:real->real->bool)
           ((vector_norm:real^2->real) (x:real^2))
           ((real_of_num:num->real)1)
           ==> (real_le:real->real->bool)
               ((real_mul:real->real->real)
                ((real_abs:real->real) (r:real))
               ((vector_norm:real^2->real) (x:real^2)))
               ((real_mul:real->real->real) (r:real)
               ((real_of_num:num->real)1))) [24]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [real_abs; REAL_LE_LMUL; dist]),2,8,11,23;
      (!(x:real^2).
           (real_le:real->real->bool)
           ((distance:real^2#real^2->real) ((z:real^2),(x:real^2)))
           (r:real)
           ==> (?(x':real^2).
                    (x:real^2) =
                    (vector_add:real^2->real^2->real^2)
                    ((r:real) % (x':real^2))
                    (z:real^2) /\
                    (real_le:real->real->bool)
                    ((vector_norm:real^2->real) (x':real^2))
                    ((real_of_num:num->real)1))) /\
      (!(x:real^2).
           (real_le:real->real->bool)
           ((vector_norm:real^2->real) (x:real^2))
           ((real_of_num:num->real)1)
           ==> (real_le:real->real->bool)
               ((real_mul:real->real->real)
                ((real_abs:real->real) (r:real))
               ((vector_norm:real^2->real) (x:real^2)))
               (r:real)) [25]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC
  [REAL_ARITH (parse_term "abs r * x <= r <=> abs r * x <= r * &1")]),2,8,11,24;
      (!(x:real^2).
           (real_le:real->real->bool)
           ((distance:real^2#real^2->real) ((z:real^2),(x:real^2)))
           (r:real)
           ==> (?(x':real^2).
                    (x:real^2) =
                    (vector_add:real^2->real^2->real^2)
                    ((r:real) % (x':real^2))
                    (z:real^2) /\
                    (real_le:real->real->bool)
                    ((vector_norm:real^2->real) (x':real^2))
                    ((real_of_num:num->real)1))) /\
      (!(x:real^2).
           (real_le:real->real->bool)
           ((vector_norm:real^2->real) (x:real^2))
           ((real_of_num:num->real)1)
           ==> (real_le:real->real->bool)
               ((distance:real^2#real^2->real)
               ((z:real^2),
                (vector_add:real^2->real^2->real^2)
                ((r:real) % (x:real^2))
                (z:real^2)))
               (r:real)) [26]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [NORM_ARITH (parse_term "dist(z,a + z) = norm a"); NORM_MUL]),2,8,11,25;
      (!(x:real^2).
           (x:real^2) IN
           (cball:real^2#real->real^2->bool) ((z:real^2),(r:real))
           ==> (?(x':real^2).
                    (x:real^2) =
                    (vector_add:real^2->real^2->real^2)
                    ((r:real) % (x':real^2))
                    (z:real^2) /\
                    (real_le:real->real->bool)
                    ((vector_norm:real^2->real) (x':real^2))
                    ((real_of_num:num->real)1))) /\
      (!(x:real^2).
           (real_le:real->real->bool)
           ((vector_norm:real^2->real) (x:real^2))
           ((real_of_num:num->real)1)
           ==> (vector_add:real^2->real^2->real^2)
               ((r:real) % (x:real^2))
               (z:real^2) IN
               (cball:real^2#real->real^2->bool) ((z:real^2),(r:real))) [27]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_CBALL]),2,8,11,26;
      (!(x:real^2).
           (x:real^2) IN
           (cball:real^2#real->real^2->bool) ((z:real^2),(r:real))
           ==> (x:real^2) IN
               (IMAGE:(real^2->real^2)->(real^2->bool)->real^2->bool)
               (\(x:real^2).
                    (vector_add:real^2->real^2->real^2)
                    ((r:real) % (x:real^2))
                    (z:real^2))
               ((cball:real^2#real->real^2->bool)
               ((vec:num->real^2) 0,(real_of_num:num->real)1))) /\
      (!(x:real^2).
           (x:real^2) IN
           (cball:real^2#real->real^2->bool)
           ((vec:num->real^2) 0,(real_of_num:num->real)1)
           ==> (vector_add:real^2->real^2->real^2)
               ((r:real) % (x:real^2))
               (z:real^2) IN
               (cball:real^2#real->real^2->bool) ((z:real^2),(r:real))) [28]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_CBALL_0; IN_IMAGE]),2,8,11,27;
      (cball:real^2#real->real^2->bool) ((z:real^2),(r:real)) SUBSET
      (IMAGE:(real^2->real^2)->(real^2->bool)->real^2->bool)
      (\(x:real^2).
           (vector_add:real^2->real^2->real^2) ((r:real) % (x:real^2))
           (z:real^2))
      ((cball:real^2#real->real^2->bool)
      ((vec:num->real^2) 0,(real_of_num:num->real)1)) /\
      (IMAGE:(real^2->real^2)->(real^2->bool)->real^2->bool)
      (\(x:real^2).
           (vector_add:real^2->real^2->real^2) ((r:real) % (x:real^2))
           (z:real^2))
      ((cball:real^2#real->real^2->bool)
      ((vec:num->real^2) 0,(real_of_num:num->real)1)) SUBSET
      (cball:real^2#real->real^2->bool) ((z:real^2),(r:real)) [29]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SUBSET; FORALL_IN_IMAGE]),2,8,11,28;
      (cball:real^2#real->real^2->bool) ((z:real^2),(r:real)) =
      (IMAGE:(real^2->real^2)->(real^2->bool)->real^2->bool)
      (\(x:real^2).
           (vector_add:real^2->real^2->real^2) ((r:real) % (x:real^2))
           (z:real^2))
      ((cball:real^2#real->real^2->bool)
      ((vec:num->real^2) 0,(real_of_num:num->real)1)) [30]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC SUBSET_ANTISYM),2,8,11,29;
      (measure:(real^2->bool)->real)
      ((cball:real^2#real->real^2->bool) ((z:real^2),(r:real))) =
      (measure:(real^2->bool)->real)
      ((IMAGE:(real^2->real^2)->(real^2->bool)->real^2->bool)
       (\(x:real^2).
            (vector_add:real^2->real^2->real^2) ((r:real) % (x:real^2))
            (z:real^2))
      ((cball:real^2#real->real^2->bool)
      ((vec:num->real^2) 0,(real_of_num:num->real)1))) [31]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (AP_TERM_TAC),2,8,11,30;
      (measure:(real^2->bool)->real)
      ((IMAGE:(real^2->real^2)->(real^2->bool)->real^2->bool)
       (\(x:real^2).
            (vector_add:real^2->real^2->real^2) ((r:real) % (x:real^2))
            (z:real^2))
      ((cball:real^2#real->real^2->bool)
      ((vec:num->real^2) 0,(real_of_num:num->real)1))) =
      (real_mul:real->real->real) (pi:real)
      ((real_pow:real->num->real) (r:real) 2)
      ==> (measure:(real^2->bool)->real)
          ((cball:real^2#real->real^2->bool) ((z:real^2),(r:real))) =
          (real_mul:real->real->real) (pi:real)
          ((real_pow:real->num->real) (r:real) 2) [32]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),2,8,11,31;
      (measure:(real^2->bool)->real)
      ((IMAGE:(real^2->real^2)->(real^2->bool)->real^2->bool)
       (\(x:real^2).
            (vector_add:real^2->real^2->real^2) ((r:real) % (x:real^2))
            (z:real^2))
      ((cball:real^2#real->real^2->bool)
      ((vec:num->real^2) 0,(real_of_num:num->real)1))) =
      (real_mul:real->real->real)
      ((real_pow:real->num->real) (r:real) 2)
      (pi:real)
      ==> (measure:(real^2->bool)->real)
          ((cball:real^2#real->real^2->bool) ((z:real^2),(r:real))) =
          (real_mul:real->real->real) (pi:real)
          ((real_pow:real->num->real) (r:real) 2) [33]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [REAL_MUL_SYM]),2,8,11,32;
      (measurable:(real^2->bool)->bool)
      ((IMAGE:(real^2->real^2)->(real^2->bool)->real^2->bool)
       (\(x:real^2).
            (vector_add:real^2->real^2->real^2) ((r:real) % (x:real^2))
            (z:real^2))
      ((cball:real^2#real->real^2->bool)
      ((vec:num->real^2) 0,(real_of_num:num->real)1))) /\
      (measure:(real^2->bool)->real)
      ((IMAGE:(real^2->real^2)->(real^2->bool)->real^2->bool)
       (\(x:real^2).
            (vector_add:real^2->real^2->real^2) ((r:real) % (x:real^2))
            (z:real^2))
      ((cball:real^2#real->real^2->bool)
      ((vec:num->real^2) 0,(real_of_num:num->real)1))) =
      (real_mul:real->real->real)
      ((real_pow:real->num->real) (r:real) 2)
      (pi:real)
      ==> (measure:(real^2->bool)->real)
          ((cball:real^2#real->real^2->bool) ((z:real^2),(r:real))) =
          (real_mul:real->real->real) (pi:real)
          ((real_pow:real->num->real) (r:real) 2) [34]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC CONJUNCT2)),2,8,11,33;
      (measurable:(real^2->bool)->bool)
      ((IMAGE:(real^2->real^2)->(real^2->bool)->real^2->bool)
       (\(x:real^2).
            (vector_add:real^2->real^2->real^2) ((r:real) % (x:real^2))
            (z:real^2))
      ((cball:real^2#real->real^2->bool)
      ((vec:num->real^2) 0,(real_of_num:num->real)1))) /\
      (measure:(real^2->bool)->real)
      ((IMAGE:(real^2->real^2)->(real^2->bool)->real^2->bool)
       (\(x:real^2).
            (vector_add:real^2->real^2->real^2) ((r:real) % (x:real^2))
            (z:real^2))
      ((cball:real^2#real->real^2->bool)
      ((vec:num->real^2) 0,(real_of_num:num->real)1))) =
      (real_mul:real->real->real)
      ((real_pow:real->num->real) ((real_abs:real->real) (r:real))
      ((dimindex:(2->bool)->num) (:2)))
      (pi:real)
      ==> (measure:(real^2->bool)->real)
          ((cball:real^2#real->real^2->bool) ((z:real^2),(r:real))) =
          (real_mul:real->real->real) (pi:real)
          ((real_pow:real->num->real) (r:real) 2) [35]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [real_abs; DIMINDEX_2]),2,8,11,34;
      ((cball:real^2#real->real^2->bool)
       ((vec:num->real^2) 0,(real_of_num:num->real)1) has_measure
       (pi:real)
       ==> (IMAGE:(real^2->real^2)->(real^2->bool)->real^2->bool)
           (\(x:real^2).
                (vector_add:real^2->real^2->real^2)
                ((r:real) % (x:real^2))
                (z:real^2))
           ((cball:real^2#real->real^2->bool)
           ((vec:num->real^2) 0,(real_of_num:num->real)1)) has_measure
           (real_mul:real->real->real)
           ((real_pow:real->num->real) ((real_abs:real->real) (r:real))
           ((dimindex:(2->bool)->num) (:2)))
           (pi:real))
      ==> (measure:(real^2->bool)->real)
          ((cball:real^2#real->real^2->bool) ((z:real^2),(r:real))) =
          (real_mul:real->real->real) (pi:real)
          ((real_pow:real->num->real) (r:real) 2) [36]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC
  [HAS_MEASURE_MEASURABLE_MEASURE; MEASURABLE_CBALL; AREA_UNIT_CBALL]),2,8,11,35;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "cball(vec 0:real^2,&1)";
     parse_term "r:real";
     parse_term "z:real^2";
     parse_term "pi"] HAS_MEASURE_AFFINITY)),2,8,11,36;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "&0 < r") ASSUME_TAC),2,8,9,10;
qed
  by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "r = &0")),2,3,7;
|miz}));;

let AREA_BALL = Miz3_inline.prove
 (`!z:real^2 r. &0 <= r ==> measure(ball(z,r)) = pi * r pow 2`,
  ("@binding:100/circle.ml:93:4:AREA_BALL:0", {miz|!(z:real^2) r. (&0 <= r ==> measure (ball (z,r)) = pi * r pow 2)
proof
  forall z r.
      &0 <= r
      ==> (measure :(real^2->bool)->real) (interior (cball (z,r))) =
          (measure :(real^2->bool)->real) (cball (z,r)) [sufficient]
  proof
    let z be real^2;
    let r be real;
    assume &0 <= r [hyp];
    bounded (cball (z,r)) /\ negligible (frontier (cball (z,r))) [sufficient2] by SIMP_TAC [BOUNDED_CBALL; NEGLIGIBLE_CONVEX_FRONTIER; CONVEX_CBALL];
  qed by MATCH_MP_TAC MEASURE_INTERIOR, sufficient2;
qed by SIMP_TAC [GSYM INTERIOR_CBALL; GSYM AREA_CBALL], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Volume of a ball too, just for fun.                                       *)
(* ------------------------------------------------------------------------- *)

let VOLUME_CBALL = Miz3_inline.prove
 (`!z:real^3 r. &0 <= r ==> measure(cball(z,r)) = &4 / &3 * pi * r pow 3`,
  ("@binding:100/circle.ml:103:4:VOLUME_CBALL:0", {miz|!(z:real^3) r. (&0 <= r ==> measure (cball (z,r)) = &4 / &3 * pi * r pow 3)
proof
  forall r.
      &0 <= r
      ==> (measure :(real^3->bool)->real) (cball (vec 0,r)) =
          &4 / &3 * pi * r pow 3 [sufficient]
  proof
    let r be real;
    assume &0 <= r [hyp];
    (((?) :(num->bool)->bool)
     (\(k :num).
      ((((/\) :bool->bool->bool)
        ((((=) :num->num->bool)
          ((((+) :num->num->num)
            ((dimindex :(2->bool)->num) (UNIV :2->bool)))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
         ((dimindex :(3->bool)->num) (UNIV :3->bool))))
       ((((/\) :bool->bool->bool)
         ((((<=) :num->num->bool)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (k :num)))
        ((((/\) :bool->bool->bool)
          ((((<=) :num->num->bool) (k :num))
           ((dimindex :(3->bool)->num) (UNIV :3->bool))))
         ((((/\) :bool->bool->bool)
           ((compact :(real^3->bool)->bool)
            ((cball :real^3#real->real^3->bool)
             ((((,) :real^3->real->real^3#real)
               ((vec :num->real^3) ((NUMERAL :num->num) (_0 :num))))
              (r :real)))))
          (((((has_real_integral) :(real->real)->real->(real->bool)->bool)
             (\(t :real).
              ((measure :(real^2->bool)->real)
               ((((slice :num->real->(real^3->bool)->real^2->bool)
                  (k :num)) (t :real))
                ((cball :real^3#real->real^3->bool)
                 ((((,) :real^3->real->real^3#real)
                   ((vec :num->real^3) ((NUMERAL :num->num) (_0 :num))))
                  (r :real)))))))
            (((real_mul :real->real->real)
              (((real_div :real->real->real)
                ((real_of_num :num->real)
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
               ((real_of_num :num->real)
                ((NUMERAL :num->num)
                 ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
             (((real_mul :real->real->real) (pi :real))
              (((real_pow :real->num->real) (r :real))
               ((NUMERAL :num->num)
                ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
           (UNIV :real->bool)))))))) [sufficient2]
    proof
      take 1;
      (forall t. abs t <= r <=> t IN real_interval [--r,r]) [first] by (REWRITE_TAC [IN_REAL_INTERVAL] THEN REAL_ARITH_TAC), hyp;
      (((((has_real_integral) :(real->real)->real->(real->bool)->bool)
         (\(t :real).
          ((((COND :bool->real->real->real)
             ((((IN) :real->(real->bool)->bool) (t :real))
              ((closed_real_interval :(real#real)list->real->bool)
               (((CONS :real#real->(real#real)list->(real#real)list)
                 ((((,) :real->real->real#real)
                   ((real_neg :real->real) (r :real))) (r :real)))
                (NIL :(real#real)list)))))
            ((measure :(real^2->bool)->real)
             ((cball :real^2#real->real^2->bool)
              ((((,) :real^2->real->real^2#real)
                ((vec :num->real^2) ((NUMERAL :num->num) (_0 :num))))
               ((sqrt :real->real)
                (((real_sub :real->real->real)
                  (((real_pow :real->num->real) (r :real))
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (((real_pow :real->num->real) (t :real))
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))))
           ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))))
        (((real_mul :real->real->real)
          (((real_div :real->real->real)
            ((real_of_num :num->real)
             ((NUMERAL :num->num)
              ((BIT0 :num->num)
               ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
           ((real_of_num :num->real)
            ((NUMERAL :num->num)
             ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
         (((real_mul :real->real->real) (pi :real))
          (((real_pow :real->num->real) (r :real))
           ((NUMERAL :num->num)
            ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
       (UNIV :real->bool)) [second]
      proof
        (((?) :((real->real)->bool)->bool)
         (\(f :real->real).
          ((((/\) :bool->bool->bool)
            (((!) :(real->bool)->bool)
             (\(x :real).
              ((((==>) :bool->bool->bool)
                ((((IN) :real->(real->bool)->bool) (x :real))
                 ((closed_real_interval :(real#real)list->real->bool)
                  (((CONS :real#real->(real#real)list->(real#real)list)
                    ((((,) :real->real->real#real)
                      ((real_neg :real->real) (r :real))) (r :real)))
                   (NIL :(real#real)list)))))
               ((((=) :real->real->bool) ((f :real->real) (x :real)))
                ((\(t :real).
                  ((measure :(real^2->bool)->real)
                   ((cball :real^2#real->real^2->bool)
                    ((((,) :real^2->real->real^2#real)
                      ((vec :num->real^2) ((NUMERAL :num->num) (_0 :num))))
                     ((sqrt :real->real)
                      (((real_sub :real->real->real)
                        (((real_pow :real->num->real) (r :real))
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                       (((real_pow :real->num->real) (t :real))
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))))
                 (x :real)))))))
           (((((has_real_integral) :(real->real)->real->(real->bool)->bool)
              (f :real->real))
             (((real_mul :real->real->real)
               (((real_div :real->real->real)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
                ((real_of_num :num->real)
                 ((NUMERAL :num->num)
                  ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num)))))))
              (((real_mul :real->real->real) (pi :real))
               (((real_pow :real->num->real) (r :real))
                ((NUMERAL :num->num)
                 ((BIT1 :num->num) ((BIT1 :num->num) (_0 :num))))))))
            ((closed_real_interval :(real#real)list->real->bool)
             (((CONS :real#real->(real#real)list->(real#real)list)
               ((((,) :real->real->real#real)
                 ((real_neg :real->real) (r :real))) (r :real)))
              (NIL :(real#real)list))))))) [sufficient8]
        proof
          take \t. pi * (r pow 2 - t pow 2);
          thus forall x.
              x IN real_interval [--r,r]
              ==> (\t. pi * (r pow 2 - t pow 2)) x =
                  (\t.
                       (measure :(real^2->bool)->real)
                       (cball (vec 0,sqrt (r pow 2 - t pow 2))))
                  x
          proof
            now [sufficient14]
              let t be real;
              thus t IN real_interval [--r,r]
              ==> (\t. pi * (r pow 2 - t pow 2)) t =
                  (\t.
                       (measure :(real^2->bool)->real)
                       (cball (vec 0,sqrt (r pow 2 - t pow 2))))
                  t
              proof
                abs t <= r
                ==> pi * (r pow 2 - t pow 2) =
                    (measure :(real^2->bool)->real)
                    (cball (vec 0,sqrt (r pow 2 - t pow 2))) [sufficient15] by SIMP_TAC
                  [AREA_CBALL;
                  SQRT_POS_LE;
                  REAL_SUB_LE;
                  GSYM REAL_LE_SQUARE_ABS;
                  SQRT_POW_2;
                  REAL_ARITH `abs x <= r ==> abs x <= abs r`];
              qed by REWRITE_TAC [IN_REAL_INTERVAL; REAL_BOUNDS_LE], sufficient15;
            end;
          qed by X_GEN_TAC `t:real`, hyp, sufficient14;
          thus ((\t. pi * (r pow 2 - t pow 2)) has_real_integral
           &4 / &3 * pi * r pow 3)
          (real_interval [--r,r])
          proof
            --r <= r /\
            (forall x.
                 x IN real_interval [--r,r]
                 ==> ((\t. pi * (r pow 2 * t - &1 / &3 * t pow 3)) has_real_derivative
                      pi * (r pow 2 - x pow 2))
                     (atreal x within real_interval [--r,r])) [first2]
            proof
              thus --r <= r by ASM_REAL_ARITH_TAC, hyp;
              thus forall x.
                  x IN real_interval [--r,r]
                  ==> ((\t. pi * (r pow 2 * t - &1 / &3 * t pow 3)) has_real_derivative
                       pi * (r pow 2 - x pow 2))
                      (atreal x within real_interval [--r,r])
              proof
                let x be real;
                assume (x IN real_interval [--r,r]) [hyp2];
                pi * (r pow 2 * &1 - &1 / &3 * &3 * x pow (3 - 1) * &1) =
                pi * (r pow 2 - x pow 2) [sufficient11] by (CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RING), hyp, hyp2;
              qed by REAL_DIFF_TAC, hyp, hyp2, sufficient11;
            end;
            ((\t. pi * (r pow 2 - t pow 2)) has_real_integral
             pi * (r pow 2 * r - &1 / &3 * r pow 3) -
             pi * (r pow 2 * --r - &1 / &3 * --r pow 3))
            (real_interval [--r,r])
            ==> ((\t. pi * (r pow 2 - t pow 2)) has_real_integral
                 &4 / &3 * pi * r pow 3)
                (real_interval [--r,r]) [second2]
            proof
              ((\t. pi * (r pow 2 - t pow 2)) has_real_integral
               pi * (r pow 2 * r - &1 / &3 * r pow 3) -
               pi * (r pow 2 * --r - &1 / &3 * --r pow 3)) =
              ((\t. pi * (r pow 2 - t pow 2)) has_real_integral
               &4 / &3 * pi * r pow 3) [sufficient13] by (AP_TERM_TAC THEN CONV_TAC REAL_RING), hyp;
              ((\t. pi * (r pow 2 - t pow 2)) has_real_integral
               pi * (r pow 2 * r - &1 / &3 * r pow 3) -
               pi * (r pow 2 * --r - &1 / &3 * --r pow 3))
              (real_interval [--r,r]) <=>
              ((\t. pi * (r pow 2 - t pow 2)) has_real_integral
               &4 / &3 * pi * r pow 3)
              (real_interval [--r,r]) [sufficient12] by AP_THM_TAC, hyp, sufficient13;
            qed by MATCH_MP_TAC EQ_IMP, sufficient12;
            (--r <= r /\
             (forall x.
                  x IN real_interval [--r,r]
                  ==> ((\t. pi * (r pow 2 * t - &1 / &3 * t pow 3)) has_real_derivative
                       pi * (r pow 2 - x pow 2))
                      (atreal x within real_interval [--r,r]))
             ==> ((\t. pi * (r pow 2 - t pow 2)) has_real_integral
                  pi * (r pow 2 * r - &1 / &3 * r pow 3) -
                  pi * (r pow 2 * --r - &1 / &3 * --r pow 3))
                 (real_interval [--r,r]))
            ==> ((\t. pi * (r pow 2 - t pow 2)) has_real_integral
                 &4 / &3 * pi * r pow 3)
                (real_interval [--r,r]) [sufficient10] by ANTS_TAC, hyp, first2, second2;
            (--r <= r /\
             (forall x.
                  x IN real_interval [--r,r]
                  ==> ((\t. pi * (r pow 2 * t - &1 / &3 * t pow 3)) has_real_derivative
                       (\t. pi * (r pow 2 - t pow 2)) x)
                      (atreal x within real_interval [--r,r]))
             ==> ((\t. pi * (r pow 2 - t pow 2)) has_real_integral
                  (\t. pi * (r pow 2 * t - &1 / &3 * t pow 3)) r -
                  (\t. pi * (r pow 2 * t - &1 / &3 * t pow 3)) (--r))
                 (real_interval [--r,r]))
            ==> ((\t. pi * (r pow 2 - t pow 2)) has_real_integral
                 &4 / &3 * pi * r pow 3)
                (real_interval [--r,r]) [sufficient9] by REWRITE_TAC [], sufficient10;
          qed by MP_TAC
            (ISPECL
               [`\t. pi * (r pow 2 * t - &1 / &3 * t pow 3)`;
               `\t. pi * (r pow 2 - t pow 2)`;
               `--r:real`;
               `r:real`] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS), hyp, sufficient9;
        end;
        ((\t.
              (measure :(real^2->bool)->real)
              (cball (vec 0,sqrt (r pow 2 - t pow 2)))) has_real_integral
         &4 / &3 * pi * r pow 3)
        (real_interval [--r,r]) [sufficient7] by MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ, sufficient8;
      qed by REWRITE_TAC [HAS_REAL_INTEGRAL_RESTRICT_UNIV], sufficient7;
      ((\t.
            if abs t <= r
            then (measure :(real^2->bool)->real)
                 (cball (vec 0,sqrt (r pow 2 - t pow 2)))
            else &0) has_real_integral
       &4 / &3 * pi * r pow 3)
      (:real) [sufficient6] by SUBGOAL_THEN `!t. abs(t) <= r <=> t IN real_interval[--r,r]`
        (fun th -> REWRITE_TAC [th]), hyp, first, second;
      ((\t.
            if abs t <= r
            then (measure :(real^2->bool)->real)
                 (cball (vec 0,sqrt (r pow 2 - t pow 2)))
            else (measure :(real^2->bool)->real) {}) has_real_integral
       &4 / &3 * pi * r pow 3)
      (:real) [sufficient5] by REWRITE_TAC [MEASURE_EMPTY], sufficient6;
      ((\t.
            (measure :(real^2->bool)->real)
            (if abs t <= r
             then cball (vec 0,sqrt (r pow 2 - t pow 2))
             else {})) has_real_integral
       &4 / &3 * pi * r pow 3)
      (:real) [sufficient4] by ONCE_REWRITE_TAC [COND_RAND], sufficient5;
      ((\t.
            (measure :(real^2->bool)->real)
            (if abs (t - (vec :num->real^3) 0$1) <= r
             then cball
                  (dropout 1 ((vec :num->real^3) 0),
                   sqrt (r pow 2 - (t - (vec :num->real^3) 0$1) pow 2))
             else {})) has_real_integral
       &4 / &3 * pi * r pow 3)
      (:real) [sufficient3] by REWRITE_TAC [VEC_COMPONENT; DROPOUT_0; REAL_SUB_RZERO], sufficient4;
    qed by SIMP_TAC [DIMINDEX_2; DIMINDEX_3; ARITH; COMPACT_CBALL; SLICE_CBALL], hyp, sufficient3;
  qed by MATCH_MP_TAC
    (INST_TYPE
       [((parse_type "2"), (parse_type "M"));
       ((parse_type "3"), (parse_type "N"))] FUBINI_SIMPLE_COMPACT), sufficient2;
qed by GEOM_ORIGIN_TAC `z:real^3`, sufficient;
|miz}));;

let VOLUME_BALL = Miz3_inline.prove
 (`!z:real^3 r. &0 <= r ==> measure(ball(z,r)) =  &4 / &3 * pi * r pow 3`,
  ("@binding:100/circle.ml:132:4:VOLUME_BALL:0", {miz|!(z:real^3) r. (&0 <= r ==> measure (ball (z,r)) = &4 / &3 * pi * r pow 3)
proof
  forall z r.
      &0 <= r
      ==> (measure :(real^3->bool)->real) (interior (cball (z,r))) =
          (measure :(real^3->bool)->real) (cball (z,r)) [sufficient]
  proof
    let z be real^3;
    let r be real;
    assume &0 <= r [hyp];
    bounded (cball (z,r)) /\ negligible (frontier (cball (z,r))) [sufficient2] by SIMP_TAC [BOUNDED_CBALL; NEGLIGIBLE_CONVEX_FRONTIER; CONVEX_CBALL];
  qed by MATCH_MP_TAC MEASURE_INTERIOR, sufficient2;
qed by SIMP_TAC [GSYM INTERIOR_CBALL; GSYM VOLUME_CBALL], sufficient;
|miz}));;

(* ========================================================================= *)
(* "Second proof" of Prime Number Theorem from Newman's book.                *)
(* ========================================================================= *)

needs "Multivariate/cauchy.ml";;
needs "Library/pocklington.ml";;
needs "Examples/mangoldt.ml";;

prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* A few miscelleneous lemmas.                                               *)
(* ------------------------------------------------------------------------- *)

let LT_NORM_CPOW_NUM = Miz3_inline.prove
 (`!n s. &0 < Re s /\ 2 <= n ==> &1 < norm(Cx(&n) cpow s)`,
  ("@binding:100/pnt.ml:16:4:LT_NORM_CPOW_NUM:0", {miz|forall n s. &0 < Re s /\ 2 <= n ==> &1 < norm (Cx (&n) cpow s)
proof
  forall n s. &0 < Re s /\ 2 <= n ==> &0 < Re s * log (&n) [sufficient2] by SIMP_TAC
    [REAL_LT_MUL;
    LOG_POS_LT;
    REAL_OF_NUM_LT;
    ARITH_RULE `2 <= n ==> 1 < n`];
  forall n s. &0 < Re s /\ 2 <= n ==> &1 < exp (Re s * log (&n)) [sufficient] by REWRITE_TAC [GSYM REAL_EXP_0; REAL_EXP_MONO_LT], sufficient2;
qed by SIMP_TAC
  [NORM_CPOW_REAL;
  REAL_CX;
  RE_CX;
  REAL_OF_NUM_LT;
  ARITH_RULE `2 <= n ==> 0 < n`], sufficient;
|miz}));;

let CPOW_NUM_NE_1 = Miz3_inline.prove
 (`!n s. &0 < Re s /\ 2 <= n ==> ~(Cx(&n) cpow s = Cx(&1))`,
  ("@binding:100/pnt.ml:24:4:CPOW_NUM_NE_1:0", {miz|forall n s. &0 < Re s /\ 2 <= n ==> ~(Cx (&n) cpow s = Cx (&1))
proof
  now [sufficient]
    let n be num;
    let s be real^2;
    assume &0 < Re s [hyp];
    assume 2 <= n [hyp2];
    assume Cx (&n) cpow s = Cx (&1) [hyp3];
    thus false
    proof
      norm (Cx (&1)) = norm (Cx (&n) cpow s) ==> false [sufficient2] by hyp, hyp2 from ASM_SIMP_TAC
        [LT_NORM_CPOW_NUM; COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_LT_IMP_NE];
    qed by FIRST_X_ASSUM
      ((o) ((o) MP_TAC SYM) (AP_TERM `norm:complex->real`)), hyp, hyp2, hyp3, sufficient2;
  end;
qed by REPEAT STRIP_TAC, sufficient;
|miz}));;

let FINITE_ATMOST = Miz3_inline.prove
 (`!P n. FINITE {m:num | P m /\ m <= n}`,
  ("@binding:100/pnt.ml:31:4:FINITE_ATMOST:0", {miz|!(P:num->bool) n. (FINITE {m | P m /\ m <= n})
proof
  let P be num->bool;
  let n be num;
  exists t. FINITE t /\ {m | P m /\ m <= n} SUBSET t [sufficient]
  proof
    take 0..n;
  qed by SIMP_TAC [LE_0; FINITE_NUMSEG; SUBSET; IN_ELIM_THM; IN_NUMSEG];
qed by MATCH_MP_TAC FINITE_SUBSET, sufficient;
|miz}));;

let PRIME_ATMOST_ALT = Miz3_inline.prove
 (`{p | prime p /\ p <= n} = {p | p IN 1..n /\ prime p}`,
  ("@binding:100/pnt.ml:37:4:PRIME_ATMOST_ALT:0", {miz|parameter n be num;
{p | prime p /\ p <= n} = {p | p IN 1..n /\ prime p}
proof
  now [sufficient2]
    let p be num;
    thus prime p /\ p <= n <=> (1 <= p /\ p <= n) /\ prime p
    proof
      cases;
      suppose prime p [case_hyp];
        ~(p = 0) [fact] by MATCH_MP PRIME_IMP_NZ, case_hyp;
        ~(p = 0) ==> (p <= n <=> 1 <= p /\ p <= n) [sufficient4] by ARITH_TAC, case_hyp;
        p <= n <=> 1 <= p /\ p <= n [sufficient3] by MATCH_MP_TAC, sufficient4, fact;
      qed by ASM_REWRITE_TAC [], case_hyp, sufficient3;
      suppose ~prime p [case_hyp2];
      qed by ASM_REWRITE_TAC [], case_hyp2;
    end;
  end;
  forall x. prime x /\ x <= n <=> (1 <= x /\ x <= n) /\ prime x [sufficient] by X_GEN_TAC `p:num`, sufficient2;
qed by REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_NUMSEG], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* An auxiliary zeta function that's analytic in the right halfplane.        *)
(* ------------------------------------------------------------------------- *)

let nearzeta = new_definition
 `nearzeta n s = infsum (from n)
                        (\m. (s - Cx(&1)) / Cx(&m) cpow s -
                              (Cx(&1) / Cx(&m) cpow (s - Cx(&1)) -
                               Cx(&1) / Cx(&(m+1)) cpow (s - Cx(&1))))`;;

(* ------------------------------------------------------------------------- *)
(* The actual zeta function, with analyticity of z_n(s) - 1/(s - 1)^{n-1}    *)
(* ------------------------------------------------------------------------- *)

let genzeta = new_definition
 `genzeta n s = if s = Cx(&1) then complex_derivative (nearzeta n) (Cx(&1))
                else (nearzeta n s + Cx(&1) / Cx(&n) cpow (s - Cx(&1))) /
                     (s - Cx(&1))`;;

let zeta = new_definition
 `zeta s = genzeta 1 s`;;

(* ------------------------------------------------------------------------- *)
(* Lemmas about convergence and analyticity of the series.                   *)
(* ------------------------------------------------------------------------- *)

let NEARZETA_BOUND_LEMMA = Miz3_inline.prove
 (`!s n. ~(n = 0) /\ &0 <= Re s + &1
         ==> norm((s - Cx(&1)) / Cx(&n) cpow s -
                  (Cx(&1) / Cx(&n) cpow (s - Cx(&1)) -
                   Cx(&1) / Cx(&(n + 1)) cpow (s - Cx(&1)))) <=
             norm(s * (s - Cx(&1)) / Cx(&n) cpow (s + Cx(&1)))`,
  ("@binding:100/pnt.ml:69:4:NEARZETA_BOUND_LEMMA:0", {miz|!s n. (~(n = 0) /\ &0 <= Re s + &1
==> norm
    ((s - Cx (&1)) / Cx (&n) cpow s -
     (Cx (&1) / Cx (&n) cpow (s - Cx (&1)) -
      Cx (&1) / Cx (&(n + 1)) cpow (s - Cx (&1)))) <=
    norm (s * (s - Cx (&1)) / Cx (&n) cpow (s + Cx (&1))))
proof
  let s be real^2;
  let n be num;
  assume ~(n = 0) /\ &0 <= Re s + &1 [hyp];
  ~(n = 0) [part] by MESON_TAC, hyp;
  &0 <= Re s + &1 [part2] by MESON_TAC, hyp;
  convex (segment [Cx (&n),Cx (&n) + Cx (&1)]) /\
  (forall i x.
       x IN segment [Cx (&n),Cx (&n) + Cx (&1)] /\ i <= 1
       ==> ((\z.
                 if i = 0
                 then Cx (&1) / z cpow (s - Cx (&1))
                 else if i = 1
                      then (Cx (&1) - s) / z cpow s
                      else s * (s - Cx (&1)) / z cpow (s + Cx (&1))) has_complex_derivative
            (if i + 1 = 0
             then Cx (&1) / x cpow (s - Cx (&1))
             else if i + 1 = 1
                  then (Cx (&1) - s) / x cpow s
                  else s * (s - Cx (&1)) / x cpow (s + Cx (&1))))
           (at x within segment [Cx (&n),Cx (&n) + Cx (&1)])) /\
  (forall x.
       x IN segment [Cx (&n),Cx (&n) + Cx (&1)]
       ==> norm (s * (s - Cx (&1)) / x cpow (s + Cx (&1))) <=
           norm (s * (s - Cx (&1)) / Cx (&n) cpow (s + Cx (&1)))) [first]
  proof
    (forall i x.
         x IN segment [Cx (&n),Cx (&n) + Cx (&1)] /\ i <= 1
         ==> ((\z.
                   if i = 0
                   then Cx (&1) / z cpow (s - Cx (&1))
                   else if i = 1
                        then (Cx (&1) - s) / z cpow s
                        else s * (s - Cx (&1)) / z cpow (s + Cx (&1))) has_complex_derivative
              (if i + 1 = 0
               then Cx (&1) / x cpow (s - Cx (&1))
               else if i + 1 = 1
                    then (Cx (&1) - s) / x cpow s
                    else s * (s - Cx (&1)) / x cpow (s + Cx (&1))))
             (at x within segment [Cx (&n),Cx (&n) + Cx (&1)])) /\
    (forall x.
         x IN segment [Cx (&n),Cx (&n) + Cx (&1)]
         ==> norm (s * (s - Cx (&1)) / x cpow (s + Cx (&1))) <=
             norm (s * (s - Cx (&1)) / Cx (&n) cpow (s + Cx (&1)))) [sufficient3]
    proof
      thus forall i x.
          x IN segment [Cx (&n),Cx (&n) + Cx (&1)] /\ i <= 1
          ==> ((\z.
                    if i = 0
                    then Cx (&1) / z cpow (s - Cx (&1))
                    else if i = 1
                         then (Cx (&1) - s) / z cpow s
                         else s * (s - Cx (&1)) / z cpow (s + Cx (&1))) has_complex_derivative
               (if i + 1 = 0
                then Cx (&1) / x cpow (s - Cx (&1))
                else if i + 1 = 1
                     then (Cx (&1) - s) / x cpow s
                     else s * (s - Cx (&1)) / x cpow (s + Cx (&1))))
              (at x within segment [Cx (&n),Cx (&n) + Cx (&1)])
      proof
        now [sufficient24]
          let i be num;
          let z be real^2;
          thus z IN segment [Cx (&n),Cx (&n) + Cx (&1)] /\ i <= 1
          ==> ((\z.
                    if i = 0
                    then Cx (&1) / z cpow (s - Cx (&1))
                    else if i = 1
                         then (Cx (&1) - s) / z cpow s
                         else s * (s - Cx (&1)) / z cpow (s + Cx (&1))) has_complex_derivative
               (if i + 1 = 0
                then Cx (&1) / z cpow (s - Cx (&1))
                else if i + 1 = 1
                     then (Cx (&1) - s) / z cpow s
                     else s * (s - Cx (&1)) / z cpow (s + Cx (&1))))
              (at z within segment [Cx (&n),Cx (&n) + Cx (&1)])
          proof
            assume z IN segment [Cx (&n),Cx (&n) + Cx (&1)] /\ i <= 1 [hyp8];
            (z IN segment [Cx (&n),Cx (&n) + Cx (&1)]) [part3] by MESON_TAC, hyp8;
            i <= 1 [part4] by MESON_TAC, hyp8;
            now [sufficient25]
              assume &0 < Re z [hyp9];
              assume ~(z = Cx (&0)) [hyp10];
              thus ((\z.
                    if i = 0
                    then Cx (&1) / z cpow (s - Cx (&1))
                    else if i = 1
                         then (Cx (&1) - s) / z cpow s
                         else s * (s - Cx (&1)) / z cpow (s + Cx (&1))) has_complex_derivative
               (if i + 1 = 0
                then Cx (&1) / z cpow (s - Cx (&1))
                else if i + 1 = 1
                     then (Cx (&1) - s) / z cpow s
                     else s * (s - Cx (&1)) / z cpow (s + Cx (&1))))
              (at z within segment [Cx (&n),Cx (&n) + Cx (&1)])
              proof
                ((\z.
                      if 0 = 0
                      then Cx (&1) / z cpow (s - Cx (&1))
                      else if 0 = 1
                           then (Cx (&1) - s) / z cpow s
                           else s * (s - Cx (&1)) / z cpow (s + Cx (&1))) has_complex_derivative
                 (if 0 + 1 = 0
                  then Cx (&1) / z cpow (s - Cx (&1))
                  else if 0 + 1 = 1
                       then (Cx (&1) - s) / z cpow s
                       else s * (s - Cx (&1)) / z cpow (s + Cx (&1))))
                (at z within segment [Cx (&n),Cx (&n) + Cx (&1)]) [first2]
                proof
                  ~(z = Cx (&0))
                  ==> ~(z cpow s = Cx (&0))
                  ==> (Cx (&0) * z cpow s / (if z = Cx (&0) then Cx (&0) else z) -
                       Cx (&1) *
                       Cx (&1) *
                       (s - Cx (&1)) *
                       z cpow s /
                       (if z = Cx (&0) then Cx (&0) else z) /
                       (if z = Cx (&0) then Cx (&0) else z)) /
                      (z cpow s / (if z = Cx (&0) then Cx (&0) else z) *
                       z cpow s / (if z = Cx (&0) then Cx (&0) else z)) =
                      (Cx (&1) - s) / z cpow s [sufficient30] by CONV_TAC COMPLEX_FIELD, part, part2, part3, hyp9;
                  (Cx (&0) * z cpow s / (if z = Cx (&0) then Cx (&0) else z) -
                   Cx (&1) *
                   Cx (&1) *
                   (s - Cx (&1)) *
                   z cpow s /
                   (if z = Cx (&0) then Cx (&0) else z) /
                   (if z = Cx (&0) then Cx (&0) else z)) /
                  (z cpow s / (if z = Cx (&0) then Cx (&0) else z) *
                   z cpow s / (if z = Cx (&0) then Cx (&0) else z)) =
                  (Cx (&1) - s) / z cpow s [sufficient29] by thenl_ (SUBGOAL_THEN `~(z cpow s = Cx(&0))` MP_TAC)
                    [ASM_REWRITE_TAC [CPOW_EQ_0]; UNDISCH_TAC `~(z = Cx(&0))`], part, part2, part3, hyp9, hyp10, sufficient30;
                  (Cx (&0) * z cpow (s - Cx (&1)) -
                   Cx (&1) * Cx (&1) * (s - Cx (&1)) * z cpow (s - Cx (&1) - Cx (&1))) /
                  (z cpow (s - Cx (&1))) pow 2 =
                  (Cx (&1) - s) / z cpow s [sufficient28] by SIMP_TAC [COMPLEX_POW_2; CPOW_ADD; CPOW_SUB; CPOW_N; COMPLEX_POW_1], part, part2, part3, hyp9, hyp10, sufficient29;
                  ((Im z = &0 ==> &0 < Re z) /\ ~(z cpow (s - Cx (&1)) = Cx (&0))) /\
                  (Cx (&0) * z cpow (s - Cx (&1)) -
                   Cx (&1) * Cx (&1) * (s - Cx (&1)) * z cpow (s - Cx (&1) - Cx (&1))) /
                  (z cpow (s - Cx (&1))) pow 2 =
                  (Cx (&1) - s) / z cpow s [sufficient27] by ASM_REWRITE_TAC [CPOW_EQ_0], part, part2, part3, hyp9, hyp10, sufficient28;
                  ((\z. Cx (&1) / z cpow (s - Cx (&1))) has_complex_derivative
                   (Cx (&1) - s) / z cpow s)
                  (at z within segment [Cx (&n),Cx (&n) + Cx (&1)]) [sufficient26] by COMPLEX_DIFF_TAC, part, part2, part3, hyp9, hyp10, sufficient27;
                qed by ASM_REWRITE_TAC [ARITH], part, part2, part3, hyp9, hyp10, sufficient26;
                ((\z.
                      if 1 = 0
                      then Cx (&1) / z cpow (s - Cx (&1))
                      else if 1 = 1
                           then (Cx (&1) - s) / z cpow s
                           else s * (s - Cx (&1)) / z cpow (s + Cx (&1))) has_complex_derivative
                 (if 1 + 1 = 0
                  then Cx (&1) / z cpow (s - Cx (&1))
                  else if 1 + 1 = 1
                       then (Cx (&1) - s) / z cpow s
                       else s * (s - Cx (&1)) / z cpow (s + Cx (&1))))
                (at z within segment [Cx (&n),Cx (&n) + Cx (&1)]) [second]
                proof
                  ~(z = Cx (&0))
                  ==> ~(z cpow s = Cx (&0))
                  ==> (Cx (&0) * z cpow s -
                       (Cx (&1) - s) *
                       Cx (&1) *
                       s *
                       z cpow s / (if z = Cx (&0) then Cx (&0) else z)) /
                      (z cpow s * z cpow s) =
                      s *
                      (s - Cx (&1)) / (z cpow s * (if z = Cx (&0) then Cx (&0) else z)) [sufficient35] by CONV_TAC COMPLEX_FIELD, part, part2, part3, hyp9;
                  (Cx (&0) * z cpow s -
                   (Cx (&1) - s) *
                   Cx (&1) *
                   s *
                   z cpow s / (if z = Cx (&0) then Cx (&0) else z)) /
                  (z cpow s * z cpow s) =
                  s * (s - Cx (&1)) / (z cpow s * (if z = Cx (&0) then Cx (&0) else z)) [sufficient34] by thenl_ (SUBGOAL_THEN `~(z cpow s = Cx(&0))` MP_TAC)
                    [ASM_REWRITE_TAC [CPOW_EQ_0]; UNDISCH_TAC `~(z = Cx(&0))`], part, part2, part3, hyp9, hyp10, sufficient35;
                  (Cx (&0) * z cpow s -
                   (Cx (&1) - s) * Cx (&1) * s * z cpow (s - Cx (&1))) /
                  (z cpow s) pow 2 =
                  s * (s - Cx (&1)) / z cpow (s + Cx (&1)) [sufficient33] by SIMP_TAC [COMPLEX_POW_2; CPOW_ADD; CPOW_SUB; CPOW_N; COMPLEX_POW_1], part, part2, part3, hyp9, hyp10, sufficient34;
                  ((Im z = &0 ==> &0 < Re z) /\ ~(z cpow s = Cx (&0))) /\
                  (Cx (&0) * z cpow s -
                   (Cx (&1) - s) * Cx (&1) * s * z cpow (s - Cx (&1))) /
                  (z cpow s) pow 2 =
                  s * (s - Cx (&1)) / z cpow (s + Cx (&1)) [sufficient32] by ASM_REWRITE_TAC [CPOW_EQ_0], part, part2, part3, hyp9, hyp10, sufficient33;
                  ((\z. (Cx (&1) - s) / z cpow s) has_complex_derivative
                   s * (s - Cx (&1)) / z cpow (s + Cx (&1)))
                  (at z within segment [Cx (&n),Cx (&n) + Cx (&1)]) [sufficient31] by COMPLEX_DIFF_TAC, part, part2, part3, hyp9, hyp10, sufficient32;
                qed by ASM_REWRITE_TAC [ARITH], part, part2, part3, hyp9, hyp10, sufficient31;
              qed by FIRST_X_ASSUM
                ((o) (DISJ_CASES_THEN SUBST_ALL_TAC)
                   (MATCH_MP (ARITH_RULE `i <= 1 ==> i = 0 \/ i = 1`))), part, part2, part3, part4, hyp9, hyp10, first2, second;
            end;
          qed by thenl_
            (then_
               (thenl_ (SUBGOAL_THEN `&0 < Re z` ASSUME_TAC)
                  [then_
                     (then_
                        (then_ (MATCH_MP_TAC RE_POS_SEGMENT)
                           (MAP_EVERY EXISTS_TAC
                              [`Cx(&n)`; `Cx(&n) + Cx(&1)`]))
                        (ASM_REWRITE_TAC
                           [RE_ADD; RE_CX; REAL_OF_NUM_ADD; REAL_OF_NUM_LT]))
                     ASM_ARITH_TAC;
                  ALL_TAC]) (SUBGOAL_THEN `~(z = Cx(&0))` ASSUME_TAC))
            [then_ (DISCH_THEN SUBST_ALL_TAC) (ASM_MESON_TAC [RE_CX; REAL_LT_REFL]);
            ALL_TAC], part, part2, part3, part4, sufficient25;
        end;
      qed by MAP_EVERY X_GEN_TAC [`i:num`; `z:complex`], part, part2, sufficient24;
      thus forall x.
          x IN segment [Cx (&n),Cx (&n) + Cx (&1)]
          ==> norm (s * (s - Cx (&1)) / x cpow (s + Cx (&1))) <=
              norm (s * (s - Cx (&1)) / Cx (&n) cpow (s + Cx (&1)))
      proof
        now [sufficient4]
          let z be real^2;
          thus z IN segment [Cx (&n),Cx (&n) + Cx (&1)]
          ==> norm (s * (s - Cx (&1)) / z cpow (s + Cx (&1))) <=
              norm (s * (s - Cx (&1)) / Cx (&n) cpow (s + Cx (&1)))
          proof
            assume (z IN segment [Cx (&n),Cx (&n) + Cx (&1)]) [hyp2];
            now [sufficient5]
              assume &0 < Re z [hyp3];
              assume ~(z = Cx (&0)) [hyp4];
              thus norm (s * (s - Cx (&1)) / z cpow (s + Cx (&1))) <=
              norm (s * (s - Cx (&1)) / Cx (&n) cpow (s + Cx (&1)))
              proof
                real z [fact]
                proof
                  exists a b. z IN segment [a,b] /\ real a /\ real b [sufficient23] by (MAP_EVERY EXISTS_TAC [`Cx(&n)`; `Cx(&n) + Cx(&1)`] THEN ASM_SIMP_TAC [REAL_CX; REAL_ADD]), part, part2, hyp2, hyp3, hyp4;
                qed by MATCH_MP_TAC REAL_SEGMENT, sufficient23;
                now [sufficient20]
                  let u be real;
                  assume &0 <= u [hyp5];
                  assume u <= &1 [hyp6];
                  assume z = (&1 - u) % Cx (&n) + u % (Cx (&n) + Cx (&1)) [hyp7];
                  thus &n <= Re z
                  proof
                    &0 <= u ==> &n <= (&1 - u) * &n + u * (&n + &1) [sufficient22] by REAL_ARITH_TAC, part, part2, hyp3, hyp4, fact, hyp6, hyp7;
                    &n <= (&1 - u) * &n + u * (&n + &1) [sufficient21] by MATCH_MP_TAC, sufficient22, hyp5;
                  qed by ASM_REWRITE_TAC [RE_CMUL; RE_ADD; RE_CX], part, part2, hyp3, hyp4, fact, hyp5, hyp6, hyp7, sufficient21;
                end;
                (exists u.
                     (&0 <= u /\ u <= &1) /\
                     z = (&1 - u) % Cx (&n) + u % (Cx (&n) + Cx (&1)))
                ==> &n <= Re z [sufficient19] by STRIP_TAC, part, part2, hyp3, hyp4, fact, sufficient20;
                z IN segment [Cx (&n),Cx (&n) + Cx (&1)] ==> &n <= Re z [sufficient18] by REWRITE_TAC [segment; IN_ELIM_THM], sufficient19;
                &n <= Re z [sufficient17] by MATCH_MP_TAC, sufficient18, hyp2;
                exp (log (&n)) <= exp (log (Re z)) [sufficient16] by ASM_SIMP_TAC [EXP_LOG; REAL_OF_NUM_LT; LT_NZ], part, part2, hyp2, hyp3, hyp4, fact, sufficient17;
                log (&n) <= log (Re z) [sufficient15] by ONCE_REWRITE_TAC [GSYM REAL_EXP_MONO_LE], sufficient16;
                &0 <= Re (s + Cx (&1)) /\ log (&n) <= log (Re z) [sufficient14] by ASM_REWRITE_TAC [RE_ADD; RE_CX], part, part2, hyp2, hyp3, hyp4, fact, sufficient15;
                Re (s + Cx (&1)) * log (&n) <= Re (s + Cx (&1)) * log (Re z) [sufficient13] by MATCH_MP_TAC REAL_LE_LMUL, sufficient14;
                exp (Re (s + Cx (&1)) * log (&n)) <=
                exp (Re (s + Cx (&1)) * log (Re z)) [sufficient12] by REWRITE_TAC [REAL_EXP_MONO_LE], sufficient13;
                norm (Cx (&n) cpow (s + Cx (&1))) <= norm (z cpow (s + Cx (&1))) [sufficient11] by ASM_SIMP_TAC [NORM_CPOW_REAL; REAL_CX; RE_CX; REAL_OF_NUM_LT; LT_NZ], part, part2, hyp2, hyp3, hyp4, fact, sufficient12;
                &0 < norm (Cx (&n) cpow (s + Cx (&1))) /\
                norm (Cx (&n) cpow (s + Cx (&1))) <= norm (z cpow (s + Cx (&1))) [sufficient10] by ASM_REWRITE_TAC [COMPLEX_NORM_NZ; CPOW_EQ_0; CX_INJ; REAL_OF_NUM_EQ], part, part2, hyp2, hyp3, hyp4, sufficient11;
                inv (norm (z cpow (s + Cx (&1)))) <=
                inv (norm (Cx (&n) cpow (s + Cx (&1)))) [sufficient9] by MATCH_MP_TAC REAL_LE_INV2, sufficient10;
                &0 <= norm s * norm (s - Cx (&1)) /\
                inv (norm (z cpow (s + Cx (&1)))) <=
                inv (norm (Cx (&n) cpow (s + Cx (&1)))) [sufficient8] by SIMP_TAC [REAL_LE_MUL; NORM_POS_LE], part, part2, hyp2, hyp3, hyp4, sufficient9;
                (norm s * norm (s - Cx (&1))) * inv (norm (z cpow (s + Cx (&1)))) <=
                (norm s * norm (s - Cx (&1))) * inv (norm (Cx (&n) cpow (s + Cx (&1)))) [sufficient7] by MATCH_MP_TAC REAL_LE_LMUL, sufficient8;
                norm s * norm (s - Cx (&1)) / norm (z cpow (s + Cx (&1))) <=
                norm s * norm (s - Cx (&1)) / norm (Cx (&n) cpow (s + Cx (&1))) [sufficient6] by REWRITE_TAC [real_div; REAL_MUL_ASSOC], sufficient7;
              qed by REWRITE_TAC [COMPLEX_NORM_MUL; COMPLEX_NORM_DIV; COMPLEX_NORM_POW], sufficient6;
            end;
          qed by thenl_
            (then_
               (thenl_ (SUBGOAL_THEN `&0 < Re z` ASSUME_TAC)
                  [then_
                     (then_
                        (then_ (MATCH_MP_TAC RE_POS_SEGMENT)
                           (MAP_EVERY EXISTS_TAC
                              [`Cx(&n)`; `Cx(&n) + Cx(&1)`]))
                        (ASM_REWRITE_TAC
                           [RE_ADD; RE_CX; REAL_OF_NUM_ADD; REAL_OF_NUM_LT]))
                     ASM_ARITH_TAC;
                  ALL_TAC]) (SUBGOAL_THEN `~(z = Cx(&0))` ASSUME_TAC))
            [then_ (DISCH_THEN SUBST_ALL_TAC) (ASM_MESON_TAC [RE_CX; REAL_LT_REFL]);
            ALL_TAC], part, part2, hyp2, sufficient5;
        end;
      qed by X_GEN_TAC `z:complex`, part, part2, sufficient4;
    end;
  qed by REWRITE_TAC [CONVEX_SEGMENT], sufficient3;
  (forall w z.
       w IN segment [Cx (&n),Cx (&n) + Cx (&1)] /\
       z IN segment [Cx (&n),Cx (&n) + Cx (&1)]
       ==> norm
           (Cx (&1) / z cpow (s - Cx (&1)) -
            vsum (0..1)
            (\i.
                 (if i = 0
                  then Cx (&1) / w cpow (s - Cx (&1))
                  else if i = 1
                       then (Cx (&1) - s) / w cpow s
                       else s * (s - Cx (&1)) / w cpow (s + Cx (&1))) *
                 (z - w) pow i / Cx (&(FACT i)))) <=
           norm (s * (s - Cx (&1)) / Cx (&n) cpow (s + Cx (&1))) *
           norm (z - w) pow 2 / &(FACT 1))
  ==> norm
      ((s - Cx (&1)) / Cx (&n) cpow s -
       (Cx (&1) / Cx (&n) cpow (s - Cx (&1)) -
        Cx (&1) / Cx (&(n + 1)) cpow (s - Cx (&1)))) <=
      norm (s * (s - Cx (&1)) / Cx (&n) cpow (s + Cx (&1))) [second2]
  proof
    Cx (&1) / (Cx (&n) + Cx (&1)) cpow (s - Cx (&1)) -
    (Cx (&1) / Cx (&n) cpow (s - Cx (&1)) +
     (Cx (&1) - s) / Cx (&n) cpow s * Cx (&1)) =
    (s - Cx (&1)) / Cx (&n) cpow s -
    (Cx (&1) / Cx (&n) cpow (s - Cx (&1)) -
     Cx (&1) / Cx (&(n + 1)) cpow (s - Cx (&1))) [sufficient48] by (REWRITE_TAC [GSYM REAL_OF_NUM_ADD; CX_ADD; complex_div] THEN CONV_TAC COMPLEX_RING), part, part2;
    norm
    (Cx (&1) / (Cx (&n) + Cx (&1)) cpow (s - Cx (&1)) -
     (Cx (&1) / Cx (&n) cpow (s - Cx (&1)) +
      (Cx (&1) - s) / Cx (&n) cpow s * Cx (&1))) =
    norm
    ((s - Cx (&1)) / Cx (&n) cpow s -
     (Cx (&1) / Cx (&n) cpow (s - Cx (&1)) -
      Cx (&1) / Cx (&(n + 1)) cpow (s - Cx (&1)))) [sufficient47] by AP_TERM_TAC, sufficient48;
    (<=)
    (norm
    (Cx (&1) / (Cx (&n) + Cx (&1)) cpow (s - Cx (&1)) -
     (Cx (&1) / Cx (&n) cpow (s - Cx (&1)) +
      (Cx (&1) - s) / Cx (&n) cpow s * Cx (&1)))) =
    (<=)
    (norm
    ((s - Cx (&1)) / Cx (&n) cpow s -
     (Cx (&1) / Cx (&n) cpow (s - Cx (&1)) -
      Cx (&1) / Cx (&(n + 1)) cpow (s - Cx (&1))))) [sufficient46] by AP_TERM_TAC, sufficient47;
    norm
    (Cx (&1) / (Cx (&n) + Cx (&1)) cpow (s - Cx (&1)) -
     (Cx (&1) / Cx (&n) cpow (s - Cx (&1)) +
      (Cx (&1) - s) / Cx (&n) cpow s * Cx (&1))) <=
    norm (s * (s - Cx (&1)) / Cx (&n) cpow (s + Cx (&1))) <=>
    norm
    ((s - Cx (&1)) / Cx (&n) cpow s -
     (Cx (&1) / Cx (&n) cpow (s - Cx (&1)) -
      Cx (&1) / Cx (&(n + 1)) cpow (s - Cx (&1)))) <=
    norm (s * (s - Cx (&1)) / Cx (&n) cpow (s + Cx (&1))) [sufficient45] by AP_THM_TAC, part, part2, sufficient46;
    norm
    (Cx (&1) / (Cx (&n) + Cx (&1)) cpow (s - Cx (&1)) -
     (Cx (&1) / Cx (&n) cpow (s - Cx (&1)) +
      (Cx (&1) - s) / Cx (&n) cpow s * Cx (&1))) <=
    norm (s * (s - Cx (&1)) / Cx (&n) cpow (s + Cx (&1)))
    ==> norm
        ((s - Cx (&1)) / Cx (&n) cpow s -
         (Cx (&1) / Cx (&n) cpow (s - Cx (&1)) -
          Cx (&1) / Cx (&(n + 1)) cpow (s - Cx (&1)))) <=
        norm (s * (s - Cx (&1)) / Cx (&n) cpow (s + Cx (&1))) [sufficient44] by MATCH_MP_TAC EQ_IMP, sufficient45;
    norm
    (Cx (&1) / (Cx (&n) + Cx (&1)) cpow (s - Cx (&1)) -
     (Cx (&1) / Cx (&n) cpow (s - Cx (&1)) +
      (Cx (&1) - s) / Cx (&n) cpow s * Cx (&1))) <=
    norm (s * (s - Cx (&1)) / Cx (&n) cpow (s + Cx (&1))) *
    abs (&1) pow 2 / &1
    ==> norm
        ((s - Cx (&1)) / Cx (&n) cpow s -
         (Cx (&1) / Cx (&n) cpow (s - Cx (&1)) -
          Cx (&1) / Cx (&(n + 1)) cpow (s - Cx (&1)))) <=
        norm (s * (s - Cx (&1)) / Cx (&n) cpow (s + Cx (&1))) [sufficient43] by REWRITE_TAC [REAL_ABS_NUM; REAL_POW_ONE; REAL_DIV_1; REAL_MUL_RID], sufficient44;
    norm
    (Cx (&1) / (Cx (&n) + Cx (&1)) cpow (s - Cx (&1)) -
     (Cx (&1) / Cx (&n) cpow (s - Cx (&1)) +
      (Cx (&1) - s) / Cx (&n) cpow s * Cx (&1) +
      vec 0)) <=
    norm (s * (s - Cx (&1)) / Cx (&n) cpow (s + Cx (&1))) *
    abs (&1) pow 2 / &1
    ==> norm
        ((s - Cx (&1)) / Cx (&n) cpow s -
         (Cx (&1) / Cx (&n) cpow (s - Cx (&1)) -
          Cx (&1) / Cx (&(n + 1)) cpow (s - Cx (&1)))) <=
        norm (s * (s - Cx (&1)) / Cx (&n) cpow (s + Cx (&1))) [sufficient42] by REWRITE_TAC [VECTOR_ADD_RID; COMPLEX_MUL_LID], sufficient43;
    (Cx (&n) IN segment [Cx (&n),Cx (&n) + Cx (&1)] /\
     Cx (&n) + Cx (&1) IN segment [Cx (&n),Cx (&n) + Cx (&1)]
     ==> norm
         (Cx (&1) / (Cx (&n) + Cx (&1)) cpow (s - Cx (&1)) -
          (Cx (&1) / Cx (&n) cpow (s - Cx (&1)) +
           (Cx (&1) - s) / Cx (&n) cpow s * ((Cx (&n) + Cx (&1)) - Cx (&n)) +
           vec 0)) <=
         norm (s * (s - Cx (&1)) / Cx (&n) cpow (s + Cx (&1))) *
         norm ((Cx (&n) + Cx (&1)) - Cx (&n)) pow 2 / &1)
    ==> norm
        ((s - Cx (&1)) / Cx (&n) cpow s -
         (Cx (&1) / Cx (&n) cpow (s - Cx (&1)) -
          Cx (&1) / Cx (&(n + 1)) cpow (s - Cx (&1)))) <=
        norm (s * (s - Cx (&1)) / Cx (&n) cpow (s + Cx (&1))) [sufficient41] by REWRITE_TAC [ENDS_IN_SEGMENT; COMPLEX_NORM_CX; COMPLEX_ADD_SUB], sufficient42;
    (forall w z.
         w IN segment [Cx (&n),Cx (&n) + Cx (&1)] /\
         z IN segment [Cx (&n),Cx (&n) + Cx (&1)]
         ==> norm
             (Cx (&1) / z cpow (s - Cx (&1)) -
              (Cx (&1) / w cpow (s - Cx (&1)) +
               (Cx (&1) - s) / w cpow s * (z - w) +
               vec 0)) <=
             norm (s * (s - Cx (&1)) / Cx (&n) cpow (s + Cx (&1))) *
             norm (z - w) pow 2 / &1)
    ==> norm
        ((s - Cx (&1)) / Cx (&n) cpow s -
         (Cx (&1) / Cx (&n) cpow (s - Cx (&1)) -
          Cx (&1) / Cx (&(n + 1)) cpow (s - Cx (&1)))) <=
        norm (s * (s - Cx (&1)) / Cx (&n) cpow (s + Cx (&1))) [sufficient40] by DISCH_THEN
      ((o) MP_TAC (SPECL [`Cx(&n)`; `Cx(&n) + Cx(&1)`])), part, part2, sufficient41;
    (forall w z.
         w IN segment [Cx (&n),Cx (&n) + Cx (&1)] /\
         z IN segment [Cx (&n),Cx (&n) + Cx (&1)]
         ==> norm
             (Cx (&1) / z cpow (s - Cx (&1)) -
              (Cx (&1) / w cpow (s - Cx (&1)) * (z - w) pow 0 / Cx (&1) +
               (Cx (&1) - s) / w cpow s * (z - w) pow 1 / Cx (&1) +
               vec 0)) <=
             norm (s * (s - Cx (&1)) / Cx (&n) cpow (s + Cx (&1))) *
             norm (z - w) pow 2 / &1)
    ==> norm
        ((s - Cx (&1)) / Cx (&n) cpow s -
         (Cx (&1) / Cx (&n) cpow (s - Cx (&1)) -
          Cx (&1) / Cx (&(n + 1)) cpow (s - Cx (&1)))) <=
        norm (s * (s - Cx (&1)) / Cx (&n) cpow (s + Cx (&1))) [sufficient39] by REWRITE_TAC [complex_pow; COMPLEX_POW_1; COMPLEX_DIV_1; COMPLEX_MUL_RID], sufficient40;
    (forall w z.
         w IN segment [Cx (&n),Cx (&n) + Cx (&1)] /\
         z IN segment [Cx (&n),Cx (&n) + Cx (&1)]
         ==> norm
             (Cx (&1) / z cpow (s - Cx (&1)) -
              (Cx (&1) / w cpow (s - Cx (&1)) *
               (z - w) pow 0 / Cx (&(FACT 0)) +
               (Cx (&1) - s) / w cpow s * (z - w) pow 1 / Cx (&(FACT 1)) +
               vec 0)) <=
             norm (s * (s - Cx (&1)) / Cx (&n) cpow (s + Cx (&1))) *
             norm (z - w) pow 2 / &(FACT 1))
    ==> norm
        ((s - Cx (&1)) / Cx (&n) cpow s -
         (Cx (&1) / Cx (&n) cpow (s - Cx (&1)) -
          Cx (&1) / Cx (&(n + 1)) cpow (s - Cx (&1)))) <=
        norm (s * (s - Cx (&1)) / Cx (&n) cpow (s + Cx (&1))) [sufficient38] by CONV_TAC NUM_REDUCE_CONV, part, part2, sufficient39;
    (forall w z.
         w IN segment [Cx (&n),Cx (&n) + Cx (&1)] /\
         z IN segment [Cx (&n),Cx (&n) + Cx (&1)]
         ==> norm
             (Cx (&1) / z cpow (s - Cx (&1)) -
              (if 0 IN {1}
               then if 1 IN {}
                    then vec 0
                    else (if 1 = 0
                          then Cx (&0) / w cpow (s - Cx (&0))
                          else (Cx (&1) - s) / w cpow s) *
                         (z - w) pow 1 / Cx (&(FACT 1)) +
                         vec 0
               else Cx (&1) / w cpow (s - Cx (&1)) *
                    (z - w) pow 0 / Cx (&(FACT 0)) +
                    (if 1 IN {}
                     then vec 0
                     else (if 1 = 0
                           then Cx (&0) / w cpow (s - Cx (&0))
                           else (Cx (&1) - s) / w cpow s) *
                          (z - w) pow 1 / Cx (&(FACT 1)) +
                          vec 0))) <=
             norm (s * (s - Cx (&1)) / Cx (&n) cpow (s + Cx (&1))) *
             norm (z - w) pow 2 / &(FACT 1))
    ==> norm
        ((s - Cx (&1)) / Cx (&n) cpow s -
         (Cx (&1) / Cx (&n) cpow (s - Cx (&1)) -
          Cx (&1) / Cx (&(n + 1)) cpow (s - Cx (&1)))) <=
        norm (s * (s - Cx (&1)) / Cx (&n) cpow (s + Cx (&1))) [sufficient37] by REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY; ARITH], sufficient38;
    (forall w z.
         w IN segment [Cx (&n),Cx (&n) + Cx (&1)] /\
         z IN segment [Cx (&n),Cx (&n) + Cx (&1)]
         ==> norm
             (Cx (&1) / z cpow (s - Cx (&1)) -
              vsum {0, 1}
              (\i.
                   (if i = 0
                    then Cx (&1) / w cpow (s - Cx (&1))
                    else if i = 1
                         then (Cx (&1) - s) / w cpow s
                         else s * (s - Cx (&1)) / w cpow (s + Cx (&1))) *
                   (z - w) pow i / Cx (&(FACT i)))) <=
             norm (s * (s - Cx (&1)) / Cx (&n) cpow (s + Cx (&1))) *
             norm (z - w) pow 2 / &(FACT 1))
    ==> norm
        ((s - Cx (&1)) / Cx (&n) cpow s -
         (Cx (&1) / Cx (&n) cpow (s - Cx (&1)) -
          Cx (&1) / Cx (&(n + 1)) cpow (s - Cx (&1)))) <=
        norm (s * (s - Cx (&1)) / Cx (&n) cpow (s + Cx (&1))) [sufficient36] by SIMP_TAC [VSUM_CLAUSES; FINITE_INSERT; FINITE_RULES], part, part2, sufficient37;
  qed by REWRITE_TAC [NUMSEG_CONV `0..1`], sufficient36;
  (convex (segment [Cx (&n),Cx (&n) + Cx (&1)]) /\
   (forall i x.
        x IN segment [Cx (&n),Cx (&n) + Cx (&1)] /\ i <= 1
        ==> ((\z.
                  if i = 0
                  then Cx (&1) / z cpow (s - Cx (&1))
                  else if i = 1
                       then (Cx (&1) - s) / z cpow s
                       else s * (s - Cx (&1)) / z cpow (s + Cx (&1))) has_complex_derivative
             (if i + 1 = 0
              then Cx (&1) / x cpow (s - Cx (&1))
              else if i + 1 = 1
                   then (Cx (&1) - s) / x cpow s
                   else s * (s - Cx (&1)) / x cpow (s + Cx (&1))))
            (at x within segment [Cx (&n),Cx (&n) + Cx (&1)])) /\
   (forall x.
        x IN segment [Cx (&n),Cx (&n) + Cx (&1)]
        ==> norm (s * (s - Cx (&1)) / x cpow (s + Cx (&1))) <=
            norm (s * (s - Cx (&1)) / Cx (&n) cpow (s + Cx (&1))))
   ==> (forall w z.
            w IN segment [Cx (&n),Cx (&n) + Cx (&1)] /\
            z IN segment [Cx (&n),Cx (&n) + Cx (&1)]
            ==> norm
                (Cx (&1) / z cpow (s - Cx (&1)) -
                 vsum (0..1)
                 (\i.
                      (if i = 0
                       then Cx (&1) / w cpow (s - Cx (&1))
                       else if i = 1
                            then (Cx (&1) - s) / w cpow s
                            else s * (s - Cx (&1)) / w cpow (s + Cx (&1))) *
                      (z - w) pow i / Cx (&(FACT i)))) <=
                norm (s * (s - Cx (&1)) / Cx (&n) cpow (s + Cx (&1))) *
                norm (z - w) pow 2 / &(FACT 1)))
  ==> norm
      ((s - Cx (&1)) / Cx (&n) cpow s -
       (Cx (&1) / Cx (&n) cpow (s - Cx (&1)) -
        Cx (&1) / Cx (&(n + 1)) cpow (s - Cx (&1)))) <=
      norm (s * (s - Cx (&1)) / Cx (&n) cpow (s + Cx (&1))) [sufficient2] by ANTS_TAC, part, part2, first, second2;
  (convex (segment [Cx (&n),Cx (&n) + Cx (&1)]) /\
   (forall i x.
        x IN segment [Cx (&n),Cx (&n) + Cx (&1)] /\ i <= 1
        ==> ((\n z.
                  if n = 0
                  then Cx (&1) / z cpow (s - Cx (&1))
                  else if n = 1
                       then (Cx (&1) - s) / z cpow s
                       else s * (s - Cx (&1)) / z cpow (s + Cx (&1)))
             i has_complex_derivative
             (\n z.
                  if n = 0
                  then Cx (&1) / z cpow (s - Cx (&1))
                  else if n = 1
                       then (Cx (&1) - s) / z cpow s
                       else s * (s - Cx (&1)) / z cpow (s + Cx (&1)))
             (i + 1)
             x)
            (at x within segment [Cx (&n),Cx (&n) + Cx (&1)])) /\
   (forall x.
        x IN segment [Cx (&n),Cx (&n) + Cx (&1)]
        ==> norm
            ((\n z.
                  if n = 0
                  then Cx (&1) / z cpow (s - Cx (&1))
                  else if n = 1
                       then (Cx (&1) - s) / z cpow s
                       else s * (s - Cx (&1)) / z cpow (s + Cx (&1)))
             (1 + 1)
            x) <=
            norm (s * (s - Cx (&1)) / Cx (&n) cpow (s + Cx (&1))))
   ==> (forall w z.
            w IN segment [Cx (&n),Cx (&n) + Cx (&1)] /\
            z IN segment [Cx (&n),Cx (&n) + Cx (&1)]
            ==> norm
                ((\n z.
                      if n = 0
                      then Cx (&1) / z cpow (s - Cx (&1))
                      else if n = 1
                           then (Cx (&1) - s) / z cpow s
                           else s * (s - Cx (&1)) / z cpow (s + Cx (&1)))
                 0
                 z -
                 vsum (0..1)
                 (\i.
                      (\n z.
                           if n = 0
                           then Cx (&1) / z cpow (s - Cx (&1))
                           else if n = 1
                                then (Cx (&1) - s) / z cpow s
                                else s *
                                     (s - Cx (&1)) / z cpow (s + Cx (&1)))
                      i
                      w *
                      (z - w) pow i / Cx (&(FACT i)))) <=
                norm (s * (s - Cx (&1)) / Cx (&n) cpow (s + Cx (&1))) *
                norm (z - w) pow (1 + 1) / &(FACT 1)))
  ==> norm
      ((s - Cx (&1)) / Cx (&n) cpow s -
       (Cx (&1) / Cx (&n) cpow (s - Cx (&1)) -
        Cx (&1) / Cx (&(n + 1)) cpow (s - Cx (&1)))) <=
      norm (s * (s - Cx (&1)) / Cx (&n) cpow (s + Cx (&1))) [sufficient] by REWRITE_TAC [ARITH], sufficient2;
qed by MP_TAC
  (ISPECL
     [`\n z. if n = 0 then Cx(&1) / z cpow (s - Cx(&1))
           else if n = 1 then (Cx(&1) - s) / z cpow s
           else s * (s - Cx(&1)) / z cpow (s + Cx(&1))`;
     `1`;
     `segment[Cx(&n),Cx(&n) + Cx(&1)]`;
     `norm(s * (s - Cx (&1)) / Cx(&n) cpow (s + Cx(&1)))`]
     COMPLEX_TAYLOR), part, part2, sufficient;
|miz}));;

let NORM_CPOW_LOWERBOUND = Miz3_inline.prove
 (`!m s n. &m <= Re s /\ ~(n = 0) ==> &n pow m <= norm(Cx(&n) cpow s)`,
  ("@binding:100/pnt.ml:137:4:NORM_CPOW_LOWERBOUND:0", {miz|forall m s n.
    &m <= Re s /\ ~(n = 0) ==> &n pow m <= norm (Cx (&n) cpow s)
proof
  let m be num;
  let s be real^2;
  let n be num;
  assume &m <= Re s /\ ~(n = 0) [hyp];
  exists y. &n pow m <= y /\ y <= exp (Re s * log (&n)) [sufficient2]
  proof
    take exp (&m * log (&n));
    thus &n pow m <= exp (&m * log (&n)) by ASM_SIMP_TAC [REAL_EXP_N; EXP_LOG; REAL_OF_NUM_LT; LT_NZ; REAL_LE_REFL], hyp;
    thus exp (&m * log (&n)) <= exp (Re s * log (&n))
    proof
      &1 <= &n [sufficient7] by (SIMP_TAC [REAL_OF_NUM_LE] THEN ASM_ARITH_TAC), hyp;
      exp (&0) <= exp (log (&n)) [sufficient6] by ASM_SIMP_TAC [REAL_EXP_0; EXP_LOG; REAL_OF_NUM_LT; LT_NZ], hyp, sufficient7;
      &0 <= log (&n) [sufficient5] by ONCE_REWRITE_TAC [GSYM REAL_EXP_MONO_LE], sufficient6;
      &m <= Re s /\ &0 <= log (&n) [sufficient4] by ASM_REWRITE_TAC [], hyp, sufficient5;
      &m * log (&n) <= Re s * log (&n) [sufficient3] by MATCH_MP_TAC REAL_LE_RMUL, sufficient4;
    qed by REWRITE_TAC [REAL_EXP_MONO_LE], sufficient3;
  end;
  &n pow m <= exp (Re s * log (&n)) [sufficient] by MATCH_MP_TAC REAL_LE_TRANS, sufficient2;
qed by ASM_SIMP_TAC [NORM_CPOW_REAL; REAL_CX; RE_CX; REAL_OF_NUM_LT; LT_NZ], hyp, sufficient;
|miz}));;

let ZETATERM_BOUND = Miz3_inline.prove
 (`!s n m. &m <= Re s /\ ~(n = 0)
           ==> norm(Cx(&1) / Cx(&n) cpow s) <= inv(&n pow m)`,
  ("@binding:100/pnt.ml:149:4:ZETATERM_BOUND:0", {miz|forall s n m.
    &m <= Re s /\ ~(n = 0)
    ==> norm (Cx (&1) / Cx (&n) cpow s) <= inv (&n pow m)
proof
  forall s n m.
      &m <= Re s /\ ~(n = 0)
      ==> inv (norm (Cx (&n) cpow s)) <= inv (&n pow m) [sufficient2]
  proof
    let s be real^2;
    let n m be num;
    assume &m <= Re s /\ ~(n = 0) [hyp];
    &0 < &n pow m /\ &n pow m <= norm (Cx (&n) cpow s) [sufficient3] by ASM_SIMP_TAC [REAL_POW_LT; NORM_CPOW_LOWERBOUND; REAL_OF_NUM_LT; LT_NZ], hyp;
  qed by MATCH_MP_TAC REAL_LE_INV2, sufficient3;
  forall s n m.
      &m <= Re s /\ ~(n = 0)
      ==> &1 / norm (Cx (&n) cpow s) <= inv (&n pow m) [sufficient] by REWRITE_TAC [real_div; REAL_MUL_LID], sufficient2;
qed by REWRITE_TAC [COMPLEX_NORM_DIV; COMPLEX_NORM_CX; REAL_ABS_NUM], sufficient;
|miz}));;

let ZETA_CONVERGES_LEMMA = Miz3_inline.prove
 (`!n s. &2 <= Re s ==> summable (from n) (\m. Cx(&1) / Cx(&m) cpow s)`,
  ("@binding:100/pnt.ml:157:4:ZETA_CONVERGES_LEMMA:0", {miz|!(n:num) (s:real^2).
    (real_le:real->real->bool) ((real_of_num:num->real) 2)
    ((Re:real^2->real) (s:real^2))
    ==> (summable:(num->bool)->(num->real^2)->bool)
        ((from:num->num->bool) (n:num))
        (\(m:num).
             (complex_div:real^2->real^2->real^2)
             ((Cx:real->real^2) ((real_of_num:num->real) 1))
             ((Cx:real->real^2) ((real_of_num:num->real) (m:num)) cpow
              (s:real^2))) [1]
proof
  let n be num;
  let s be real^2;
  assume real_le (real_of_num 2) (Re s) [2];
  ((\i. lift (real_inv (real_of_num i))) --> vec 0) sequentially [3]
    by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [SEQ_HARMONIC]),2;
  ((\i.
        (\x.
             lift (real_inv (real_sub (real_of_num x) (real_of_num 1))))
        (i + 1)) -->
   vec 0)
  sequentially [4]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [GSYM REAL_OF_NUM_ADD; REAL_ARITH (parse_term "(x + &1) - &1 = x")])),2,3;
  ?k.
      ((\i.
            (\x.
                 lift
                 (real_inv (real_sub (real_of_num x) (real_of_num 1))))
            (i + k)) -->
       vec 0)
      sequentially [5]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "1"))),2,4;
  ((\x. lift (real_inv (real_sub (real_of_num x) (real_of_num 1)))) -->
   vec 0)
  sequentially [6]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC SEQ_OFFSET_REV),2,5;
  (((\(n:num).
         (lift:real->real^1)
         ((real_inv:real->real)
         ((real_sub:real->real->real) ((real_of_num:num->real) (n:num))
         ((real_of_num:num->real) 1)))) -->
    (vec:num->real^1) 0)
   (sequentially:(num)net)
   ==> ((\(n:num).
             (vector_sub:real^1->real^1->real^1)
             ((lift:real->real^1)
             ((real_inv:real->real)
             ((real_sub:real->real->real)
              ((real_of_num:num->real) (n:num))
             ((real_of_num:num->real) 1))))
             ((lift:real->real^1)
             ((real_inv:real->real)
             ((real_sub:real->real->real)
              ((real_of_num:num->real) ((n:num) + 1))
             ((real_of_num:num->real) 1))))) sums
        (lift:real->real^1)
        ((real_inv:real->real)
        ((real_sub:real->real->real) ((real_of_num:num->real) (n:num))
        ((real_of_num:num->real) 1))))
       ((from:num->num->bool) (n:num)))
  ==> ((\(x:num).
            (vector_sub:real^1->real^1->real^1)
            ((lift:real->real^1)
            ((real_inv:real->real)
            ((real_sub:real->real->real)
             ((real_of_num:num->real) (x:num))
            ((real_of_num:num->real) 1))))
            ((lift:real->real^1)
            ((real_inv:real->real)
            ((real_sub:real->real->real)
             ((real_of_num:num->real) ((x:num) + 1))
            ((real_of_num:num->real) 1))))) sums
       (lift:real->real^1)
       ((real_inv:real->real)
       ((real_sub:real->real->real) ((real_of_num:num->real) (n:num))
       ((real_of_num:num->real) 1))))
      ((from:num->num->bool) (n:num)) [7]
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN MATCH_MP_TAC),2,6;
  (((\(n:num).
         (lift:real->real^1)
         ((real_inv:real->real)
         ((real_sub:real->real->real) ((real_of_num:num->real) (n:num))
         ((real_of_num:num->real) 1)))) -->
    (vec:num->real^1) 0)
   (sequentially:(num)net)
   ==> ((\(n:num).
             (vector_sub:real^1->real^1->real^1)
             ((\(n:num).
                   (lift:real->real^1)
                   ((real_inv:real->real)
                   ((real_sub:real->real->real)
                    ((real_of_num:num->real) (n:num))
                   ((real_of_num:num->real) 1))))
             (n:num))
             ((\(n:num).
                   (lift:real->real^1)
                   ((real_inv:real->real)
                   ((real_sub:real->real->real)
                    ((real_of_num:num->real) (n:num))
                   ((real_of_num:num->real) 1))))
             ((n:num) + 1))) sums
        (\(n:num).
             (lift:real->real^1)
             ((real_inv:real->real)
             ((real_sub:real->real->real)
              ((real_of_num:num->real) (n:num))
             ((real_of_num:num->real) 1))))
        (n:num))
       ((from:num->num->bool) (n:num)))
  ==> ((lift:real->real^1) o
       (\(n:num).
            (real_sub:real->real->real)
            ((real_inv:real->real)
            ((real_sub:real->real->real)
             ((real_of_num:num->real) (n:num))
            ((real_of_num:num->real) 1)))
            ((real_inv:real->real)
            ((real_sub:real->real->real)
             ((real_of_num:num->real) ((n:num) + 1))
            ((real_of_num:num->real) 1)))) sums
       (lift:real->real^1)
       ((real_inv:real->real)
       ((real_sub:real->real->real) ((real_of_num:num->real) (n:num))
       ((real_of_num:num->real) 1))))
      ((from:num->num->bool) (n:num)) [8]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [o_DEF; LIFT_SUB])),2,7;
  ((lift:real->real^1) o
   (\(n:num).
        (real_sub:real->real->real)
        ((real_inv:real->real)
        ((real_sub:real->real->real) ((real_of_num:num->real) (n:num))
        ((real_of_num:num->real) 1)))
        ((real_inv:real->real)
        ((real_sub:real->real->real)
         ((real_of_num:num->real) ((n:num) + 1))
        ((real_of_num:num->real) 1)))) sums
   (lift:real->real^1)
   ((real_inv:real->real)
   ((real_sub:real->real->real) ((real_of_num:num->real) (n:num))
   ((real_of_num:num->real) 1))))
  ((from:num->num->bool) (n:num)) [9] by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (ISPECL [parse_term "\\n. lift(inv(&n - &1))"; parse_term "n:num"]
     SERIES_DIFFS)),2,8;
  ?(l:real^1).
      ((lift:real->real^1) o
       (\(n:num).
            (real_sub:real->real->real)
            ((real_inv:real->real)
            ((real_sub:real->real->real)
             ((real_of_num:num->real) (n:num))
            ((real_of_num:num->real) 1)))
            ((real_inv:real->real)
            ((real_sub:real->real->real)
             ((real_of_num:num->real) ((n:num) + 1))
            ((real_of_num:num->real) 1)))) sums
       (l:real^1))
      ((from:num->num->bool) (n:num)) [10]
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "lift(inv(&n - &1))")),2,9;
  !m.
      2 <= m /\ n <= m
      ==> real_le
          (vector_norm
          (complex_div (Cx (real_of_num 1))
          (Cx (real_of_num m) cpow s)))
          (real_sub
           (real_inv (real_sub (real_of_num m) (real_of_num 1)))
          (real_inv (real_sub (real_of_num (m + 1)) (real_of_num 1)))) [11]
  proof
    let m be num;
    n <= m
    ==> 2 <= m
    ==> real_le
    (vector_norm
    (complex_div (Cx (real_of_num 1)) (Cx (real_of_num m) cpow s)))
    (real_sub (real_inv (real_sub (real_of_num m) (real_of_num 1)))
    (real_inv (real_sub (real_of_num (m + 1)) (real_of_num 1)))) [12]
    proof
      assume n <= m [13];
      assume 2 <= m [14];
      real_le (real_of_num 2) (Re s)
      ==> real_le (real_of_num 2) (real_of_num m)
      ==> real_le (real_of_num n) (real_of_num m)
      ==> real_lt (real_of_num 0) (real_of_num m) /\
          real_lt (real_of_num 0)
          (real_sub (real_of_num m) (real_of_num 1)) [15]
        from REAL_ARITH_TAC;
      real_le (real_of_num 2) (Re s)
      ==> 2 <= m
      ==> n <= m
      ==> real_lt (real_of_num 0) (real_of_num m) /\
          real_lt (real_of_num 0)
          (real_sub (real_of_num m) (real_of_num 1)) [16]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_LE]),15;
      real_lt (real_of_num 0) (real_of_num m) /\
      real_lt (real_of_num 0)
      (real_sub (real_of_num m) (real_of_num 1)) [17]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),2,14,13,16;
      real_lt (real_of_num 0)
      (real_mul (real_of_num m)
      (real_sub (real_of_num m) (real_of_num 1))) [18]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_MUL),2,14,13,17;
      ~(m = 0) [19]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_ARITH_TAC),2,14,13;
      real_le (real_of_num 2) (Re s) /\ ~(m = 0) [20]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),2,14,13,19;
      real_le (real_pow (real_of_num m) 2)
      (vector_norm (Cx (real_of_num m) cpow s)) [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC NORM_CPOW_LOWERBOUND),2,14,13,20;
      real_le
      (real_mul (real_of_num m)
      (real_sub (real_of_num m) (real_of_num 1)))
      (vector_norm (Cx (real_of_num m) cpow s)) [22]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "&n pow 2 <= x ==> &n * (&n - &1) <= x"))),2,14,13,21;
      real_lt (real_of_num 0)
      (real_mul (real_of_num m)
      (real_sub (real_of_num m) (real_of_num 1))) /\
      real_le
      (real_mul (real_of_num m)
      (real_sub (real_of_num m) (real_of_num 1)))
      (vector_norm (Cx (real_of_num m) cpow s)) [23]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),2,14,13,18,22;
      real_le (real_inv (vector_norm (Cx (real_of_num m) cpow s)))
      (real_inv
      (real_mul (real_of_num m)
      (real_sub (real_of_num m) (real_of_num 1)))) [24]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_INV2),2,14,13,23;
      real_le
      (real_div (real_of_num 1)
      (vector_norm (Cx (real_of_num m) cpow s)))
      (real_inv
      (real_mul (real_of_num m)
      (real_sub (real_of_num m) (real_of_num 1)))) [25]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [real_div; REAL_MUL_LID]),2,14,13,24;
      real_le
      (vector_norm
      (complex_div (Cx (real_of_num 1)) (Cx (real_of_num m) cpow s)))
      (real_inv
      (real_mul (real_of_num m)
      (real_sub (real_of_num m) (real_of_num 1)))) [26]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [COMPLEX_NORM_DIV; COMPLEX_NORM_CX; REAL_ABS_NUM]),2,14,13,25;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC
  [GSYM REAL_OF_NUM_ADD;
  REAL_OF_NUM_LE;
  REAL_FIELD
    (parse_term
       "&2 <= x ==> inv(x - &1) - inv((x + &1) - &1) = inv(x * (x - &1))")]),2,14,13,26;
  qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),2,12;
  !n'.
      2 <= n' /\ n <= n'
      ==> real_le
          (vector_norm
          (complex_div (Cx (real_of_num 1))
          (Cx (real_of_num n') cpow s)))
          (real_sub
           (real_inv (real_sub (real_of_num n') (real_of_num 1)))
          (real_inv (real_sub (real_of_num (n' + 1)) (real_of_num 1)))) [27]
    by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "m:num")),2,11;
  !(n':num).
      (n':num) >= 2 /\ (n':num) IN (from:num->num->bool) (n:num)
      ==> (real_le:real->real->bool)
          ((vector_norm:real^2->real)
          ((\(m:num).
                (complex_div:real^2->real^2->real^2)
                ((Cx:real->real^2) ((real_of_num:num->real) 1))
                ((Cx:real->real^2) ((real_of_num:num->real) (m:num)) cpow
                 (s:real^2)))
          (n':num)))
          ((\(n:num).
                (real_sub:real->real->real)
                ((real_inv:real->real)
                ((real_sub:real->real->real)
                 ((real_of_num:num->real) (n:num))
                ((real_of_num:num->real) 1)))
                ((real_inv:real->real)
                ((real_sub:real->real->real)
                 ((real_of_num:num->real) ((n:num) + 1))
                ((real_of_num:num->real) 1))))
          (n':num)) [28]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GE; IN_FROM])),2,27;
  ?(N:num).
      !(n':num).
          (n':num) >= (N:num) /\
          (n':num) IN (from:num->num->bool) (n:num)
          ==> (real_le:real->real->bool)
              ((vector_norm:real^2->real)
              ((\(m:num).
                    (complex_div:real^2->real^2->real^2)
                    ((Cx:real->real^2) ((real_of_num:num->real) 1))
                    ((Cx:real->real^2)
                     ((real_of_num:num->real) (m:num)) cpow
                     (s:real^2)))
              (n':num)))
              ((\(n:num).
                    (real_sub:real->real->real)
                    ((real_inv:real->real)
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real) (n:num))
                    ((real_of_num:num->real) 1)))
                    ((real_inv:real->real)
                    ((real_sub:real->real->real)
                     ((real_of_num:num->real) ((n:num) + 1))
                    ((real_of_num:num->real) 1))))
              (n':num)) [29]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "2"))),2,28;
  (?(l:real^1).
       ((lift:real->real^1) o
        (\(n:num).
             (real_sub:real->real->real)
             ((real_inv:real->real)
             ((real_sub:real->real->real)
              ((real_of_num:num->real) (n:num))
             ((real_of_num:num->real) 1)))
             ((real_inv:real->real)
             ((real_sub:real->real->real)
              ((real_of_num:num->real) ((n:num) + 1))
             ((real_of_num:num->real) 1)))) sums
        (l:real^1))
       ((from:num->num->bool) (n:num))) /\
  (?(N:num).
       !(n':num).
           (n':num) >= (N:num) /\
           (n':num) IN (from:num->num->bool) (n:num)
           ==> (real_le:real->real->bool)
               ((vector_norm:real^2->real)
               ((\(m:num).
                     (complex_div:real^2->real^2->real^2)
                     ((Cx:real->real^2) ((real_of_num:num->real) 1))
                     ((Cx:real->real^2)
                      ((real_of_num:num->real) (m:num)) cpow
                      (s:real^2)))
               (n':num)))
               ((\(n:num).
                     (real_sub:real->real->real)
                     ((real_inv:real->real)
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real) (n:num))
                     ((real_of_num:num->real) 1)))
                     ((real_inv:real->real)
                     ((real_sub:real->real->real)
                      ((real_of_num:num->real) ((n:num) + 1))
                     ((real_of_num:num->real) 1))))
               (n':num))) [30]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC)),2,10,29;
  ?(g:num->real).
      (?(l:real^1).
           ((lift:real->real^1) o (g:num->real) sums (l:real^1))
           ((from:num->num->bool) (n:num))) /\
      (?(N:num).
           !(n':num).
               (n':num) >= (N:num) /\
               (n':num) IN (from:num->num->bool) (n:num)
               ==> (real_le:real->real->bool)
                   ((vector_norm:real^2->real)
                   ((\(m:num).
                         (complex_div:real^2->real^2->real^2)
                         ((Cx:real->real^2)
                         ((real_of_num:num->real) 1))
                         ((Cx:real->real^2)
                          ((real_of_num:num->real) (m:num)) cpow
                          (s:real^2)))
                   (n':num)))
                   ((g:num->real) (n':num))) [31]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "\\n. inv(&n - &1) - inv(&(n + 1) - &1)"))),2,30;
  ?(l:real^2).
      ((\(m:num).
            (complex_div:real^2->real^2->real^2)
            ((Cx:real->real^2) ((real_of_num:num->real) 1))
            ((Cx:real->real^2) ((real_of_num:num->real) (m:num)) cpow
             (s:real^2))) sums
       (l:real^2))
      ((from:num->num->bool) (n:num)) [32]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC SERIES_COMPARISON),2,31;
qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [summable]),2,32;
|miz}));;

let ZETADIFF_CONVERGES = Miz3_inline.prove
 (`!n s. &0 < Re(s)
         ==> ((\m. Cx(&1) / Cx(&m) cpow s - Cx(&1) / Cx(&(m + 1)) cpow s)
              sums Cx(&1) / Cx(&n) cpow s) (from n)`,
  ("@binding:100/pnt.ml:182:4:ZETADIFF_CONVERGES:0", {miz|!n s. (((((==>) :bool->bool->bool)
  (((real_lt :real->real->bool)
    ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
   ((Re :real^2->real) (s :real^2))))
 (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
    (\(m :num).
     (((vector_sub :real^2->real^2->real^2)
       (((complex_div :real^2->real^2->real^2)
         ((Cx :real->real^2)
          ((real_of_num :num->real)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
        ((((cpow) :real^2->real^2->real^2)
          ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
         (s :real^2))))
      (((complex_div :real^2->real^2->real^2)
        ((Cx :real->real^2)
         ((real_of_num :num->real)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
       ((((cpow) :real^2->real^2->real^2)
         ((Cx :real->real^2)
          ((real_of_num :num->real)
           ((((+) :num->num->num) (m :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
        (s :real^2))))))
   (((complex_div :real^2->real^2->real^2)
     ((Cx :real->real^2)
      ((real_of_num :num->real)
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
    ((((cpow) :real^2->real^2->real^2)
      ((Cx :real->real^2) ((real_of_num :num->real) (n :num))))
     (s :real^2)))) ((from :num->num->bool) (n :num)))))
proof
  let n be num;
  let s be real^2;
  assume &0 < Re s [hyp];
  exists f.
      ((\x. f x - (\x. lift (&1 / norm (Cx (&x) cpow s))) x) --> vec 0)
      sequentially /\
      (f --> vec 0) sequentially [sufficient6]
  proof
    take \n. lift (&1 / exp (Re s * log (&n)));
    thus ((\x.
          (\n. lift (&1 / exp (Re s * log (&n)))) x -
          (\x. lift (&1 / norm (Cx (&x) cpow s))) x) -->
     vec 0)
    sequentially
    proof
      exists N.
          forall n.
              N <= n
              ==> lift (&1 / exp (Re s * log (&n))) -
                  lift (&1 / norm (Cx (&n) cpow s)) =
                  vec 0 [sufficient38]
      proof
        take 1;
        let n be num;
        assume 1 <= n [hyp5];
      qed by ASM_SIMP_TAC
        [NORM_CPOW_REAL; REAL_CX; RE_CX; REAL_OF_NUM_LT; VECTOR_SUB_REFL; LE_1], hyp5;
      eventually
      (\x.
           (\x.
                (\n. lift (&1 / exp (Re s * log (&n)))) x -
                (\x. lift (&1 / norm (Cx (&x) cpow s))) x)
           x =
           vec 0)
      sequentially [sufficient37] by REWRITE_TAC [EVENTUALLY_SEQUENTIALLY], sufficient38;
    qed by MATCH_MP_TAC LIM_EVENTUALLY, sufficient37;
    thus ((\n. lift (&1 / exp (Re s * log (&n)))) --> vec 0) sequentially
    proof
      exists g.
          eventually
          (\x. norm ((\n. lift (&1 / exp (Re s * log (&n)))) x) <= g x)
          sequentially /\
          ((\x. lift (g x)) --> vec 0) sequentially [sufficient7]
      proof
        take \n. &1 / (Re s * log (&n));
        thus eventually
        (\x.
             norm ((\n. lift (&1 / exp (Re s * log (&n)))) x) <=
             (\n. &1 / (Re s * log (&n))) x)
        sequentially
        proof
          exists N.
              forall n.
                  N <= n
                  ==> norm (lift (&1 / exp (Re s * log (&n)))) <=
                      &1 / (Re s * log (&n)) [sufficient31]
          proof
            take 2;
            let n be num;
            assume 2 <= n [hyp4];
            &0 < Re s * log (&n) [sufficient36] by ASM_SIMP_TAC
              [LOG_POS_LT;
              REAL_LT_MUL;
              REAL_OF_NUM_LT;
              ARITH_RULE `2 <= n ==> 1 < n`], hyp, hyp4;
            &0 < Re s * log (&n) /\
            (&0 <= Re s * log (&n)
             ==> &1 + Re s * log (&n) <= exp (Re s * log (&n))) [sufficient35] by REWRITE_TAC [REAL_EXP_LE_X], sufficient36;
            &0 < Re s * log (&n) /\ Re s * log (&n) <= exp (Re s * log (&n)) [sufficient34] by MATCH_MP_TAC
              (REAL_ARITH
                 `&0 < x /\ (&0 <= x ==> &1 + u <= v) ==> &0 < x /\ u <= v`), sufficient35;
            inv (exp (Re s * log (&n))) <= inv (Re s * log (&n)) [sufficient33] by MATCH_MP_TAC REAL_LE_INV2, sufficient34;
            abs (&1 / exp (Re s * log (&n))) <= &1 / (Re s * log (&n)) [sufficient32] by REWRITE_TAC [REAL_ABS_INV; REAL_ABS_EXP; real_div; REAL_MUL_LID], sufficient33;
          qed by REWRITE_TAC [NORM_LIFT], sufficient32;
        qed by REWRITE_TAC [EVENTUALLY_SEQUENTIALLY], sufficient31;
        thus ((\x. lift ((\n. &1 / (Re s * log (&n))) x)) --> vec 0) sequentially
        proof
          forall e.
              &0 < e
              ==> (exists N.
                       forall n.
                           N <= n
                           ==> dist (lift (&1 / (Re s * log (&n))),vec 0) < e) [sufficient8]
          proof
            let e be real;
            assume &0 < e [hyp2];
            (exists n. exp (inv (Re s * e)) < &n)
            ==> (exists N.
                     forall n.
                         N <= n ==> dist (lift (&1 / (Re s * log (&n))),vec 0) < e) [sufficient10]
            proof
              assume exists n. exp (inv (Re s * e)) < &n [given];
              consider N such that exp (inv (Re s * e)) < &N [given_fact] by MESON_TAC, given;
              take N + 2;
              let n be num;
              assume N + 2 <= n [hyp3];
              &0 < log (&n) [fact]
              proof
                N + 2 <= n ==> 1 < n [sufficient30] by ARITH_TAC, hyp, hyp2, given_fact;
                1 < n [sufficient29] by MATCH_MP_TAC, sufficient30, hyp3;
                &1 < &n [sufficient28] by REWRITE_TAC [REAL_OF_NUM_LT], sufficient29;
              qed by MATCH_MP_TAC LOG_POS_LT, sufficient28;
              exists y. exp (inv (Re s * e)) < y /\ y <= exp (log (&n)) [sufficient20]
              proof
                take &N;
                exists y. &N <= y /\ y <= exp (log (&n)) [sufficient22]
                proof
                  take &n;
                  &0 < &n [sufficient27] by (REWRITE_TAC [REAL_OF_NUM_LT] THEN ASM_ARITH_TAC), hyp, hyp2, given_fact, hyp3, fact;
                  exp (log (&n)) = &n [sufficient26] by MATCH_MP_TAC EXP_LOG, sufficient27;
                  &n = exp (log (&n)) [sufficient25] by CONV_TAC SYM_CONV, hyp, hyp2, given_fact, hyp3, fact, sufficient26;
                  &n <= exp (log (&n)) [sufficient24] by MATCH_MP_TAC REAL_EQ_IMP_LE, sufficient25;
                  N <= n /\ &n <= exp (log (&n)) [sufficient23] by ASM_SIMP_TAC [ARITH_RULE `N + 2 <= n ==> N <= n`], hyp, hyp2, given_fact, hyp3, fact, sufficient24;
                qed by ASM_SIMP_TAC [REAL_OF_NUM_LE], hyp, hyp2, given_fact, hyp3, fact, sufficient23;
                &N <= exp (log (&n)) [sufficient21] by MATCH_MP_TAC REAL_LE_TRANS, sufficient22;
              qed by ASM_REWRITE_TAC [], hyp, hyp2, given_fact, hyp3, fact, sufficient21;
              exp (inv (Re s * e)) < exp (log (&n)) [sufficient19] by MATCH_MP_TAC REAL_LTE_TRANS, sufficient20;
              exp (inv (Re s) / e) < exp (log (&n)) [sufficient18] by ASM_REWRITE_TAC [real_div; GSYM REAL_INV_MUL], hyp, hyp2, given_fact, hyp3, fact, sufficient19;
              inv (Re s) / e < log (&n) [sufficient17] by ONCE_REWRITE_TAC [GSYM REAL_EXP_MONO_LT], sufficient18;
              inv (Re s) < log (&n) * e [sufficient16] by ASM_SIMP_TAC [GSYM REAL_LT_LDIV_EQ], hyp, hyp2, given_fact, hyp3, fact, sufficient17;
              inv (Re s) < e * log (&n) [sufficient15] by ONCE_REWRITE_TAC [REAL_MUL_SYM], sufficient16;
              &1 * inv (Re s) / log (&n) < e [sufficient14] by ASM_SIMP_TAC [REAL_LT_LDIV_EQ; REAL_MUL_LID], hyp, hyp2, given_fact, hyp3, fact, sufficient15;
              &1 * inv (Re s) * inv (log (&n)) < e [sufficient13] by REWRITE_TAC [GSYM real_div], sufficient14;
              &1 / (Re s * log (&n)) < e [sufficient12] by REWRITE_TAC [real_div; REAL_INV_MUL], sufficient13;
              abs (&1 / (Re s * log (&n))) < e [sufficient11] by ASM_SIMP_TAC
                [REAL_ABS_DIV;
                REAL_ABS_NUM;
                REAL_ABS_MUL;
                REAL_ARITH `&0 < x ==> abs x = x`], hyp, hyp2, given_fact, hyp3, fact, sufficient12;
            qed by REWRITE_TAC [dist; VECTOR_SUB_RZERO; NORM_LIFT], sufficient11;
            (exists n. exp (inv (Re s * e)) < &n * &1)
            ==> (exists N.
                     forall n.
                         N <= n ==> dist (lift (&1 / (Re s * log (&n))),vec 0) < e) [sufficient9] by REWRITE_TAC [REAL_MUL_RID], sufficient10;
          qed by MP_TAC
            (SPEC `exp(inv(Re s * e))` (MATCH_MP REAL_ARCH REAL_LT_01)), hyp, hyp2, sufficient9;
        qed by REWRITE_TAC [LIM_SEQUENTIALLY], sufficient8;
      end;
    qed by MATCH_MP_TAC LIM_NULL_COMPARISON, sufficient7;
  end;
  ((\x. lift (&1 / norm (Cx (&x) cpow s))) --> vec 0) sequentially [sufficient5] by MATCH_MP_TAC LIM_TRANSFORM, sufficient6;
  ((\x. lift (norm ((\m. Cx (&1) / Cx (&m) cpow s) x))) --> vec 0)
  sequentially [sufficient4] by REWRITE_TAC [COMPLEX_NORM_DIV; COMPLEX_NORM_CX; REAL_ABS_NUM], sufficient5;
  ((\m. Cx (&1) / Cx (&m) cpow s) --> vec 0) sequentially [sufficient3] by ONCE_REWRITE_TAC [LIM_NULL_NORM], sufficient4;
  ((((==>) :bool->bool->bool)
    ((((==>) :bool->bool->bool)
      (((((-->) :(num->real^2)->real^2->(num)net->bool)
         (\(m :num).
          (((complex_div :real^2->real^2->real^2)
            ((Cx :real->real^2)
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((((cpow) :real^2->real^2->real^2)
             ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
            (s :real^2)))))
        ((vec :num->real^2) ((NUMERAL :num->num) (_0 :num))))
       (sequentially :(num)net)))
     (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
        (\(n :num).
         (((vector_sub :real^2->real^2->real^2)
           (((complex_div :real^2->real^2->real^2)
             ((Cx :real->real^2)
              ((real_of_num :num->real)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
            ((((cpow) :real^2->real^2->real^2)
              ((Cx :real->real^2) ((real_of_num :num->real) (n :num))))
             (s :real^2))))
          (((complex_div :real^2->real^2->real^2)
            ((Cx :real->real^2)
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((((cpow) :real^2->real^2->real^2)
             ((Cx :real->real^2)
              ((real_of_num :num->real)
               ((((+) :num->num->num) (n :num))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
            (s :real^2))))))
       (((complex_div :real^2->real^2->real^2)
         ((Cx :real->real^2)
          ((real_of_num :num->real)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
        ((((cpow) :real^2->real^2->real^2)
          ((Cx :real->real^2) ((real_of_num :num->real) (n :num))))
         (s :real^2)))) ((from :num->num->bool) (n :num)))))
   (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
      (\(m :num).
       (((vector_sub :real^2->real^2->real^2)
         (((complex_div :real^2->real^2->real^2)
           ((Cx :real->real^2)
            ((real_of_num :num->real)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
          ((((cpow) :real^2->real^2->real^2)
            ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
           (s :real^2))))
        (((complex_div :real^2->real^2->real^2)
          ((Cx :real->real^2)
           ((real_of_num :num->real)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
         ((((cpow) :real^2->real^2->real^2)
           ((Cx :real->real^2)
            ((real_of_num :num->real)
             ((((+) :num->num->num) (m :num))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
          (s :real^2))))))
     (((complex_div :real^2->real^2->real^2)
       ((Cx :real->real^2)
        ((real_of_num :num->real)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
      ((((cpow) :real^2->real^2->real^2)
        ((Cx :real->real^2) ((real_of_num :num->real) (n :num))))
       (s :real^2)))) ((from :num->num->bool) (n :num)))) [sufficient2] by DISCH_THEN MATCH_MP_TAC, hyp, sufficient3;
  ((((==>) :bool->bool->bool)
    ((((==>) :bool->bool->bool)
      (((((-->) :(num->real^2)->real^2->(num)net->bool)
         (\(m :num).
          (((complex_div :real^2->real^2->real^2)
            ((Cx :real->real^2)
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((((cpow) :real^2->real^2->real^2)
             ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
            (s :real^2)))))
        ((vec :num->real^2) ((NUMERAL :num->num) (_0 :num))))
       (sequentially :(num)net)))
     (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
        (\(n :num).
         (((vector_sub :real^2->real^2->real^2)
           ((\(m :num).
             (((complex_div :real^2->real^2->real^2)
               ((Cx :real->real^2)
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((((cpow) :real^2->real^2->real^2)
                ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
               (s :real^2)))) (n :num)))
          ((\(m :num).
            (((complex_div :real^2->real^2->real^2)
              ((Cx :real->real^2)
               ((real_of_num :num->real)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
             ((((cpow) :real^2->real^2->real^2)
               ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
              (s :real^2))))
           ((((+) :num->num->num) (n :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
       ((\(m :num).
         (((complex_div :real^2->real^2->real^2)
           ((Cx :real->real^2)
            ((real_of_num :num->real)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
          ((((cpow) :real^2->real^2->real^2)
            ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
           (s :real^2)))) (n :num))) ((from :num->num->bool) (n :num)))))
   (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
      (\(m :num).
       (((vector_sub :real^2->real^2->real^2)
         (((complex_div :real^2->real^2->real^2)
           ((Cx :real->real^2)
            ((real_of_num :num->real)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
          ((((cpow) :real^2->real^2->real^2)
            ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
           (s :real^2))))
        (((complex_div :real^2->real^2->real^2)
          ((Cx :real->real^2)
           ((real_of_num :num->real)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
         ((((cpow) :real^2->real^2->real^2)
           ((Cx :real->real^2)
            ((real_of_num :num->real)
             ((((+) :num->num->num) (m :num))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
          (s :real^2))))))
     (((complex_div :real^2->real^2->real^2)
       ((Cx :real->real^2)
        ((real_of_num :num->real)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
      ((((cpow) :real^2->real^2->real^2)
        ((Cx :real->real^2) ((real_of_num :num->real) (n :num))))
       (s :real^2)))) ((from :num->num->bool) (n :num)))) [sufficient] by REWRITE_TAC [CPOW_1; COMPLEX_DIV_1], sufficient2;
qed by MP_TAC
  (ISPECL [`\m. Cx(&1) / Cx(&m) cpow s`; `n:num`]
     SERIES_DIFFS), hyp, sufficient;
|miz}));;

let NEARZETA_CONVERGES_LEMMA = Miz3_inline.prove
 (`!n s. &1 <= Re s
         ==> ((\m. (s - Cx(&1)) / Cx(&m) cpow s -
                   (Cx(&1) / Cx(&m) cpow (s - Cx(&1)) -
                    Cx(&1) / Cx(&(m + 1)) cpow (s - Cx(&1))))
              sums nearzeta n s) (from n)`,
  ("@binding:100/pnt.ml:234:4:NEARZETA_CONVERGES_LEMMA:0", {miz|!n s. (((((==>) :bool->bool->bool)
  (((real_le :real->real->bool)
    ((real_of_num :num->real)
     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
   ((Re :real^2->real) (s :real^2))))
 (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
    (\(m :num).
     (((vector_sub :real^2->real^2->real^2)
       (((complex_div :real^2->real^2->real^2)
         (((vector_sub :real^2->real^2->real^2) (s :real^2))
          ((Cx :real->real^2)
           ((real_of_num :num->real)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
        ((((cpow) :real^2->real^2->real^2)
          ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
         (s :real^2))))
      (((vector_sub :real^2->real^2->real^2)
        (((complex_div :real^2->real^2->real^2)
          ((Cx :real->real^2)
           ((real_of_num :num->real)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
         ((((cpow) :real^2->real^2->real^2)
           ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
          (((vector_sub :real^2->real^2->real^2) (s :real^2))
           ((Cx :real->real^2)
            ((real_of_num :num->real)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))
       (((complex_div :real^2->real^2->real^2)
         ((Cx :real->real^2)
          ((real_of_num :num->real)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
        ((((cpow) :real^2->real^2->real^2)
          ((Cx :real->real^2)
           ((real_of_num :num->real)
            ((((+) :num->num->num) (m :num))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
         (((vector_sub :real^2->real^2->real^2) (s :real^2))
          ((Cx :real->real^2)
           ((real_of_num :num->real)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
   (((nearzeta :num->real^2->real^2) (n :num)) (s :real^2)))
  ((from :num->num->bool) (n :num)))))
proof
  let n be num;
  let s be real^2;
  assume &1 <= Re s [hyp];
  (((?) :((num->real)->bool)->bool)
   (\(g :num->real).
    ((((/\) :bool->bool->bool)
      (((?) :(real^1->bool)->bool)
       (\(l :real^1).
        (((((sums) :(num->real^1)->real^1->(num->bool)->bool)
           ((((o) :(real->real^1)->(num->real)->num->real^1)
             (lift :real->real^1)) (g :num->real))) (l :real^1))
         ((from :num->num->bool) (n :num))))))
     (((?) :(num->bool)->bool)
      (\(N :num).
       (((!) :(num->bool)->bool)
        (\(n' :num).
         ((((==>) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             ((((>=) :num->num->bool) (n' :num)) (N :num)))
            ((((IN) :num->(num->bool)->bool) (n' :num))
             ((from :num->num->bool) (n :num)))))
          (((real_le :real->real->bool)
            ((vector_norm :real^2->real)
             ((\(m :num).
               (((vector_sub :real^2->real^2->real^2)
                 (((complex_div :real^2->real^2->real^2)
                   (((vector_sub :real^2->real^2->real^2) (s :real^2))
                    ((Cx :real->real^2)
                     ((real_of_num :num->real)
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                  ((((cpow) :real^2->real^2->real^2)
                    ((Cx :real->real^2)
                     ((real_of_num :num->real) (m :num)))) (s :real^2))))
                (((vector_sub :real^2->real^2->real^2)
                  (((complex_div :real^2->real^2->real^2)
                    ((Cx :real->real^2)
                     ((real_of_num :num->real)
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                   ((((cpow) :real^2->real^2->real^2)
                     ((Cx :real->real^2)
                      ((real_of_num :num->real) (m :num))))
                    (((vector_sub :real^2->real^2->real^2) (s :real^2))
                     ((Cx :real->real^2)
                      ((real_of_num :num->real)
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                 (((complex_div :real^2->real^2->real^2)
                   ((Cx :real->real^2)
                    ((real_of_num :num->real)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((((cpow) :real^2->real^2->real^2)
                    ((Cx :real->real^2)
                     ((real_of_num :num->real)
                      ((((+) :num->num->num) (m :num))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                   (((vector_sub :real^2->real^2->real^2) (s :real^2))
                    ((Cx :real->real^2)
                     ((real_of_num :num->real)
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))))
              (n' :num)))) ((g :num->real) (n' :num))))))))))) [sufficient3]
  proof
    take \m. norm (s * (s - Cx (&1)) / Cx (&m) cpow (s + Cx (&1)));
    thus (((?) :(real^1->bool)->bool)
     (\(l :real^1).
      (((((sums) :(num->real^1)->real^1->(num->bool)->bool)
         ((((o) :(real->real^1)->(num->real)->num->real^1)
           (lift :real->real^1))
          (\(m :num).
           ((vector_norm :real^2->real)
            (((complex_mul :real^2->real^2->real^2) (s :real^2))
             (((complex_div :real^2->real^2->real^2)
               (((vector_sub :real^2->real^2->real^2) (s :real^2))
                ((Cx :real->real^2)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
              ((((cpow) :real^2->real^2->real^2)
                ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
               (((vector_add :real^2->real^2->real^2) (s :real^2))
                ((Cx :real->real^2)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))))))
        (l :real^1)) ((from :num->num->bool) (n :num)))))
    proof
      (((summable :(num->bool)->(num->real^1)->bool)
        ((from :num->num->bool) (n :num)))
       (\(m :num).
        ((lift :real->real^1)
         (((($) :real^2->num->real)
           (((complex_mul :real^2->real^2->real^2)
             (((complex_mul :real^2->real^2->real^2)
               ((Cx :real->real^2) ((vector_norm :real^2->real) (s :real^2))))
              ((Cx :real->real^2)
               ((vector_norm :real^2->real)
                (((vector_sub :real^2->real^2->real^2) (s :real^2))
                 ((Cx :real->real^2)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
            (((complex_div :real^2->real^2->real^2)
              ((Cx :real->real^2)
               ((real_of_num :num->real)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
             ((((cpow) :real^2->real^2->real^2)
               ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
              ((Cx :real->real^2)
               (((real_add :real->real->real)
                 ((Re :real^2->real) (s :real^2)))
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))) [first]
      proof
        &1 <= Re s ==> &2 <= Re s + &1 [sufficient9] by REAL_ARITH_TAC;
        &2 <= Re s + &1 [sufficient8] by MATCH_MP_TAC, sufficient9, hyp;
        &2 <= Re (Cx (Re s + &1)) [sufficient7] by REWRITE_TAC [RE_CX], sufficient8;
        (((summable :(num->bool)->(num->real^2)->bool)
          ((from :num->num->bool) (n :num)))
         (\(m :num).
          (((complex_div :real^2->real^2->real^2)
            ((Cx :real->real^2)
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((((cpow) :real^2->real^2->real^2)
             ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
            ((Cx :real->real^2)
             (((real_add :real->real->real) ((Re :real^2->real) (s :real^2)))
              ((real_of_num :num->real)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))) [sufficient6] by MATCH_MP_TAC ZETA_CONVERGES_LEMMA, sufficient7;
        (((summable :(num->bool)->(num->real^2)->bool)
          ((from :num->num->bool) (n :num)))
         (\(m :num).
          (((complex_mul :real^2->real^2->real^2)
            (((complex_mul :real^2->real^2->real^2)
              ((Cx :real->real^2) ((vector_norm :real^2->real) (s :real^2))))
             ((Cx :real->real^2)
              ((vector_norm :real^2->real)
               (((vector_sub :real^2->real^2->real^2) (s :real^2))
                ((Cx :real->real^2)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
           (((complex_div :real^2->real^2->real^2)
             ((Cx :real->real^2)
              ((real_of_num :num->real)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
            ((((cpow) :real^2->real^2->real^2)
              ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
             ((Cx :real->real^2)
              (((real_add :real->real->real) ((Re :real^2->real) (s :real^2)))
               ((real_of_num :num->real)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))) [sufficient5] by MATCH_MP_TAC SUMMABLE_COMPLEX_LMUL, sufficient6;
        ((((/\) :bool->bool->bool)
          (((summable :(num->bool)->(num->real^2)->bool)
            ((from :num->num->bool) (n :num)))
           (\(m :num).
            (((complex_mul :real^2->real^2->real^2)
              (((complex_mul :real^2->real^2->real^2)
                ((Cx :real->real^2) ((vector_norm :real^2->real) (s :real^2))))
               ((Cx :real->real^2)
                ((vector_norm :real^2->real)
                 (((vector_sub :real^2->real^2->real^2) (s :real^2))
                  ((Cx :real->real^2)
                   ((real_of_num :num->real)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
             (((complex_div :real^2->real^2->real^2)
               ((Cx :real->real^2)
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((((cpow) :real^2->real^2->real^2)
                ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
               ((Cx :real->real^2)
                (((real_add :real->real->real)
                  ((Re :real^2->real) (s :real^2)))
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
         ((((/\) :bool->bool->bool)
           ((((<=) :num->num->bool)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          ((((<=) :num->num->bool)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
           ((dimindex :(2->bool)->num) (UNIV :2->bool))))) [sufficient4] by REWRITE_TAC [DIMINDEX_2; ARITH], sufficient5;
      qed by MATCH_MP_TAC SUMMABLE_COMPONENT, sufficient4;
      ((((==>) :bool->bool->bool)
        (((summable :(num->bool)->(num->real^1)->bool)
          ((from :num->num->bool) (n :num)))
         (\(m :num).
          ((lift :real->real^1)
           (((($) :real^2->num->real)
             (((complex_mul :real^2->real^2->real^2)
               (((complex_mul :real^2->real^2->real^2)
                 ((Cx :real->real^2)
                  ((vector_norm :real^2->real) (s :real^2))))
                ((Cx :real->real^2)
                 ((vector_norm :real^2->real)
                  (((vector_sub :real^2->real^2->real^2) (s :real^2))
                   ((Cx :real->real^2)
                    ((real_of_num :num->real)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
              (((complex_div :real^2->real^2->real^2)
                ((Cx :real->real^2)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((((cpow) :real^2->real^2->real^2)
                 ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
                ((Cx :real->real^2)
                 (((real_add :real->real->real)
                   ((Re :real^2->real) (s :real^2)))
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
       (((?) :(real^1->bool)->bool)
        (\(l :real^1).
         (((((sums) :(num->real^1)->real^1->(num->bool)->bool)
            ((((o) :(real->real^1)->(num->real)->num->real^1)
              (lift :real->real^1))
             (\(m :num).
              ((vector_norm :real^2->real)
               (((complex_mul :real^2->real^2->real^2) (s :real^2))
                (((complex_div :real^2->real^2->real^2)
                  (((vector_sub :real^2->real^2->real^2) (s :real^2))
                   ((Cx :real->real^2)
                    ((real_of_num :num->real)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 ((((cpow) :real^2->real^2->real^2)
                   ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
                  (((vector_add :real^2->real^2->real^2) (s :real^2))
                   ((Cx :real->real^2)
                    ((real_of_num :num->real)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))))))
           (l :real^1)) ((from :num->num->bool) (n :num)))))) [second]
      proof
        (((?) :(num->bool)->bool)
         (\(N :num).
          (((!) :(num->bool)->bool)
           (\(n' :num).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((<=) :num->num->bool) (N :num)) (n' :num)))
               ((((IN) :num->(num->bool)->bool) (n' :num))
                ((from :num->num->bool) (n :num)))))
             ((((=) :real^1->real^1->bool)
               ((\(m :num).
                 ((lift :real->real^1)
                  (((($) :real^2->num->real)
                    (((complex_mul :real^2->real^2->real^2)
                      (((complex_mul :real^2->real^2->real^2)
                        ((Cx :real->real^2)
                         ((vector_norm :real^2->real) (s :real^2))))
                       ((Cx :real->real^2)
                        ((vector_norm :real^2->real)
                         (((vector_sub :real^2->real^2->real^2) (s :real^2))
                          ((Cx :real->real^2)
                           ((real_of_num :num->real)
                            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
                     (((complex_div :real^2->real^2->real^2)
                       ((Cx :real->real^2)
                        ((real_of_num :num->real)
                         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                      ((((cpow) :real^2->real^2->real^2)
                        ((Cx :real->real^2)
                         ((real_of_num :num->real) (m :num))))
                       ((Cx :real->real^2)
                        (((real_add :real->real->real)
                          ((Re :real^2->real) (s :real^2)))
                         ((real_of_num :num->real)
                          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                (n' :num)))
              (((((o) :(real->real^1)->(num->real)->num->real^1)
                 (lift :real->real^1))
                (\(m :num).
                 ((vector_norm :real^2->real)
                  (((complex_mul :real^2->real^2->real^2) (s :real^2))
                   (((complex_div :real^2->real^2->real^2)
                     (((vector_sub :real^2->real^2->real^2) (s :real^2))
                      ((Cx :real->real^2)
                       ((real_of_num :num->real)
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                    ((((cpow) :real^2->real^2->real^2)
                      ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
                     (((vector_add :real^2->real^2->real^2) (s :real^2))
                      ((Cx :real->real^2)
                       ((real_of_num :num->real)
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
               (n' :num)))))))) [sufficient12]
        proof
          take 1;
          now [sufficient13]
            let m be num;
            thus ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((<=) :num->num->bool)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (m :num)))
               ((((IN) :num->(num->bool)->bool) (m :num))
                ((from :num->num->bool) (n :num)))))
             ((((=) :real^1->real^1->bool)
               ((\(m :num).
                 ((lift :real->real^1)
                  (((($) :real^2->num->real)
                    (((complex_mul :real^2->real^2->real^2)
                      (((complex_mul :real^2->real^2->real^2)
                        ((Cx :real->real^2)
                         ((vector_norm :real^2->real) (s :real^2))))
                       ((Cx :real->real^2)
                        ((vector_norm :real^2->real)
                         (((vector_sub :real^2->real^2->real^2) (s :real^2))
                          ((Cx :real->real^2)
                           ((real_of_num :num->real)
                            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
                     (((complex_div :real^2->real^2->real^2)
                       ((Cx :real->real^2)
                        ((real_of_num :num->real)
                         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                      ((((cpow) :real^2->real^2->real^2)
                        ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
                       ((Cx :real->real^2)
                        (((real_add :real->real->real)
                          ((Re :real^2->real) (s :real^2)))
                         ((real_of_num :num->real)
                          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))) (m :num)))
              (((((o) :(real->real^1)->(num->real)->num->real^1)
                 (lift :real->real^1))
                (\(m :num).
                 ((vector_norm :real^2->real)
                  (((complex_mul :real^2->real^2->real^2) (s :real^2))
                   (((complex_div :real^2->real^2->real^2)
                     (((vector_sub :real^2->real^2->real^2) (s :real^2))
                      ((Cx :real->real^2)
                       ((real_of_num :num->real)
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                    ((((cpow) :real^2->real^2->real^2)
                      ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
                     (((vector_add :real^2->real^2->real^2) (s :real^2))
                      ((Cx :real->real^2)
                       ((real_of_num :num->real)
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
               (m :num))))
            proof
              1 <= m /\ n <= m
              ==> lift
                  (((Cx (norm s) * Cx (norm (s - Cx (&1)))) *
                    Cx (&1) / Cx (&m) cpow Cx (Re s + &1))$
                   1) =
                  lift (norm (s * (s - Cx (&1)) / Cx (&m) cpow (s + Cx (&1)))) [sufficient14]
              proof
                assume 1 <= m /\ n <= m [hyp2];
                Re (inv (Cx (&m) cpow Cx (Re s + &1))) =
                inv (norm (Cx (&m) cpow (s + Cx (&1)))) [sufficient20] by (ASM_SIMP_TAC
                  [NORM_CPOW_REAL; CPOW_REAL_REAL; REAL_CX; RE_CX; REAL_OF_NUM_LT; LE_1] THEN REWRITE_TAC [GSYM CX_INV; RE_CX; RE_ADD]), hyp, hyp2;
                norm (s - Cx (&1)) * Re (inv (Cx (&m) cpow Cx (Re s + &1))) =
                norm (s - Cx (&1)) * inv (norm (Cx (&m) cpow (s + Cx (&1)))) [sufficient19] by AP_TERM_TAC, sufficient20;
                norm s * norm (s - Cx (&1)) * Re (inv (Cx (&m) cpow Cx (Re s + &1))) =
                norm s * norm (s - Cx (&1)) * inv (norm (Cx (&m) cpow (s + Cx (&1)))) [sufficient18] by AP_TERM_TAC, sufficient19;
                norm s *
                norm (s - Cx (&1)) *
                &1 *
                Re (inv (Cx (&m) cpow Cx (Re s + &1))) =
                norm (s * (s - Cx (&1)) * inv (Cx (&m) cpow (s + Cx (&1)))) [sufficient17] by REWRITE_TAC [COMPLEX_NORM_MUL; REAL_MUL_LID; COMPLEX_NORM_INV], sufficient18;
                Re
                ((Cx (norm s) * Cx (norm (s - Cx (&1)))) *
                 Cx (&1) / Cx (&m) cpow Cx (Re s + &1)) =
                norm (s * (s - Cx (&1)) / Cx (&m) cpow (s + Cx (&1))) [sufficient16] by REWRITE_TAC [GSYM COMPLEX_MUL_ASSOC; RE_MUL_CX; complex_div], sufficient17;
                ((Cx (norm s) * Cx (norm (s - Cx (&1)))) *
                 Cx (&1) / Cx (&m) cpow Cx (Re s + &1))$
                1 =
                norm (s * (s - Cx (&1)) / Cx (&m) cpow (s + Cx (&1))) [sufficient15] by REWRITE_TAC [GSYM RE_DEF], sufficient16;
              qed by AP_TERM_TAC, sufficient15;
            qed by REWRITE_TAC [IN_FROM; o_THM], sufficient14;
          end;
        qed by X_GEN_TAC (parse_term "m:num"), hyp, sufficient13;
        ((((=) :bool->bool->bool)
          (((summable :(num->bool)->(num->real^1)->bool)
            ((from :num->num->bool) (n :num)))
           (\(m :num).
            ((lift :real->real^1)
             (((($) :real^2->num->real)
               (((complex_mul :real^2->real^2->real^2)
                 (((complex_mul :real^2->real^2->real^2)
                   ((Cx :real->real^2)
                    ((vector_norm :real^2->real) (s :real^2))))
                  ((Cx :real->real^2)
                   ((vector_norm :real^2->real)
                    (((vector_sub :real^2->real^2->real^2) (s :real^2))
                     ((Cx :real->real^2)
                      ((real_of_num :num->real)
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
                (((complex_div :real^2->real^2->real^2)
                  ((Cx :real->real^2)
                   ((real_of_num :num->real)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((cpow) :real^2->real^2->real^2)
                   ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
                  ((Cx :real->real^2)
                   (((real_add :real->real->real)
                     ((Re :real^2->real) (s :real^2)))
                    ((real_of_num :num->real)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
         (((summable :(num->bool)->(num->real^1)->bool)
           ((from :num->num->bool) (n :num)))
          ((((o) :(real->real^1)->(num->real)->num->real^1)
            (lift :real->real^1))
           (\(m :num).
            ((vector_norm :real^2->real)
             (((complex_mul :real^2->real^2->real^2) (s :real^2))
              (((complex_div :real^2->real^2->real^2)
                (((vector_sub :real^2->real^2->real^2) (s :real^2))
                 ((Cx :real->real^2)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
               ((((cpow) :real^2->real^2->real^2)
                 ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
                (((vector_add :real^2->real^2->real^2) (s :real^2))
                 ((Cx :real->real^2)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))))))) [sufficient11] by MATCH_MP_TAC SUMMABLE_IFF_EVENTUALLY, sufficient12;
        ((((==>) :bool->bool->bool)
          (((summable :(num->bool)->(num->real^1)->bool)
            ((from :num->num->bool) (n :num)))
           (\(m :num).
            ((lift :real->real^1)
             (((($) :real^2->num->real)
               (((complex_mul :real^2->real^2->real^2)
                 (((complex_mul :real^2->real^2->real^2)
                   ((Cx :real->real^2)
                    ((vector_norm :real^2->real) (s :real^2))))
                  ((Cx :real->real^2)
                   ((vector_norm :real^2->real)
                    (((vector_sub :real^2->real^2->real^2) (s :real^2))
                     ((Cx :real->real^2)
                      ((real_of_num :num->real)
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
                (((complex_div :real^2->real^2->real^2)
                  ((Cx :real->real^2)
                   ((real_of_num :num->real)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((cpow) :real^2->real^2->real^2)
                   ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
                  ((Cx :real->real^2)
                   (((real_add :real->real->real)
                     ((Re :real^2->real) (s :real^2)))
                    ((real_of_num :num->real)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
         (((summable :(num->bool)->(num->real^1)->bool)
           ((from :num->num->bool) (n :num)))
          ((((o) :(real->real^1)->(num->real)->num->real^1)
            (lift :real->real^1))
           (\(m :num).
            ((vector_norm :real^2->real)
             (((complex_mul :real^2->real^2->real^2) (s :real^2))
              (((complex_div :real^2->real^2->real^2)
                (((vector_sub :real^2->real^2->real^2) (s :real^2))
                 ((Cx :real->real^2)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
               ((((cpow) :real^2->real^2->real^2)
                 ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
                (((vector_add :real^2->real^2->real^2) (s :real^2))
                 ((Cx :real->real^2)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))))))) [sufficient10] by MATCH_MP_TAC EQ_IMP, sufficient11;
      qed by REWRITE_TAC [GSYM summable], sufficient10;
    qed by SUBGOAL_THEN
      (parse_term
         "summable (from n)\n     (\\m. lift(((Cx (norm s) * Cx (norm (s - Cx (&1)))) *\n                Cx (&1) / Cx (&m) cpow Cx (Re s + &1))$1))")
      MP_TAC, hyp, first, second;
    thus (((?) :(num->bool)->bool)
     (\(N :num).
      (((!) :(num->bool)->bool)
       (\(n' :num).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((>=) :num->num->bool) (n' :num)) (N :num)))
           ((((IN) :num->(num->bool)->bool) (n' :num))
            ((from :num->num->bool) (n :num)))))
         (((real_le :real->real->bool)
           ((vector_norm :real^2->real)
            ((\(m :num).
              (((vector_sub :real^2->real^2->real^2)
                (((complex_div :real^2->real^2->real^2)
                  (((vector_sub :real^2->real^2->real^2) (s :real^2))
                   ((Cx :real->real^2)
                    ((real_of_num :num->real)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 ((((cpow) :real^2->real^2->real^2)
                   ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
                  (s :real^2))))
               (((vector_sub :real^2->real^2->real^2)
                 (((complex_div :real^2->real^2->real^2)
                   ((Cx :real->real^2)
                    ((real_of_num :num->real)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((((cpow) :real^2->real^2->real^2)
                    ((Cx :real->real^2)
                     ((real_of_num :num->real) (m :num))))
                   (((vector_sub :real^2->real^2->real^2) (s :real^2))
                    ((Cx :real->real^2)
                     ((real_of_num :num->real)
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                (((complex_div :real^2->real^2->real^2)
                  ((Cx :real->real^2)
                   ((real_of_num :num->real)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((cpow) :real^2->real^2->real^2)
                   ((Cx :real->real^2)
                    ((real_of_num :num->real)
                     ((((+) :num->num->num) (m :num))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                  (((vector_sub :real^2->real^2->real^2) (s :real^2))
                   ((Cx :real->real^2)
                    ((real_of_num :num->real)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))))
             (n' :num))))
          ((\(m :num).
            ((vector_norm :real^2->real)
             (((complex_mul :real^2->real^2->real^2) (s :real^2))
              (((complex_div :real^2->real^2->real^2)
                (((vector_sub :real^2->real^2->real^2) (s :real^2))
                 ((Cx :real->real^2)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
               ((((cpow) :real^2->real^2->real^2)
                 ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
                (((vector_add :real^2->real^2->real^2) (s :real^2))
                 ((Cx :real->real^2)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))))
           (n' :num))))))))
    proof
      take 1;
    qed by ASM_SIMP_TAC
      [IN_FROM;
      GE;
      LE_1;
      NEARZETA_BOUND_LEMMA;
      REAL_ARITH (parse_term "&1 <= s ==> &0 <= s + &1")], hyp;
  end;
  (((?) :(real^2->bool)->bool)
   (\(l :real^2).
    (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
       (\(m :num).
        (((vector_sub :real^2->real^2->real^2)
          (((complex_div :real^2->real^2->real^2)
            (((vector_sub :real^2->real^2->real^2) (s :real^2))
             ((Cx :real->real^2)
              ((real_of_num :num->real)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
           ((((cpow) :real^2->real^2->real^2)
             ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
            (s :real^2))))
         (((vector_sub :real^2->real^2->real^2)
           (((complex_div :real^2->real^2->real^2)
             ((Cx :real->real^2)
              ((real_of_num :num->real)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
            ((((cpow) :real^2->real^2->real^2)
              ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
             (((vector_sub :real^2->real^2->real^2) (s :real^2))
              ((Cx :real->real^2)
               ((real_of_num :num->real)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))
          (((complex_div :real^2->real^2->real^2)
            ((Cx :real->real^2)
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((((cpow) :real^2->real^2->real^2)
             ((Cx :real->real^2)
              ((real_of_num :num->real)
               ((((+) :num->num->num) (m :num))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
            (((vector_sub :real^2->real^2->real^2) (s :real^2))
             ((Cx :real->real^2)
              ((real_of_num :num->real)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
      (l :real^2)) ((from :num->num->bool) (n :num))))) [sufficient2] by MATCH_MP_TAC SERIES_COMPARISON, sufficient3;
  (((summable :(num->bool)->(num->real^2)->bool)
    ((from :num->num->bool) (n :num)))
   (\(m :num).
    (((vector_sub :real^2->real^2->real^2)
      (((complex_div :real^2->real^2->real^2)
        (((vector_sub :real^2->real^2->real^2) (s :real^2))
         ((Cx :real->real^2)
          ((real_of_num :num->real)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
       ((((cpow) :real^2->real^2->real^2)
         ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
        (s :real^2))))
     (((vector_sub :real^2->real^2->real^2)
       (((complex_div :real^2->real^2->real^2)
         ((Cx :real->real^2)
          ((real_of_num :num->real)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
        ((((cpow) :real^2->real^2->real^2)
          ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
         (((vector_sub :real^2->real^2->real^2) (s :real^2))
          ((Cx :real->real^2)
           ((real_of_num :num->real)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))
      (((complex_div :real^2->real^2->real^2)
        ((Cx :real->real^2)
         ((real_of_num :num->real)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
       ((((cpow) :real^2->real^2->real^2)
         ((Cx :real->real^2)
          ((real_of_num :num->real)
           ((((+) :num->num->num) (m :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
        (((vector_sub :real^2->real^2->real^2) (s :real^2))
         ((Cx :real->real^2)
          ((real_of_num :num->real)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))))) [sufficient] by REWRITE_TAC [summable], sufficient2;
qed by REWRITE_TAC [nearzeta; SUMS_INFSUM], sufficient;
|miz}));;

let GENZETA_CONVERGES = prove
 (`!n s. &1 < Re s
         ==> ((\m. Cx(&1) / Cx(&m) cpow s) sums genzeta n s) (from n)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:num` o MATCH_MP NEARZETA_CONVERGES_LEMMA o
        MATCH_MP REAL_LT_IMP_LE) THEN
  MP_TAC(SPECL [`n:num`; `s - Cx(&1)`] ZETADIFF_CONVERGES) THEN ANTS_TAC THENL
   [REWRITE_TAC[RE_SUB; RE_CX] THEN POP_ASSUM MP_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[IMP_IMP] THEN DISCH_THEN(MP_TAC o MATCH_MP SERIES_ADD) THEN
  REWRITE_TAC[COMPLEX_RING `a + (b - a) = b:complex`; genzeta] THEN
  COND_CASES_TAC THENL
   [UNDISCH_TAC `&1 < Re s` THEN ASM_REWRITE_TAC[RE_CX] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `inv(s - Cx(&1))` o
     MATCH_MP SERIES_COMPLEX_LMUL) THEN
  SUBGOAL_THEN `~(s - Cx(&1) = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_SUB_0] THEN DISCH_THEN SUBST_ALL_TAC THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[RE_CX] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[complex_div; COMPLEX_MUL_ASSOC; COMPLEX_MUL_LINV] THEN
  REWRITE_TAC[COMPLEX_MUL_AC; COMPLEX_ADD_AC]);;

let ZETA_CONVERGES = Miz3_inline.prove
 (`!s. &1 < Re s
       ==> ((\n. Cx(&1) / Cx(&n) cpow s) sums zeta(s)) (from 1)`,
  ("@binding:100/pnt.ml:292:4:ZETA_CONVERGES:0", {miz|!s. (((((==>) :bool->bool->bool)
  (((real_lt :real->real->bool)
    ((real_of_num :num->real)
     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
   ((Re :real^2->real) (s :real^2))))
 (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
    (\(n :num).
     (((complex_div :real^2->real^2->real^2)
       ((Cx :real->real^2)
        ((real_of_num :num->real)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
      ((((cpow) :real^2->real^2->real^2)
        ((Cx :real->real^2) ((real_of_num :num->real) (n :num))))
       (s :real^2))))) ((zeta :real^2->real^2) (s :real^2)))
  ((from :num->num->bool)
   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))) by REWRITE_TAC [zeta; GENZETA_CONVERGES];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* We need the series for the derivative at one stage, so do this now.       *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_DERIVATIVE_ZETA_CONVERGES = prove
 (`!s. &1 < Re s
       ==> ((\n. --clog(Cx(&n)) / Cx(&n) cpow s) sums
            complex_derivative zeta s) (from 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\n z. Cx(&1) / Cx(&n) cpow z`;
    `\n z. --clog(Cx(&n)) / Cx(&n) cpow z`;
    `{s | Re s > &1}`;
    `from 1`]
   SERIES_AND_DERIVATIVE_COMPARISON_COMPLEX) THEN
  REWRITE_TAC[OPEN_HALFSPACE_RE_GT; IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[IN_FROM] THEN REPEAT STRIP_TAC THEN COMPLEX_DIFF_TAC THEN
      MATCH_MP_TAC(TAUT `(a ==> b) /\ a ==> a /\ b`) THEN
      CONJ_TAC THENL [CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
      ASM_SIMP_TAC[CPOW_EQ_0; CX_INJ; REAL_OF_NUM_EQ; LE_1];
      ALL_TAC] THEN
    POP_ASSUM(K ALL_TAC) THEN
    X_GEN_TAC `z:complex` THEN REWRITE_TAC[real_gt] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`(Re z - &1) / &2`;
      `\n. Cx(&1) / Cx(&n) cpow (Cx(&1 + (Re z - &1) / &2))`;
      `42`] THEN
    ASM_SIMP_TAC[REAL_HALF; REAL_SUB_LT] THEN CONJ_TAC THENL
     [MP_TAC(SPEC `Cx(&1 + (Re z - &1) / &2)` ZETA_CONVERGES) THEN
      ANTS_TAC THENL [REWRITE_TAC[RE_CX] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MESON_TAC[summable];
      ALL_TAC] THEN
    ASM_SIMP_TAC[IN_FROM; CPOW_REAL_REAL; REAL_OF_NUM_LT; RE_CX; REAL_CX;
                 LE_1; COMPLEX_NORM_DIV; NORM_CPOW_REAL] THEN
    REWRITE_TAC[GSYM CX_DIV; COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_CX; RE_CX;
                real_div; REAL_MUL_LID; REAL_LE_INV_EQ; REAL_EXP_POS_LE] THEN
    REWRITE_TAC[REAL_ABS_EXP; GSYM REAL_EXP_NEG; REAL_EXP_MONO_LE] THEN
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[REAL_ARITH `--(a * x) <= --(b * x) <=> b * x <= a * x`] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[LOG_POS; REAL_OF_NUM_LE] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_BALL]) THEN
    MP_TAC(SPEC `z - y:complex` COMPLEX_NORM_GE_RE_IM) THEN
    REWRITE_TAC[RE_SUB] THEN ASM_NORM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM; real_gt] THEN
  MAP_EVERY X_GEN_TAC [`f:complex->complex`; `g:complex->complex`] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `s:complex`) THEN SIMP_TAC[ASSUME `&1 < Re s`] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN
  FIRST_ASSUM(MP_TAC o SPEC `s:complex`) THEN SIMP_TAC[ASSUME `&1 < Re s`] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  MATCH_MP_TAC(REWRITE_RULE[TAUT `b /\ c /\ d ==> e <=> b /\ c ==> d ==> e`]
                HAS_COMPLEX_DERIVATIVE_TRANSFORM_AT) THEN
  EXISTS_TAC `Re s - &1` THEN ASM_REWRITE_TAC[REAL_SUB_LT] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN MATCH_MP_TAC SERIES_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`\n. Cx(&1) / Cx(&n) cpow z`; `from 1`] THEN
  SUBGOAL_THEN `&1 < Re z` (fun th -> ASM_SIMP_TAC[th; ZETA_CONVERGES]) THEN
  MP_TAC(SPEC `z - s:complex` COMPLEX_NORM_GE_RE_IM) THEN
  REWRITE_TAC[RE_SUB] THEN ASM_NORM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The zeta function is actually analytic on a larger set.                   *)
(* ------------------------------------------------------------------------- *)

let HOLOMORPHIC_NEARZETA_LEMMA = prove
 (`!n. 1 <= n
       ==> ?g g'. !s. s IN {s | Re(s) > &0}
                      ==> ((\m. (s - Cx(&1)) / Cx(&m) cpow s -
                           (Cx(&1) / Cx(&m) cpow (s - Cx(&1)) -
                            Cx(&1) / Cx(&(m + 1)) cpow (s - Cx(&1))))
                           sums g s) (from n) /\
                           ((\m. (Cx(&1) - (s - Cx(&1)) * clog(Cx(&m))) /
                                 Cx(&m) cpow s -
                                 (clog(Cx(&(m + 1))) /
                                  Cx(&(m + 1)) cpow (s - Cx(&1)) -
                                  clog(Cx(&m)) /
                                  Cx(&m) cpow (s - Cx(&1))))
                            sums g' s) (from n) /\
                       (g has_complex_derivative g' s) (at s)`,
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC SERIES_AND_DERIVATIVE_COMPARISON_COMPLEX THEN
  REWRITE_TAC[OPEN_HALFSPACE_RE_GT] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`m:num`; `s:complex`] THEN
    REWRITE_TAC[IN_ELIM_THM; real_gt; from] THEN STRIP_TAC THEN
    COMPLEX_DIFF_TAC THEN MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN
    CONJ_TAC THENL [ALL_TAC; CONV_TAC COMPLEX_FIELD] THEN
    ASM_REWRITE_TAC[CPOW_EQ_0; CX_INJ; REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `s:complex` THEN REWRITE_TAC[IN_ELIM_THM; real_gt] THEN
  DISCH_TAC THEN EXISTS_TAC `min (Re s / &2) (&1)` THEN
  ASM_REWRITE_TAC[REAL_LT_MIN; REAL_LT_01; REAL_HALF] THEN
  EXISTS_TAC `\n. Cx(norm(s) + &2) pow 2 /
                  Cx(&n) cpow Cx((Re s / &2 + &1))` THEN
  EXISTS_TAC `1` THEN CONJ_TAC THENL
   [REWRITE_TAC[complex_div] THEN MATCH_MP_TAC SUMMABLE_COMPLEX_LMUL THEN
    MP_TAC(SPECL [`n:num`; `Cx(Re s / &2 + &1)`] GENZETA_CONVERGES) THEN
    REWRITE_TAC[RE_CX] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[complex_div; COMPLEX_MUL_LID] THEN MESON_TAC[summable];
    ALL_TAC] THEN
  CONJ_TAC THEN X_GEN_TAC `m:num` THEN REWRITE_TAC[from; IN_ELIM_THM] THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `1 <= m` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[CPOW_REAL_REAL; REAL_CX; RE_CX; REAL_OF_NUM_LT; LE_1;
                 GSYM CX_DIV; GSYM CX_POW] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MATCH_MP_TAC REAL_POW_LE THEN NORM_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_BALL; dist] THEN STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) NEARZETA_BOUND_LEMMA o lhand o snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `s - z:complex` COMPLEX_NORM_GE_RE_IM) THEN
    REWRITE_TAC[RE_SUB] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> x <= a ==> x <= b`) THEN
  REWRITE_TAC[complex_div; COMPLEX_MUL_ASSOC] THEN
  ONCE_REWRITE_TAC[COMPLEX_NORM_MUL] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN CONJ_TAC THENL
   [REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_POW_2] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
    REWRITE_TAC[COMPLEX_NORM_CX] THEN
    MATCH_MP_TAC(NORM_ARITH
     `norm(w) = &1 /\ norm(z) <= x + &1
      ==> norm z <= abs(x + &2) /\ norm(z - w) <=  abs(x + &2)`) THEN
    REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN ASM_NORM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[COMPLEX_NORM_INV; NORM_CPOW_REAL; REAL_CX; RE_CX;
               REAL_OF_NUM_LT; LE_1] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN
  REWRITE_TAC[REAL_EXP_MONO_LE] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_SIMP_TAC[LOG_POS; REAL_OF_NUM_LE; RE_ADD; RE_CX] THEN
  MP_TAC(SPEC `s - z:complex` COMPLEX_NORM_GE_RE_IM) THEN
  REWRITE_TAC[RE_SUB] THEN ASM_REAL_ARITH_TAC);;

let HOLOMORPHIC_NEARZETA_STRONG = prove
 (`!n s. 1 <= n /\ &0 < Re s
         ==> ((\m. (s - Cx(&1)) / Cx(&m) cpow s -
              (Cx(&1) / Cx(&m) cpow (s - Cx(&1)) -
               Cx(&1) / Cx(&(m + 1)) cpow (s - Cx(&1))))
              sums (nearzeta n s)) (from n) /\
              ((\m. (Cx(&1) - (s - Cx(&1)) * clog(Cx(&m))) /
                    Cx(&m) cpow s -
                    (clog(Cx(&(m + 1))) /
                     Cx(&(m + 1)) cpow (s - Cx(&1)) -
                     clog(Cx(&m)) /
                     Cx(&m) cpow (s - Cx(&1))))
               sums (complex_derivative(nearzeta n) s)) (from n) /\
          ((nearzeta n) has_complex_derivative
           complex_derivative(nearzeta n) s) (at s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP HOLOMORPHIC_NEARZETA_LEMMA) THEN
  REWRITE_TAC[IN_ELIM_THM; real_gt; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`g:complex->complex`; `g':complex->complex`] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV)
   [FORALL_AND_THM; TAUT `a ==> b /\ c <=> (a ==> b) /\ (a ==> c)`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!s. &0 < Re s
        ==> ((\m. (s - Cx(&1)) / Cx(&m) cpow s -
                   (Cx(&1) / Cx(&m) cpow (s - Cx(&1)) -
                    Cx(&1) / Cx(&(m + 1)) cpow (s - Cx(&1))))
              sums nearzeta n s) (from n)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[nearzeta; SUMS_INFSUM] THEN
    ASM_MESON_TAC[summable];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. &0 < Re z ==> nearzeta n z = g z` ASSUME_TAC THENL
   [ASM_MESON_TAC[SERIES_UNIQUE]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `!z. &0 < Re z ==> ((nearzeta n) has_complex_derivative g' z) (at z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_AT THEN
    MAP_EVERY EXISTS_TAC [`g:complex->complex`; `Re z`] THEN
    ASM_SIMP_TAC[dist] THEN
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MP_TAC(SPEC `w - z:complex` COMPLEX_NORM_GE_RE_IM) THEN
    REWRITE_TAC[RE_SUB] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_MESON_TAC[HAS_COMPLEX_DERIVATIVE_DERIVATIVE]);;

let NEARZETA_CONVERGES = Miz3_inline.prove
 (`!n s. &0 < Re s
         ==> ((\m. (s - Cx(&1)) / Cx(&m) cpow s -
                   (Cx(&1) / Cx(&m) cpow (s - Cx(&1)) -
                    Cx(&1) / Cx(&(m + 1)) cpow (s - Cx(&1))))
              sums nearzeta n s) (from n)`,
  ("@binding:100/pnt.ml:483:4:NEARZETA_CONVERGES:0", {miz|!n s. (((((==>) :bool->bool->bool)
  (((real_lt :real->real->bool)
    ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
   ((Re :real^2->real) (s :real^2))))
 (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
    (\(m :num).
     (((vector_sub :real^2->real^2->real^2)
       (((complex_div :real^2->real^2->real^2)
         (((vector_sub :real^2->real^2->real^2) (s :real^2))
          ((Cx :real->real^2)
           ((real_of_num :num->real)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
        ((((cpow) :real^2->real^2->real^2)
          ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
         (s :real^2))))
      (((vector_sub :real^2->real^2->real^2)
        (((complex_div :real^2->real^2->real^2)
          ((Cx :real->real^2)
           ((real_of_num :num->real)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
         ((((cpow) :real^2->real^2->real^2)
           ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
          (((vector_sub :real^2->real^2->real^2) (s :real^2))
           ((Cx :real->real^2)
            ((real_of_num :num->real)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))
       (((complex_div :real^2->real^2->real^2)
         ((Cx :real->real^2)
          ((real_of_num :num->real)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
        ((((cpow) :real^2->real^2->real^2)
          ((Cx :real->real^2)
           ((real_of_num :num->real)
            ((((+) :num->num->num) (m :num))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
         (((vector_sub :real^2->real^2->real^2) (s :real^2))
          ((Cx :real->real^2)
           ((real_of_num :num->real)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
   (((nearzeta :num->real^2->real^2) (n :num)) (s :real^2)))
  ((from :num->num->bool) (n :num)))))
proof
  let n be num;
  let s be real^2;
  assume &0 < Re s [hyp];
  (((?) :((num->bool)->bool)->bool)
   (\(s' :num->bool).
    ((((/\) :bool->bool->bool)
      ((FINITE :(num->bool)->bool)
       ((((UNION) :(num->bool)->(num->bool)->num->bool)
         ((((DIFF) :(num->bool)->(num->bool)->num->bool) (s' :num->bool))
          ((from :num->num->bool) (n :num))))
        ((((DIFF) :(num->bool)->(num->bool)->num->bool)
          ((from :num->num->bool) (n :num))) (s' :num->bool)))))
     (((summable :(num->bool)->(num->real^2)->bool) (s' :num->bool))
      (\(m :num).
       (((vector_sub :real^2->real^2->real^2)
         (((complex_div :real^2->real^2->real^2)
           (((vector_sub :real^2->real^2->real^2) (s :real^2))
            ((Cx :real->real^2)
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
          ((((cpow) :real^2->real^2->real^2)
            ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
           (s :real^2))))
        (((vector_sub :real^2->real^2->real^2)
          (((complex_div :real^2->real^2->real^2)
            ((Cx :real->real^2)
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((((cpow) :real^2->real^2->real^2)
             ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
            (((vector_sub :real^2->real^2->real^2) (s :real^2))
             ((Cx :real->real^2)
              ((real_of_num :num->real)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))
         (((complex_div :real^2->real^2->real^2)
           ((Cx :real->real^2)
            ((real_of_num :num->real)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
          ((((cpow) :real^2->real^2->real^2)
            ((Cx :real->real^2)
             ((real_of_num :num->real)
              ((((+) :num->num->num) (m :num))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
           (((vector_sub :real^2->real^2->real^2) (s :real^2))
            ((Cx :real->real^2)
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))))))) [sufficient2]
  proof
    take ((from :num->num->bool)
     ((((+) :num->num->num) (n :num))
      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))));
    ((((=) :(num->bool)->(num->bool)->bool)
      ((((UNION) :(num->bool)->(num->bool)->num->bool)
        ((((DIFF) :(num->bool)->(num->bool)->num->bool)
          ((from :num->num->bool)
           ((((+) :num->num->num) (n :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
         ((from :num->num->bool) (n :num))))
       ((((DIFF) :(num->bool)->(num->bool)->num->bool)
         ((from :num->num->bool) (n :num)))
        ((from :num->num->bool)
         ((((+) :num->num->num) (n :num))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
     ((((INSERT) :num->(num->bool)->num->bool) (n :num))
      (EMPTY :num->bool))) [first] by (SIMP_TAC [EXTENSION; IN_DIFF; IN_UNION; IN_FROM; IN_SING] THEN ARITH_TAC), hyp;
    (((summable :(num->bool)->(num->real^2)->bool)
      ((from :num->num->bool)
       ((((+) :num->num->num) (n :num))
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
     (\(m :num).
      (((vector_sub :real^2->real^2->real^2)
        (((complex_div :real^2->real^2->real^2)
          (((vector_sub :real^2->real^2->real^2) (s :real^2))
           ((Cx :real->real^2)
            ((real_of_num :num->real)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
         ((((cpow) :real^2->real^2->real^2)
           ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
          (s :real^2))))
       (((vector_sub :real^2->real^2->real^2)
         (((complex_div :real^2->real^2->real^2)
           ((Cx :real->real^2)
            ((real_of_num :num->real)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
          ((((cpow) :real^2->real^2->real^2)
            ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
           (((vector_sub :real^2->real^2->real^2) (s :real^2))
            ((Cx :real->real^2)
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))
        (((complex_div :real^2->real^2->real^2)
          ((Cx :real->real^2)
           ((real_of_num :num->real)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
         ((((cpow) :real^2->real^2->real^2)
           ((Cx :real->real^2)
            ((real_of_num :num->real)
             ((((+) :num->num->num) (m :num))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
          (((vector_sub :real^2->real^2->real^2) (s :real^2))
           ((Cx :real->real^2)
            ((real_of_num :num->real)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))))) [second]
    proof
      1 <= n + 1 [first2] by ARITH_TAC, hyp;
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
             (\(m :num).
              (((vector_sub :real^2->real^2->real^2)
                (((complex_div :real^2->real^2->real^2)
                  (((vector_sub :real^2->real^2->real^2) (s :real^2))
                   ((Cx :real->real^2)
                    ((real_of_num :num->real)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 ((((cpow) :real^2->real^2->real^2)
                   ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
                  (s :real^2))))
               (((vector_sub :real^2->real^2->real^2)
                 (((complex_div :real^2->real^2->real^2)
                   ((Cx :real->real^2)
                    ((real_of_num :num->real)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((((cpow) :real^2->real^2->real^2)
                    ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
                   (((vector_sub :real^2->real^2->real^2) (s :real^2))
                    ((Cx :real->real^2)
                     ((real_of_num :num->real)
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                (((complex_div :real^2->real^2->real^2)
                  ((Cx :real->real^2)
                   ((real_of_num :num->real)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((cpow) :real^2->real^2->real^2)
                   ((Cx :real->real^2)
                    ((real_of_num :num->real)
                     ((((+) :num->num->num) (m :num))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                  (((vector_sub :real^2->real^2->real^2) (s :real^2))
                   ((Cx :real->real^2)
                    ((real_of_num :num->real)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
            (((nearzeta :num->real^2->real^2)
              ((((+) :num->num->num) (n :num))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
             (s :real^2)))
           ((from :num->num->bool)
            ((((+) :num->num->num) (n :num))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
         ((((/\) :bool->bool->bool)
           (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
              (\(m :num).
               (((vector_sub :real^2->real^2->real^2)
                 (((complex_div :real^2->real^2->real^2)
                   (((vector_sub :real^2->real^2->real^2)
                     ((Cx :real->real^2)
                      ((real_of_num :num->real)
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                    (((complex_mul :real^2->real^2->real^2)
                      (((vector_sub :real^2->real^2->real^2) (s :real^2))
                       ((Cx :real->real^2)
                        ((real_of_num :num->real)
                         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                     ((clog :real^2->real^2)
                      ((Cx :real->real^2)
                       ((real_of_num :num->real) (m :num)))))))
                  ((((cpow) :real^2->real^2->real^2)
                    ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
                   (s :real^2))))
                (((vector_sub :real^2->real^2->real^2)
                  (((complex_div :real^2->real^2->real^2)
                    ((clog :real^2->real^2)
                     ((Cx :real->real^2)
                      ((real_of_num :num->real)
                       ((((+) :num->num->num) (m :num))
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
                   ((((cpow) :real^2->real^2->real^2)
                     ((Cx :real->real^2)
                      ((real_of_num :num->real)
                       ((((+) :num->num->num) (m :num))
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                    (((vector_sub :real^2->real^2->real^2) (s :real^2))
                     ((Cx :real->real^2)
                      ((real_of_num :num->real)
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                 (((complex_div :real^2->real^2->real^2)
                   ((clog :real^2->real^2)
                    ((Cx :real->real^2) ((real_of_num :num->real) (m :num)))))
                  ((((cpow) :real^2->real^2->real^2)
                    ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
                   (((vector_sub :real^2->real^2->real^2) (s :real^2))
                    ((Cx :real->real^2)
                     ((real_of_num :num->real)
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
             (((complex_derivative :(real^2->real^2)->real^2->real^2)
               ((nearzeta :num->real^2->real^2)
                ((((+) :num->num->num) (n :num))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              (s :real^2)))
            ((from :num->num->bool)
             ((((+) :num->num->num) (n :num))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
          (((((has_complex_derivative) :(real^2->real^2)->real^2->(real^2)net->bool)
             ((nearzeta :num->real^2->real^2)
              ((((+) :num->num->num) (n :num))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
            (((complex_derivative :(real^2->real^2)->real^2->real^2)
              ((nearzeta :num->real^2->real^2)
               ((((+) :num->num->num) (n :num))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
             (s :real^2))) ((at :real^2->(real^2)net) (s :real^2))))))
       (((?) :(real^2->bool)->bool)
        (\(l :real^2).
         (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
            (\(m :num).
             (((vector_sub :real^2->real^2->real^2)
               (((complex_div :real^2->real^2->real^2)
                 (((vector_sub :real^2->real^2->real^2) (s :real^2))
                  ((Cx :real->real^2)
                   ((real_of_num :num->real)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                ((((cpow) :real^2->real^2->real^2)
                  ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
                 (s :real^2))))
              (((vector_sub :real^2->real^2->real^2)
                (((complex_div :real^2->real^2->real^2)
                  ((Cx :real->real^2)
                   ((real_of_num :num->real)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((cpow) :real^2->real^2->real^2)
                   ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
                  (((vector_sub :real^2->real^2->real^2) (s :real^2))
                   ((Cx :real->real^2)
                    ((real_of_num :num->real)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))
               (((complex_div :real^2->real^2->real^2)
                 ((Cx :real->real^2)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                ((((cpow) :real^2->real^2->real^2)
                  ((Cx :real->real^2)
                   ((real_of_num :num->real)
                    ((((+) :num->num->num) (m :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 (((vector_sub :real^2->real^2->real^2) (s :real^2))
                  ((Cx :real->real^2)
                   ((real_of_num :num->real)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
           (l :real^2))
          ((from :num->num->bool)
           ((((+) :num->num->num) (n :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))) [second2] by MESON_TAC [], hyp;
      ((((==>) :bool->bool->bool)
        ((((==>) :bool->bool->bool)
          ((((<=) :num->num->bool)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
           ((((+) :num->num->num) (n :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
         ((((/\) :bool->bool->bool)
           (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
              (\(m :num).
               (((vector_sub :real^2->real^2->real^2)
                 (((complex_div :real^2->real^2->real^2)
                   (((vector_sub :real^2->real^2->real^2) (s :real^2))
                    ((Cx :real->real^2)
                     ((real_of_num :num->real)
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                  ((((cpow) :real^2->real^2->real^2)
                    ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
                   (s :real^2))))
                (((vector_sub :real^2->real^2->real^2)
                  (((complex_div :real^2->real^2->real^2)
                    ((Cx :real->real^2)
                     ((real_of_num :num->real)
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                   ((((cpow) :real^2->real^2->real^2)
                     ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
                    (((vector_sub :real^2->real^2->real^2) (s :real^2))
                     ((Cx :real->real^2)
                      ((real_of_num :num->real)
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                 (((complex_div :real^2->real^2->real^2)
                   ((Cx :real->real^2)
                    ((real_of_num :num->real)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((((cpow) :real^2->real^2->real^2)
                    ((Cx :real->real^2)
                     ((real_of_num :num->real)
                      ((((+) :num->num->num) (m :num))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                   (((vector_sub :real^2->real^2->real^2) (s :real^2))
                    ((Cx :real->real^2)
                     ((real_of_num :num->real)
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
             (((nearzeta :num->real^2->real^2)
               ((((+) :num->num->num) (n :num))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
              (s :real^2)))
            ((from :num->num->bool)
             ((((+) :num->num->num) (n :num))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
          ((((/\) :bool->bool->bool)
            (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
               (\(m :num).
                (((vector_sub :real^2->real^2->real^2)
                  (((complex_div :real^2->real^2->real^2)
                    (((vector_sub :real^2->real^2->real^2)
                      ((Cx :real->real^2)
                       ((real_of_num :num->real)
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                     (((complex_mul :real^2->real^2->real^2)
                       (((vector_sub :real^2->real^2->real^2) (s :real^2))
                        ((Cx :real->real^2)
                         ((real_of_num :num->real)
                          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                      ((clog :real^2->real^2)
                       ((Cx :real->real^2)
                        ((real_of_num :num->real) (m :num)))))))
                   ((((cpow) :real^2->real^2->real^2)
                     ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
                    (s :real^2))))
                 (((vector_sub :real^2->real^2->real^2)
                   (((complex_div :real^2->real^2->real^2)
                     ((clog :real^2->real^2)
                      ((Cx :real->real^2)
                       ((real_of_num :num->real)
                        ((((+) :num->num->num) (m :num))
                         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
                    ((((cpow) :real^2->real^2->real^2)
                      ((Cx :real->real^2)
                       ((real_of_num :num->real)
                        ((((+) :num->num->num) (m :num))
                         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                     (((vector_sub :real^2->real^2->real^2) (s :real^2))
                      ((Cx :real->real^2)
                       ((real_of_num :num->real)
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                  (((complex_div :real^2->real^2->real^2)
                    ((clog :real^2->real^2)
                     ((Cx :real->real^2) ((real_of_num :num->real) (m :num)))))
                   ((((cpow) :real^2->real^2->real^2)
                     ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
                    (((vector_sub :real^2->real^2->real^2) (s :real^2))
                     ((Cx :real->real^2)
                      ((real_of_num :num->real)
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
              (((complex_derivative :(real^2->real^2)->real^2->real^2)
                ((nearzeta :num->real^2->real^2)
                 ((((+) :num->num->num) (n :num))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               (s :real^2)))
             ((from :num->num->bool)
              ((((+) :num->num->num) (n :num))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
           (((((has_complex_derivative) :(real^2->real^2)->real^2->(real^2)net->bool)
              ((nearzeta :num->real^2->real^2)
               ((((+) :num->num->num) (n :num))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
             (((complex_derivative :(real^2->real^2)->real^2->real^2)
               ((nearzeta :num->real^2->real^2)
                ((((+) :num->num->num) (n :num))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              (s :real^2))) ((at :real^2->(real^2)net) (s :real^2)))))))
       (((?) :(real^2->bool)->bool)
        (\(l :real^2).
         (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
            (\(m :num).
             (((vector_sub :real^2->real^2->real^2)
               (((complex_div :real^2->real^2->real^2)
                 (((vector_sub :real^2->real^2->real^2) (s :real^2))
                  ((Cx :real->real^2)
                   ((real_of_num :num->real)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                ((((cpow) :real^2->real^2->real^2)
                  ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
                 (s :real^2))))
              (((vector_sub :real^2->real^2->real^2)
                (((complex_div :real^2->real^2->real^2)
                  ((Cx :real->real^2)
                   ((real_of_num :num->real)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((cpow) :real^2->real^2->real^2)
                   ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
                  (((vector_sub :real^2->real^2->real^2) (s :real^2))
                   ((Cx :real->real^2)
                    ((real_of_num :num->real)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))
               (((complex_div :real^2->real^2->real^2)
                 ((Cx :real->real^2)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                ((((cpow) :real^2->real^2->real^2)
                  ((Cx :real->real^2)
                   ((real_of_num :num->real)
                    ((((+) :num->num->num) (m :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 (((vector_sub :real^2->real^2->real^2) (s :real^2))
                  ((Cx :real->real^2)
                   ((real_of_num :num->real)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
           (l :real^2))
          ((from :num->num->bool)
           ((((+) :num->num->num) (n :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))) [sufficient4] by ANTS_TAC, hyp, first2, second2;
      ((((==>) :bool->bool->bool)
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((<=) :num->num->bool)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
             ((((+) :num->num->num) (n :num))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           (((real_lt :real->real->bool)
             ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
            ((Re :real^2->real) (s :real^2)))))
         ((((/\) :bool->bool->bool)
           (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
              (\(m :num).
               (((vector_sub :real^2->real^2->real^2)
                 (((complex_div :real^2->real^2->real^2)
                   (((vector_sub :real^2->real^2->real^2) (s :real^2))
                    ((Cx :real->real^2)
                     ((real_of_num :num->real)
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                  ((((cpow) :real^2->real^2->real^2)
                    ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
                   (s :real^2))))
                (((vector_sub :real^2->real^2->real^2)
                  (((complex_div :real^2->real^2->real^2)
                    ((Cx :real->real^2)
                     ((real_of_num :num->real)
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                   ((((cpow) :real^2->real^2->real^2)
                     ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
                    (((vector_sub :real^2->real^2->real^2) (s :real^2))
                     ((Cx :real->real^2)
                      ((real_of_num :num->real)
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                 (((complex_div :real^2->real^2->real^2)
                   ((Cx :real->real^2)
                    ((real_of_num :num->real)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((((cpow) :real^2->real^2->real^2)
                    ((Cx :real->real^2)
                     ((real_of_num :num->real)
                      ((((+) :num->num->num) (m :num))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                   (((vector_sub :real^2->real^2->real^2) (s :real^2))
                    ((Cx :real->real^2)
                     ((real_of_num :num->real)
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
             (((nearzeta :num->real^2->real^2)
               ((((+) :num->num->num) (n :num))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
              (s :real^2)))
            ((from :num->num->bool)
             ((((+) :num->num->num) (n :num))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
          ((((/\) :bool->bool->bool)
            (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
               (\(m :num).
                (((vector_sub :real^2->real^2->real^2)
                  (((complex_div :real^2->real^2->real^2)
                    (((vector_sub :real^2->real^2->real^2)
                      ((Cx :real->real^2)
                       ((real_of_num :num->real)
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                     (((complex_mul :real^2->real^2->real^2)
                       (((vector_sub :real^2->real^2->real^2) (s :real^2))
                        ((Cx :real->real^2)
                         ((real_of_num :num->real)
                          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                      ((clog :real^2->real^2)
                       ((Cx :real->real^2)
                        ((real_of_num :num->real) (m :num)))))))
                   ((((cpow) :real^2->real^2->real^2)
                     ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
                    (s :real^2))))
                 (((vector_sub :real^2->real^2->real^2)
                   (((complex_div :real^2->real^2->real^2)
                     ((clog :real^2->real^2)
                      ((Cx :real->real^2)
                       ((real_of_num :num->real)
                        ((((+) :num->num->num) (m :num))
                         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
                    ((((cpow) :real^2->real^2->real^2)
                      ((Cx :real->real^2)
                       ((real_of_num :num->real)
                        ((((+) :num->num->num) (m :num))
                         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                     (((vector_sub :real^2->real^2->real^2) (s :real^2))
                      ((Cx :real->real^2)
                       ((real_of_num :num->real)
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                  (((complex_div :real^2->real^2->real^2)
                    ((clog :real^2->real^2)
                     ((Cx :real->real^2) ((real_of_num :num->real) (m :num)))))
                   ((((cpow) :real^2->real^2->real^2)
                     ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
                    (((vector_sub :real^2->real^2->real^2) (s :real^2))
                     ((Cx :real->real^2)
                      ((real_of_num :num->real)
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
              (((complex_derivative :(real^2->real^2)->real^2->real^2)
                ((nearzeta :num->real^2->real^2)
                 ((((+) :num->num->num) (n :num))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               (s :real^2)))
             ((from :num->num->bool)
              ((((+) :num->num->num) (n :num))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
           (((((has_complex_derivative) :(real^2->real^2)->real^2->(real^2)net->bool)
              ((nearzeta :num->real^2->real^2)
               ((((+) :num->num->num) (n :num))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
             (((complex_derivative :(real^2->real^2)->real^2->real^2)
               ((nearzeta :num->real^2->real^2)
                ((((+) :num->num->num) (n :num))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              (s :real^2))) ((at :real^2->(real^2)net) (s :real^2)))))))
       (((summable :(num->bool)->(num->real^2)->bool)
         ((from :num->num->bool)
          ((((+) :num->num->num) (n :num))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
        (\(m :num).
         (((vector_sub :real^2->real^2->real^2)
           (((complex_div :real^2->real^2->real^2)
             (((vector_sub :real^2->real^2->real^2) (s :real^2))
              ((Cx :real->real^2)
               ((real_of_num :num->real)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
            ((((cpow) :real^2->real^2->real^2)
              ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
             (s :real^2))))
          (((vector_sub :real^2->real^2->real^2)
            (((complex_div :real^2->real^2->real^2)
              ((Cx :real->real^2)
               ((real_of_num :num->real)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
             ((((cpow) :real^2->real^2->real^2)
               ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
              (((vector_sub :real^2->real^2->real^2) (s :real^2))
               ((Cx :real->real^2)
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))
           (((complex_div :real^2->real^2->real^2)
             ((Cx :real->real^2)
              ((real_of_num :num->real)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
            ((((cpow) :real^2->real^2->real^2)
              ((Cx :real->real^2)
               ((real_of_num :num->real)
                ((((+) :num->num->num) (m :num))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
             (((vector_sub :real^2->real^2->real^2) (s :real^2))
              ((Cx :real->real^2)
               ((real_of_num :num->real)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))))) [sufficient3] by ASM_REWRITE_TAC [summable], hyp, sufficient4;
    qed by MP_TAC
      (SPECL [parse_term "n + 1"; parse_term "s:complex"]
         HOLOMORPHIC_NEARZETA_STRONG), hyp, sufficient3;
  qed by SUBGOAL_THEN
    (parse_term "from(n + 1) DIFF from n UNION from n DIFF from(n + 1) = {n}")
    (fun th -> REWRITE_TAC [th; FINITE_INSERT; FINITE_RULES]), hyp, first, second;
  (((summable :(num->bool)->(num->real^2)->bool)
    ((from :num->num->bool) (n :num)))
   (\(m :num).
    (((vector_sub :real^2->real^2->real^2)
      (((complex_div :real^2->real^2->real^2)
        (((vector_sub :real^2->real^2->real^2) (s :real^2))
         ((Cx :real->real^2)
          ((real_of_num :num->real)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
       ((((cpow) :real^2->real^2->real^2)
         ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
        (s :real^2))))
     (((vector_sub :real^2->real^2->real^2)
       (((complex_div :real^2->real^2->real^2)
         ((Cx :real->real^2)
          ((real_of_num :num->real)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
        ((((cpow) :real^2->real^2->real^2)
          ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
         (((vector_sub :real^2->real^2->real^2) (s :real^2))
          ((Cx :real->real^2)
           ((real_of_num :num->real)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))
      (((complex_div :real^2->real^2->real^2)
        ((Cx :real->real^2)
         ((real_of_num :num->real)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
       ((((cpow) :real^2->real^2->real^2)
         ((Cx :real->real^2)
          ((real_of_num :num->real)
           ((((+) :num->num->num) (m :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
        (((vector_sub :real^2->real^2->real^2) (s :real^2))
         ((Cx :real->real^2)
          ((real_of_num :num->real)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))))) [sufficient] by MATCH_MP_TAC SUMMABLE_EQ_COFINITE, sufficient2;
qed by REWRITE_TAC [nearzeta; SUMS_INFSUM], sufficient;
|miz}));;

let SUMS_COMPLEX_DERIVATIVE_NEARZETA = Miz3_inline.prove
 (`!n s. 1 <= n /\ &0 < Re s
         ==> ((\m. (Cx(&1) - (s - Cx(&1)) * clog(Cx(&m))) / Cx(&m) cpow s -
                    (clog(Cx(&(m + 1))) / Cx(&(m + 1)) cpow (s - Cx(&1)) -
                     clog(Cx(&m)) / Cx(&m) cpow (s - Cx(&1)))) sums
            (complex_derivative (nearzeta n) s)) (from n)`,
  ("@binding:100/pnt.ml:499:4:SUMS_COMPLEX_DERIVATIVE_NEARZETA:0", {miz|!n s. (((((==>) :bool->bool->bool)
  ((((/\) :bool->bool->bool)
    ((((<=) :num->num->bool)
      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (n :num)))
   (((real_lt :real->real->bool)
     ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
    ((Re :real^2->real) (s :real^2)))))
 (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
    (\(m :num).
     (((vector_sub :real^2->real^2->real^2)
       (((complex_div :real^2->real^2->real^2)
         (((vector_sub :real^2->real^2->real^2)
           ((Cx :real->real^2)
            ((real_of_num :num->real)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
          (((complex_mul :real^2->real^2->real^2)
            (((vector_sub :real^2->real^2->real^2) (s :real^2))
             ((Cx :real->real^2)
              ((real_of_num :num->real)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
           ((clog :real^2->real^2)
            ((Cx :real->real^2) ((real_of_num :num->real) (m :num)))))))
        ((((cpow) :real^2->real^2->real^2)
          ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
         (s :real^2))))
      (((vector_sub :real^2->real^2->real^2)
        (((complex_div :real^2->real^2->real^2)
          ((clog :real^2->real^2)
           ((Cx :real->real^2)
            ((real_of_num :num->real)
             ((((+) :num->num->num) (m :num))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
         ((((cpow) :real^2->real^2->real^2)
           ((Cx :real->real^2)
            ((real_of_num :num->real)
             ((((+) :num->num->num) (m :num))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
          (((vector_sub :real^2->real^2->real^2) (s :real^2))
           ((Cx :real->real^2)
            ((real_of_num :num->real)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))
       (((complex_div :real^2->real^2->real^2)
         ((clog :real^2->real^2)
          ((Cx :real->real^2) ((real_of_num :num->real) (m :num)))))
        ((((cpow) :real^2->real^2->real^2)
          ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
         (((vector_sub :real^2->real^2->real^2) (s :real^2))
          ((Cx :real->real^2)
           ((real_of_num :num->real)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
   (((complex_derivative :(real^2->real^2)->real^2->real^2)
     ((nearzeta :num->real^2->real^2) (n :num))) (s :real^2)))
  ((from :num->num->bool) (n :num))))) by SIMP_TAC [HOLOMORPHIC_NEARZETA_STRONG];
|miz}));;

let HOLOMORPHIC_NEARZETA = Miz3_inline.prove
 (`!n. 1 <= n ==> (nearzeta n) holomorphic_on {s | Re(s) > &0}`,
  ("@binding:100/pnt.ml:507:4:HOLOMORPHIC_NEARZETA:0", {miz|forall n. 1 <= n ==> nearzeta n holomorphic_on {s | Re s > &0}
proof
  forall n.
      1 <= n
      ==> (forall x.
               Re x > &0
               ==> (exists f'.
                        (nearzeta n has_complex_derivative f') (at x))) [sufficient] by (REWRITE_TAC [real_gt] THEN MESON_TAC [HOLOMORPHIC_NEARZETA_STRONG]);
qed by SIMP_TAC [HOLOMORPHIC_ON_OPEN; OPEN_HALFSPACE_RE_GT; IN_ELIM_THM], sufficient;
|miz}));;

let COMPLEX_DIFFERENTIABLE_NEARZETA = Miz3_inline.prove
 (`!n s. 1 <= n /\ &0 < Re s ==> (nearzeta n) complex_differentiable (at s)`,
  ("@binding:100/pnt.ml:512:4:COMPLEX_DIFFERENTIABLE_NEARZETA:0", {miz|forall n s.
    1 <= n /\ &0 < Re s ==> nearzeta n complex_differentiable at s
proof
  let n be num;
  let s be real^2;
qed by (DISCH_THEN ((o) MP_TAC (MATCH_MP HOLOMORPHIC_NEARZETA_STRONG)) THEN MESON_TAC [complex_differentiable]);
|miz}));;

let NEARZETA_1 = Miz3_inline.prove
 (`!n. 1 <= n ==> nearzeta n (Cx(&1)) = Cx(&0)`,
  ("@binding:100/pnt.ml:518:4:NEARZETA_1:0", {miz|forall n. 1 <= n ==> nearzeta n (Cx (&1)) = Cx (&0)
proof
  let n be num;
  assume 1 <= n [hyp];
  (((?) :((num->real^2)->bool)->bool)
   (\(f :num->real^2).
    ((((/\) :bool->bool->bool)
      (((!) :(num->bool)->bool)
       (\(x :num).
        ((((==>) :bool->bool->bool)
          ((((IN) :num->(num->bool)->bool) (x :num))
           ((from :num->num->bool) (n :num))))
         ((((=) :real^2->real^2->bool) ((f :num->real^2) (x :num)))
          ((\(m :num).
            (((vector_sub :real^2->real^2->real^2)
              (((complex_div :real^2->real^2->real^2)
                ((Cx :real->real^2)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) (_0 :num)))))
               ((((cpow) :real^2->real^2->real^2)
                 ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
                ((Cx :real->real^2)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
             (((vector_sub :real^2->real^2->real^2)
               (((complex_div :real^2->real^2->real^2)
                 ((Cx :real->real^2)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                ((((cpow) :real^2->real^2->real^2)
                  ((Cx :real->real^2)
                   ((real_of_num :num->real) (m :num))))
                 ((Cx :real->real^2)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) (_0 :num)))))))
              (((complex_div :real^2->real^2->real^2)
                ((Cx :real->real^2)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((((cpow) :real^2->real^2->real^2)
                 ((Cx :real->real^2)
                  ((real_of_num :num->real)
                   ((((+) :num->num->num) (m :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                ((Cx :real->real^2)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) (_0 :num))))))))) (x :num)))))))
     (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
        (f :num->real^2))
       ((Cx :real->real^2)
        ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))
      ((from :num->num->bool) (n :num)))))) [sufficient3]
  proof
    take \(n :num). (vec 0 :real^2);
    now [sufficient6]
      let m be num;
      thus n <= m
      ==> Cx (&0) =
          Cx (&0) * inv (Cx (&m) cpow Cx (&1)) -
          (Cx (&1) * inv (Cx (&m) cpow Cx (&0)) -
           Cx (&1) * inv (Cx (&(m + 1)) cpow Cx (&0)))
      proof
        assume n <= m [hyp2];
        ~(m = 0) [fact] by ASM_ARITH_TAC, hyp, hyp2;
        Cx (&0) =
        Cx (&0) * inv (Cx (&m) pow 1) -
        (Cx (&1) * inv (Cx (&m) pow 0) - Cx (&1) * inv (Cx (&(m + 1)) pow 0)) [sufficient7] by (REWRITE_TAC [complex_pow] THEN CONV_TAC COMPLEX_RING), hyp, hyp2, fact;
      qed by ASM_SIMP_TAC [CPOW_N; CX_INJ; REAL_OF_NUM_EQ; ADD_EQ_0; ARITH_EQ], hyp, hyp2, fact, sufficient7;
    end;
    forall x.
        n <= x
        ==> Cx (&0) =
            Cx (&0) * inv (Cx (&x) cpow Cx (&1)) -
            (Cx (&1) * inv (Cx (&x) cpow Cx (&0)) -
             Cx (&1) * inv (Cx (&(x + 1)) cpow Cx (&0))) [sufficient5] by X_GEN_TAC `m:num`, hyp, sufficient6;
    (((!) :(num->bool)->bool)
     (\(x :num).
      ((((==>) :bool->bool->bool)
        ((((IN) :num->(num->bool)->bool) (x :num))
         ((from :num->num->bool) (n :num))))
       ((((=) :real^2->real^2->bool)
         ((vec :num->real^2) ((NUMERAL :num->num) (_0 :num))))
        (((vector_sub :real^2->real^2->real^2)
          (((complex_div :real^2->real^2->real^2)
            ((vec :num->real^2) ((NUMERAL :num->num) (_0 :num))))
           ((((cpow) :real^2->real^2->real^2)
             ((Cx :real->real^2) ((real_of_num :num->real) (x :num))))
            ((Cx :real->real^2)
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
         (((vector_sub :real^2->real^2->real^2)
           (((complex_div :real^2->real^2->real^2)
             ((Cx :real->real^2)
              ((real_of_num :num->real)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
            ((((cpow) :real^2->real^2->real^2)
              ((Cx :real->real^2) ((real_of_num :num->real) (x :num))))
             ((vec :num->real^2) ((NUMERAL :num->num) (_0 :num))))))
          (((complex_div :real^2->real^2->real^2)
            ((Cx :real->real^2)
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((((cpow) :real^2->real^2->real^2)
             ((Cx :real->real^2)
              ((real_of_num :num->real)
               ((((+) :num->num->num) (x :num))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
            ((vec :num->real^2) ((NUMERAL :num->num) (_0 :num))))))))))) [sufficient4] by REWRITE_TAC [COMPLEX_VEC_0; IN_FROM; complex_div], sufficient5;
  qed by REWRITE_TAC [SERIES_0; GSYM COMPLEX_VEC_0], sufficient4;
  (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
     (\(m :num).
      (((vector_sub :real^2->real^2->real^2)
        (((complex_div :real^2->real^2->real^2)
          ((Cx :real->real^2)
           ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))
         ((((cpow) :real^2->real^2->real^2)
           ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
          ((Cx :real->real^2)
           ((real_of_num :num->real)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
       (((vector_sub :real^2->real^2->real^2)
         (((complex_div :real^2->real^2->real^2)
           ((Cx :real->real^2)
            ((real_of_num :num->real)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
          ((((cpow) :real^2->real^2->real^2)
            ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
           ((Cx :real->real^2)
            ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))))
        (((complex_div :real^2->real^2->real^2)
          ((Cx :real->real^2)
           ((real_of_num :num->real)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
         ((((cpow) :real^2->real^2->real^2)
           ((Cx :real->real^2)
            ((real_of_num :num->real)
             ((((+) :num->num->num) (m :num))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
          ((Cx :real->real^2)
           ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))))))))
    ((Cx :real->real^2)
     ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))
   ((from :num->num->bool) (n :num))) [sufficient2] by MATCH_MP_TAC SUMS_EQ, sufficient3;
  ((((=) :real^2->real^2->bool)
    (((infsum :(num->bool)->(num->real^2)->real^2)
      ((from :num->num->bool) (n :num)))
     (\(m :num).
      (((vector_sub :real^2->real^2->real^2)
        (((complex_div :real^2->real^2->real^2)
          ((Cx :real->real^2)
           ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))
         ((((cpow) :real^2->real^2->real^2)
           ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
          ((Cx :real->real^2)
           ((real_of_num :num->real)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
       (((vector_sub :real^2->real^2->real^2)
         (((complex_div :real^2->real^2->real^2)
           ((Cx :real->real^2)
            ((real_of_num :num->real)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
          ((((cpow) :real^2->real^2->real^2)
            ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
           ((Cx :real->real^2)
            ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))))
        (((complex_div :real^2->real^2->real^2)
          ((Cx :real->real^2)
           ((real_of_num :num->real)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
         ((((cpow) :real^2->real^2->real^2)
           ((Cx :real->real^2)
            ((real_of_num :num->real)
             ((((+) :num->num->num) (m :num))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
          ((Cx :real->real^2)
           ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))))))))
   ((Cx :real->real^2)
    ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))) [sufficient] by MATCH_MP_TAC INFSUM_UNIQUE, sufficient2;
qed by REWRITE_TAC [nearzeta; COMPLEX_SUB_REFL], sufficient;
|miz}));;

let HOLOMORPHIC_ZETA = Miz3_inline.prove
 (`zeta holomorphic_on {s | Re(s) > &0 /\ ~(s = Cx(&1))}`,
  ("@binding:100/pnt.ml:531:4:HOLOMORPHIC_ZETA:0", {miz|zeta holomorphic_on {s | Re s > &0 /\ ~(s = Cx (&1))}
proof
  exists f.
      (forall x.
           x IN {s | Re s > &0 /\ ~(s = Cx (&1))}
           ==> f x =
               (\x.
                    if x = Cx (&1)
                    then complex_derivative (nearzeta 1) (Cx (&1))
                    else (nearzeta 1 x +
                          Cx (&1) / Cx (&1) cpow (x - Cx (&1))) /
                         (x - Cx (&1)))
               x) /\
      f holomorphic_on {s | Re s > &0 /\ ~(s = Cx (&1))} [sufficient3]
  proof
    take \z.
        (nearzeta 1 z + Cx (&1) / Cx (&1) cpow (z - Cx (&1))) /
        (z - Cx (&1));
    (\z. nearzeta 1 z) holomorphic_on {s | Re s > &0 /\ ~(s = Cx (&1))} /\
    (\z. Cx (&1) / Cx (&1) cpow (z - Cx (&1))) holomorphic_on
    {s | Re s > &0 /\ ~(s = Cx (&1))} [sufficient7]
    proof
      thus (\z. nearzeta 1 z) holomorphic_on {s | Re s > &0 /\ ~(s = Cx (&1))}
      proof
        exists s.
            (\z. nearzeta 1 z) holomorphic_on s /\
            {s | Re s > &0 /\ ~(s = Cx (&1))} SUBSET s [sufficient9]
        proof
          take {s | Re s > &0};
          {s | Re s > &0 /\ ~(s = Cx (&1))} SUBSET {s | Re s > &0} [sufficient10] by (REWRITE_TAC [SUBSET; IN_ELIM_THM] THEN REAL_ARITH_TAC);
        qed by SIMP_TAC [HOLOMORPHIC_NEARZETA; LE_REFL; ETA_AX], sufficient10;
      qed by MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET, sufficient9;
      thus (\z. Cx (&1) / Cx (&1) cpow (z - Cx (&1))) holomorphic_on
      {s | Re s > &0 /\ ~(s = Cx (&1))}
      proof
        forall x.
            x IN {s | Re s > &0 /\ ~(s = Cx (&1))}
            ==> (\z. Cx (&1) / Cx (&1) cpow (z - Cx (&1))) complex_differentiable
                at x within {s | Re s > &0 /\ ~(s = Cx (&1))} [sufficient8]
        proof
          let x be real^2;
          assume x IN {s | Re s > &0 /\ ~(s = Cx (&1))} [hyp];
        qed by (COMPLEX_DIFFERENTIABLE_TAC THEN REWRITE_TAC [CPOW_EQ_0; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ]), hyp;
      qed by REWRITE_TAC [holomorphic_on; GSYM complex_differentiable], sufficient8;
    end;
    (\z. nearzeta 1 z + Cx (&1) / Cx (&1) cpow (z - Cx (&1))) holomorphic_on
    {s | Re s > &0 /\ ~(s = Cx (&1))} [sufficient6] by MATCH_MP_TAC HOLOMORPHIC_ON_ADD, sufficient7;
    (\z. nearzeta 1 z + Cx (&1) / Cx (&1) cpow (z - Cx (&1))) holomorphic_on
    {s | Re s > &0 /\ ~(s = Cx (&1))} /\
    (\z. z - Cx (&1)) holomorphic_on {s | Re s > &0 /\ ~(s = Cx (&1))} /\
    (forall z.
         z IN {s | Re s > &0 /\ ~(s = Cx (&1))}
         ==> ~(z - Cx (&1) = Cx (&0))) [sufficient5] by SIMP_TAC
      [IN_ELIM_THM;
      COMPLEX_SUB_0;
      HOLOMORPHIC_ON_SUB;
      HOLOMORPHIC_ON_CONST;
      HOLOMORPHIC_ON_ID], sufficient6;
    (\z.
         (nearzeta 1 z + Cx (&1) / Cx (&1) cpow (z - Cx (&1))) /
         (z - Cx (&1))) holomorphic_on
    {s | Re s > &0 /\ ~(s = Cx (&1))} [sufficient4] by MATCH_MP_TAC HOLOMORPHIC_ON_DIV, sufficient5;
  qed by SIMP_TAC [IN_ELIM_THM], sufficient4;
  (\x.
       if x = Cx (&1)
       then complex_derivative (nearzeta 1) (Cx (&1))
       else (nearzeta 1 x + Cx (&1) / Cx (&1) cpow (x - Cx (&1))) /
            (x - Cx (&1))) holomorphic_on
  {s | Re s > &0 /\ ~(s = Cx (&1))} [sufficient2] by MATCH_MP_TAC HOLOMORPHIC_TRANSFORM, sufficient3;
  (\x. zeta x) holomorphic_on {s | Re s > &0 /\ ~(s = Cx (&1))} [sufficient] by REWRITE_TAC [zeta; genzeta], sufficient2;
qed by GEN_REWRITE_TAC LAND_CONV [GSYM ETA_AX], sufficient;
|miz}));;

let COMPLEX_DIFFERENTIABLE_AT_ZETA = Miz3_inline.prove
 (`!s. &0 < Re s /\ ~(s = Cx(&1))
       ==> zeta complex_differentiable at s`,
  ("@binding:100/pnt.ml:549:4:COMPLEX_DIFFERENTIABLE_AT_ZETA:0", {miz|forall s.
    &0 < Re s /\ ~(s = Cx (&1)) ==> zeta complex_differentiable at s
proof
  (forall x.
       x IN {s | Re s > &0} DELETE Cx (&1)
       ==> (exists f'. (zeta has_complex_derivative f') (at x)))
  ==> (forall s.
           &0 < Re s /\ ~(s = Cx (&1))
           ==> zeta complex_differentiable at s) [sufficient3] by REWRITE_TAC [complex_differentiable; IN_ELIM_THM; IN_DELETE; real_gt];
  zeta holomorphic_on {s | Re s > &0} DELETE Cx (&1)
  ==> (forall s.
           &0 < Re s /\ ~(s = Cx (&1))
           ==> zeta complex_differentiable at s) [sufficient2] by SIMP_TAC [HOLOMORPHIC_ON_OPEN; OPEN_DELETE; OPEN_HALFSPACE_RE_GT], sufficient3;
  zeta holomorphic_on {s | Re s > &0 /\ ~(s = Cx (&1))}
  ==> (forall s.
           &0 < Re s /\ ~(s = Cx (&1))
           ==> zeta complex_differentiable at s) [sufficient] by REWRITE_TAC
    [SET_RULE `{s | P s /\ ~(s = a)} = {s | P s} DELETE a`], sufficient2;
qed by MP_TAC HOLOMORPHIC_ZETA, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Euler product formula. Nice proof from Ahlfors' book avoiding any         *)
(* messing round with the geometric series.                                  *)
(* ------------------------------------------------------------------------- *)

let SERIES_DIVISORS_LEMMA = Miz3_inline.prove
 (`!x p l k.
      ((\n. x(p * n)) sums l) k
      ==> ~(p = 0) /\
          (!n. (p * n) IN k <=> n IN k)
          ==> (x sums l) {n | n IN k /\ p divides n}`,
  ("@binding:100/pnt.ml:562:4:SERIES_DIVISORS_LEMMA:0", {miz|!(x:num->real^?2010550) p l k. (((\n. x (p * n)) sums l) k
==> ~(p = 0) /\ (forall n. p * n IN k <=> n IN k)
==> (x sums l) {n | n IN k /\ p divides n})
proof
  let x be num->real^?2010550;
  let p be num;
  let l be real^?2010550;
  let k be num->bool;
  now [sufficient]
    assume ~(p = 0) [hyp];
    assume forall n. p * n IN k <=> n IN k [hyp2];
    thus ((\n. x (p * n)) sums l) k ==> (x sums l) {n | n IN k /\ p divides n}
    proof
      forall e.
          (&0 < e
           ==> (exists N.
                    forall n.
                        N <= n
                        ==> dist (vsum (k INTER (0..n)) (\n. x (p * n)),l) <
                            e))
          ==> &0 < e
          ==> (exists N.
                   forall n.
                       N <= n
                       ==> dist
                           (vsum ({n | n IN k /\ p divides n} INTER (0..n)) x,
                            l) <
                           e) [sufficient3]
      proof
        let e be real;
        cases;
        suppose &0 < e [case_hyp];
          (exists N.
               forall n.
                   N <= n ==> dist (vsum (k INTER (0..n)) (\n. x (p * n)),l) < e)
          ==> (exists N.
                   forall n.
                       N <= n
                       ==> dist
                           (vsum ({n | n IN k /\ p divides n} INTER (0..n)) x,l) <
                           e) [sufficient4]
          proof
            assume exists N.
                forall n.
                    N <= n ==> dist (vsum (k INTER (0..n)) (\n. x (p * n)),l) < e [given];
            consider N such that forall n. N <= n ==> dist (vsum (k INTER (0..n)) (\n. x (p * n)),l) < e [given_fact] by MESON_TAC, given;
            take p * N;
            let n be num;
            assume p * N <= n [hyp3];
            N <= n DIV p
            ==> dist (vsum (k INTER (0..n DIV p)) (\n. x (p * n)),l) < e [fact] by SPEC `n DIV p`, given_fact;
            forall x.
                (exists x'. x = p * x' /\ x' IN k /\ 0 <= x' /\ x' <= n DIV p) <=>
                (x IN k /\ p divides x) /\ 0 <= x /\ x <= n [sufficient19] by (ASM_SIMP_TAC [LE_RDIV_EQ; divides; LE_0] THEN ASM_MESON_TAC []), hyp, hyp2, case_hyp, hyp3;
            IMAGE (\n. p * n) (k INTER (0..n DIV p)) =
            {n | n IN k /\ p divides n} INTER (0..n) [sufficient18] by REWRITE_TAC [EXTENSION; IN_IMAGE; IN_ELIM_THM; IN_INTER; IN_NUMSEG], sufficient19;
            (vsum :(num->bool)->(num->real^?2010550)->real^?2010550)
            (IMAGE (\n. p * n) (k INTER (0..n DIV p))) =
            (vsum :(num->bool)->(num->real^?2010550)->real^?2010550)
            ({n | n IN k /\ p divides n} INTER (0..n)) [sufficient17] by AP_TERM_TAC, sufficient18;
            vsum (IMAGE (\n. p * n) (k INTER (0..n DIV p))) x =
            vsum ({n | n IN k /\ p divides n} INTER (0..n)) x [sufficient16] by AP_THM_TAC, hyp, hyp2, case_hyp, hyp3, sufficient17;
            vsum (IMAGE (\n. p * n) (k INTER (0..n DIV p))) x =
            vsum (k INTER (0..n DIV p)) (x o (\n. p * n))
            ==> vsum (k INTER (0..n DIV p)) (x o (\n. p * n)) =
                vsum ({n | n IN k /\ p divides n} INTER (0..n)) x [sufficient15] by DISCH_THEN ((o) SUBST1_TAC SYM), hyp, hyp2, case_hyp, hyp3, sufficient16;
            (FINITE (k INTER (0..n DIV p)) /\
             (forall x y.
                  x IN k INTER (0..n DIV p) /\
                  y IN k INTER (0..n DIV p) /\
                  (\n. p * n) x = (\n. p * n) y
                  ==> x = y)
             ==> vsum (IMAGE (\n. p * n) (k INTER (0..n DIV p))) x =
                 vsum (k INTER (0..n DIV p)) (x o (\n. p * n)))
            ==> vsum (k INTER (0..n DIV p)) (x o (\n. p * n)) =
                vsum ({n | n IN k /\ p divides n} INTER (0..n)) x [sufficient14] by ASM_SIMP_TAC [FINITE_INTER_NUMSEG; EQ_MULT_LCANCEL], hyp, hyp2, case_hyp, hyp3, sufficient15;
            vsum (k INTER (0..n DIV p)) (x o (\n. p * n)) =
            vsum ({n | n IN k /\ p divides n} INTER (0..n)) x [sufficient13] by W (fun (asl, w) -> MP_TAC (PART_MATCH ((o) rand rand) VSUM_IMAGE (lhand w))), hyp, hyp2, case_hyp, hyp3, sufficient14;
            vsum (k INTER (0..n DIV p)) (\n. x (p * n)) =
            vsum ({n | n IN k /\ p divides n} INTER (0..n)) x [sufficient12] by GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [GSYM o_DEF], hyp, hyp2, case_hyp, hyp3, sufficient13;
            ((,) :real^?2010550->real^?2010550->real^?2010550#real^?2010550)
            (vsum (k INTER (0..n DIV p)) (\n. x (p * n))) =
            ((,) :real^?2010550->real^?2010550->real^?2010550#real^?2010550)
            (vsum ({n | n IN k /\ p divides n} INTER (0..n)) x) [sufficient11] by AP_TERM_TAC, sufficient12;
            vsum (k INTER (0..n DIV p)) (\n. x (p * n)),l =
            vsum ({n | n IN k /\ p divides n} INTER (0..n)) x,l [sufficient10] by AP_THM_TAC, hyp, hyp2, case_hyp, hyp3, sufficient11;
            dist (vsum (k INTER (0..n DIV p)) (\n. x (p * n)),l) =
            dist (vsum ({n | n IN k /\ p divides n} INTER (0..n)) x,l) [sufficient9] by AP_TERM_TAC, sufficient10;
            (<) (dist (vsum (k INTER (0..n DIV p)) (\n. x (p * n)),l)) =
            (<) (dist (vsum ({n | n IN k /\ p divides n} INTER (0..n)) x,l)) [sufficient8] by AP_TERM_TAC, sufficient9;
            dist (vsum (k INTER (0..n DIV p)) (\n. x (p * n)),l) < e <=>
            dist (vsum ({n | n IN k /\ p divides n} INTER (0..n)) x,l) < e [sufficient7] by AP_THM_TAC, hyp, hyp2, case_hyp, hyp3, sufficient8;
            dist (vsum (k INTER (0..n DIV p)) (\n. x (p * n)),l) < e
            ==> dist (vsum ({n | n IN k /\ p divides n} INTER (0..n)) x,l) < e [sufficient6] by MATCH_MP_TAC EQ_IMP, sufficient7;
            (N <= n DIV p
             ==> dist (vsum (k INTER (0..n DIV p)) (\n. x (p * n)),l) < e)
            ==> dist (vsum ({n | n IN k /\ p divides n} INTER (0..n)) x,l) < e [sufficient5] by ASM_SIMP_TAC [LE_RDIV_EQ], hyp, hyp2, case_hyp, hyp3, sufficient6;
          qed by MATCH_MP_TAC, sufficient5, fact;
        qed by ASM_REWRITE_TAC [], hyp, hyp2, case_hyp, sufficient4;
        suppose ~(&0 < e) [case_hyp2];
        qed by ASM_REWRITE_TAC [], case_hyp2;
      end;
      (forall e.
           &0 < e
           ==> (exists N.
                    forall n.
                        N <= n
                        ==> dist (vsum (k INTER (0..n)) (\n. x (p * n)),l) <
                            e))
      ==> (forall e.
               &0 < e
               ==> (exists N.
                        forall n.
                            N <= n
                            ==> dist
                                (vsum
                                 ({n | n IN k /\ p divides n} INTER (0..n))
                                 x,
                                 l) <
                                e)) [sufficient2] by MATCH_MP_TAC MONO_FORALL, sufficient3;
    qed by REWRITE_TAC [sums; LIM_SEQUENTIALLY], sufficient2;
  end;
qed by DISCH_THEN (fun th -> then_ (REPEAT STRIP_TAC) (MP_TAC th)), sufficient;
|miz}));;

let EULER_PRODUCT_LEMMA = Miz3_inline.prove
 (`!s ps. &1 < Re s /\ FINITE ps /\ (!p. p IN ps ==> prime p)
          ==> ((\n. Cx(&1) / Cx(&n) cpow s) sums
               (cproduct ps (\p. Cx(&1) - inv(Cx(&p) cpow s)) * zeta s))
       {n | 1 <= n /\ !p. prime p /\ p divides n ==> ~(p IN ps)}`,
  ("@binding:100/pnt.ml:586:4:EULER_PRODUCT_LEMMA:0", {miz|!s ps. (&1 < Re s /\ FINITE ps /\ (forall p. p IN ps ==> prime p)
==> ((\n. Cx (&1) / Cx (&n) cpow s) sums
     cproduct ps (\p. Cx (&1) - inv (Cx (&p) cpow s)) * zeta s)
    {n | 1 <= n /\ (forall p. prime p /\ p divides n ==> ~(p IN ps))})
proof
  forall s.
      &1 < Re s
      ==> (forall ps.
               FINITE ps
               ==> (forall p. p IN ps ==> prime p)
               ==> ((\n. Cx (&1) / Cx (&n) cpow s) sums
                    cproduct ps (\p. Cx (&1) - inv (Cx (&p) cpow s)) *
                    zeta s)
                   {n | 1 <= n /\
                        (forall p.
                             prime p ==> p divides n ==> ~(p IN ps))}) [sufficient]
  proof
    let s be real^2;
    assume &1 < Re s [hyp];
    now [sufficient5]
      let p be num;
      let ps be num->bool;
      thus ((forall p. p IN ps ==> prime p)
       ==> ((\n. Cx (&1) / Cx (&n) cpow s) sums
            cproduct ps (\p. Cx (&1) - inv (Cx (&p) cpow s)) * zeta s)
           {n | 1 <= n /\ (forall p. prime p ==> p divides n ==> ~(p IN ps))}) /\
      ~(p IN ps) /\
      FINITE ps
      ==> (forall p'. p' IN p INSERT ps ==> prime p')
      ==> ((\n. Cx (&1) / Cx (&n) cpow s) sums
           ((Cx (&1) - inv (Cx (&p) cpow s)) *
            cproduct ps (\p. Cx (&1) - inv (Cx (&p) cpow s))) *
           zeta s)
          {n | 1 <= n /\
               (forall p'.
                    prime p' ==> p' divides n ==> ~(p' IN p INSERT ps))}
      proof
        now [sufficient8]
          assume prime p [hyp2];
          assume forall p'. p' IN ps ==> prime p' [hyp3];
          thus ((forall p. p IN ps ==> prime p)
           ==> ((\n. Cx (&1) / Cx (&n) cpow s) sums
                cproduct ps (\p. Cx (&1) - inv (Cx (&p) cpow s)) * zeta s)
               {n | 1 <= n /\ (forall p. prime p ==> p divides n ==> ~(p IN ps))}) /\
          ~(p IN ps) /\
          FINITE ps
          ==> ((\n. Cx (&1) / Cx (&n) cpow s) sums
               ((Cx (&1) - inv (Cx (&p) cpow s)) *
                cproduct ps (\p. Cx (&1) - inv (Cx (&p) cpow s))) *
               zeta s)
              {n | 1 <= n /\
                   (forall p'.
                        prime p' ==> p' divides n ==> ~(p' = p \/ p' IN ps))}
          proof
            ((\n. Cx (&1) / Cx (&n) cpow s) sums
             cproduct ps (\p. Cx (&1) - inv (Cx (&p) cpow s)) * zeta s)
            {n | 1 <= n /\ (forall p. prime p ==> p divides n ==> ~(p IN ps))} /\
            ~(p IN ps) /\
            FINITE ps
            ==> ((\n. Cx (&1) / Cx (&n) cpow s) sums
                 ((Cx (&1) - inv (Cx (&p) cpow s)) *
                  cproduct ps (\p. Cx (&1) - inv (Cx (&p) cpow s))) *
                 zeta s)
                {n | 1 <= n /\
                     (forall p'.
                          prime p' ==> p' divides n ==> ~(p' = p \/ p' IN ps))} [sufficient9]
            proof
              assume ((\n. Cx (&1) / Cx (&n) cpow s) sums
               cproduct ps (\p. Cx (&1) - inv (Cx (&p) cpow s)) * zeta s)
              {n | 1 <= n /\ (forall p. prime p ==> p divides n ==> ~(p IN ps))} /\
              ~(p IN ps) /\
              FINITE ps [hyp4];
              ((\n. Cx (&1) / Cx (&n) cpow s) sums
               cproduct ps (\p. Cx (&1) - inv (Cx (&p) cpow s)) * zeta s)
              {n | 1 <= n /\ (forall p. prime p ==> p divides n ==> ~(p IN ps))} [part] by MESON_TAC, hyp4;
              ~(p IN ps) [part2] by MESON_TAC, hyp4;
              FINITE ps [part3] by MESON_TAC, hyp4;
              ~(p = 0) /\
              (forall x.
                   p * x IN
                   {n | 1 <= n /\ (forall p. prime p ==> p divides n ==> ~(p IN ps))} <=>
                   x IN
                   {n | 1 <= n /\ (forall p. prime p ==> p divides n ==> ~(p IN ps))}) [first]
              proof
                ~(p = 0) [fact] by ASM_MESON_TAC [PRIME_0], hyp, hyp2, hyp3, part, part2, part3;
                now [sufficient21]
                  let m be num;
                  thus ~(m = 0) /\
                  (forall p'. prime p' ==> p' divides p \/ p' divides m ==> ~(p' IN ps)) <=>
                  ~(m = 0) /\ (forall p. prime p ==> p divides m ==> ~(p IN ps))
                  proof
                    cases;
                    suppose m = 0 [case_hyp];
                    qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, part, part2, part3, fact, case_hyp;
                    suppose ~(m = 0) [case_hyp2];
                    qed by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [PRIME_PRIME_FACTOR; PRIME_1]), hyp, hyp2, hyp3, part, part2, part3, fact, case_hyp2;
                  end;
                end;
                forall x.
                    ~(x = 0) /\
                    (forall p'.
                         prime p' ==> p' divides p \/ p' divides x ==> ~(p' IN ps)) <=>
                    ~(x = 0) /\ (forall p. prime p ==> p divides x ==> ~(p IN ps)) [sufficient20] by X_GEN_TAC `m:num`, hyp, hyp2, hyp3, part, part2, part3, fact, sufficient21;
                forall x.
                    1 <= p * x /\
                    (forall p'.
                         prime p' ==> p' divides p \/ p' divides x ==> ~(p' IN ps)) <=>
                    1 <= x /\ (forall p. prime p ==> p divides x ==> ~(p IN ps)) [sufficient19] by ASM_REWRITE_TAC [MULT_EQ_0; ARITH_RULE `1 <= n <=> ~(n = 0)`], hyp, hyp2, hyp3, part, part2, part3, fact, sufficient20;
                forall x.
                    1 <= p * x /\
                    (forall p'. prime p' ==> p' divides p * x ==> ~(p' IN ps)) <=>
                    1 <= x /\ (forall p. prime p ==> p divides x ==> ~(p IN ps)) [sufficient18] by ASM_SIMP_TAC [PRIME_DIVPROD_EQ], hyp, hyp2, hyp3, part, part2, part3, fact, sufficient19;
              qed by ASM_REWRITE_TAC [IN_ELIM_THM], hyp, hyp2, hyp3, part, part2, part3, fact, sufficient18;
              ((\x. Cx (&1) / Cx (&x) cpow s) sums
               inv (Cx (&p) cpow s) *
               cproduct ps (\p. Cx (&1) - inv (Cx (&p) cpow s)) *
               zeta s)
              {x | x IN
                   {n | 1 <= n /\ (forall p. prime p ==> p divides n ==> ~(p IN ps))} /\
                   p divides x}
              ==> ((\n. Cx (&1) / Cx (&n) cpow s) sums
                   ((Cx (&1) - inv (Cx (&p) cpow s)) *
                    cproduct ps (\p. Cx (&1) - inv (Cx (&p) cpow s))) *
                   zeta s)
                  {n | 1 <= n /\
                       (forall p'.
                            prime p' ==> p' divides n ==> ~(p' = p \/ p' IN ps))} [second]
              proof
                ((\x. Cx (&1) / Cx (&x) cpow s) sums
                 cproduct ps (\p. Cx (&1) - inv (Cx (&p) cpow s)) * zeta s)
                ({x | x IN
                      {n | 1 <= n /\ (forall p. prime p ==> p divides n ==> ~(p IN ps))} /\
                      p divides x} UNION
                 {n | 1 <= n /\
                      (forall p'. prime p' ==> p' divides n ==> ~(p' = p \/ p' IN ps))}) /\
                {x | x IN
                     {n | 1 <= n /\ (forall p. prime p ==> p divides n ==> ~(p IN ps))} /\
                     p divides x} INTER
                {n | 1 <= n /\
                     (forall p'. prime p' ==> p' divides n ==> ~(p' = p \/ p' IN ps))} =
                {} [sufficient24]
                proof
                  thus ((\x. Cx (&1) / Cx (&x) cpow s) sums
                   cproduct ps (\p. Cx (&1) - inv (Cx (&p) cpow s)) * zeta s)
                  ({x | x IN
                        {n | 1 <= n /\ (forall p. prime p ==> p divides n ==> ~(p IN ps))} /\
                        p divides x} UNION
                   {n | 1 <= n /\
                        (forall p'. prime p' ==> p' divides n ==> ~(p' = p \/ p' IN ps))})
                  proof
                    {n | 1 <= n /\ (forall p. prime p ==> p divides n ==> ~(p IN ps))} =
                    {x | x IN
                         {n | 1 <= n /\ (forall p. prime p ==> p divides n ==> ~(p IN ps))} /\
                         p divides x} UNION
                    {n | 1 <= n /\
                         (forall p'. prime p' ==> p' divides n ==> ~(p' = p \/ p' IN ps))} [sufficient25] by SET_TAC [], hyp, hyp2, hyp3, part2, part3;
                  qed by FIRST_X_ASSUM
                    (fun th -> then_ (then_ (MP_TAC th) (MATCH_MP_TAC EQ_IMP)) AP_TERM_TAC), hyp, hyp2, hyp3, part, part2, part3, sufficient25;
                  thus {x | x IN
                       {n | 1 <= n /\ (forall p. prime p ==> p divides n ==> ~(p IN ps))} /\
                       p divides x} INTER
                  {n | 1 <= n /\
                       (forall p'. prime p' ==> p' divides n ==> ~(p' = p \/ p' IN ps))} =
                  {} by ASM SET_TAC [], hyp, hyp2, hyp3, part, part2, part3;
                end;
                ((\x. Cx (&1) / Cx (&x) cpow s) sums
                 inv (Cx (&p) cpow s) *
                 cproduct ps (\p. Cx (&1) - inv (Cx (&p) cpow s)) *
                 zeta s +
                 (Cx (&1) - inv (Cx (&p) cpow s)) *
                 cproduct ps (\p. Cx (&1) - inv (Cx (&p) cpow s)) *
                 zeta s)
                ({x | x IN
                      {n | 1 <= n /\ (forall p. prime p ==> p divides n ==> ~(p IN ps))} /\
                      p divides x} UNION
                 {n | 1 <= n /\
                      (forall p'. prime p' ==> p' divides n ==> ~(p' = p \/ p' IN ps))}) /\
                {x | x IN
                     {n | 1 <= n /\ (forall p. prime p ==> p divides n ==> ~(p IN ps))} /\
                     p divides x} INTER
                {n | 1 <= n /\
                     (forall p'. prime p' ==> p' divides n ==> ~(p' = p \/ p' IN ps))} =
                {} [sufficient23] by REWRITE_TAC [COMPLEX_RING `a * x + (Cx(&1) - a) * x = x`], sufficient24;
                ((\x. Cx (&1) / Cx (&x) cpow s) sums
                 inv (Cx (&p) cpow s) *
                 cproduct ps (\p. Cx (&1) - inv (Cx (&p) cpow s)) *
                 zeta s +
                 ((Cx (&1) - inv (Cx (&p) cpow s)) *
                  cproduct ps (\p. Cx (&1) - inv (Cx (&p) cpow s))) *
                 zeta s)
                ({x | x IN
                      {n | 1 <= n /\ (forall p. prime p ==> p divides n ==> ~(p IN ps))} /\
                      p divides x} UNION
                 {n | 1 <= n /\
                      (forall p'. prime p' ==> p' divides n ==> ~(p' = p \/ p' IN ps))}) /\
                {x | x IN
                     {n | 1 <= n /\ (forall p. prime p ==> p divides n ==> ~(p IN ps))} /\
                     p divides x} INTER
                {n | 1 <= n /\
                     (forall p'. prime p' ==> p' divides n ==> ~(p' = p \/ p' IN ps))} =
                {} [sufficient22] by REWRITE_TAC [GSYM COMPLEX_MUL_ASSOC], sufficient23;
              qed by exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"(x sums (k + l)) (s UNION t) /\\\\ s INTER t = {}\\n     ==> (x sums k) s ==> (x sums l) t\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (then_\n                           (then_\n                              (then_\n                                 (then_\n                                    (then_\n                                       (then_\n                                          (then_\n                                             (then_\n                                                (then_ (REPEAT GEN_TAC)\n                                                   (DISCH_THEN\n                                                      (CONJUNCTS_THEN2 MP_TAC\n                                                         ASSUME_TAC)))\n                                                (REWRITE_TAC [IMP_IMP]))\n                                             (REWRITE_TAC [sums]))\n                                          (DISCH_THEN\n                                             ((o) MP_TAC (MATCH_MP LIM_SUB))))\n                                       (REWRITE_TAC [VECTOR_ADD_SUB]))\n                                    (MATCH_MP_TAC EQ_IMP)) AP_THM_TAC)\n                              AP_THM_TAC) AP_TERM_TAC) ABS_TAC)\n                     (ASM_SIMP_TAC\n                        [SET_RULE\n                           (parse_term\n                              \"s INTER t = {}\\n      ==> t INTER u = (((s UNION t) INTER u) DIFF (s INTER u))\")]))\n                  (CONV_TAC SYM_CONV)) (MATCH_MP_TAC VSUM_DIFF))\n            (REWRITE_TAC [FINITE_INTER_NUMSEG])) (SET_TAC []))) in\nMATCH_MP_TAC lemma", hyp, hyp2, hyp3, part, part2, part3, sufficient22;
              (~(p = 0) /\
               (forall x.
                    p * x IN
                    {n | 1 <= n /\ (forall p. prime p ==> p divides n ==> ~(p IN ps))} <=>
                    x IN
                    {n | 1 <= n /\ (forall p. prime p ==> p divides n ==> ~(p IN ps))})
               ==> ((\x. Cx (&1) / Cx (&x) cpow s) sums
                    inv (Cx (&p) cpow s) *
                    cproduct ps (\p. Cx (&1) - inv (Cx (&p) cpow s)) *
                    zeta s)
                   {x | x IN
                        {n | 1 <= n /\
                             (forall p. prime p ==> p divides n ==> ~(p IN ps))} /\
                        p divides x})
              ==> ((\n. Cx (&1) / Cx (&n) cpow s) sums
                   ((Cx (&1) - inv (Cx (&p) cpow s)) *
                    cproduct ps (\p. Cx (&1) - inv (Cx (&p) cpow s))) *
                   zeta s)
                  {n | 1 <= n /\
                       (forall p'.
                            prime p' ==> p' divides n ==> ~(p' = p \/ p' IN ps))} [sufficient17] by ANTS_TAC, hyp, hyp2, hyp3, part, part2, part3, first, second;
              ((\x. Cx (&1) / Cx (&(p * x)) cpow s) sums
               inv (Cx (&p) cpow s) *
               cproduct ps (\p. Cx (&1) - inv (Cx (&p) cpow s)) *
               zeta s)
              {n | 1 <= n /\ (forall p. prime p ==> p divides n ==> ~(p IN ps))}
              ==> ((\n. Cx (&1) / Cx (&n) cpow s) sums
                   ((Cx (&1) - inv (Cx (&p) cpow s)) *
                    cproduct ps (\p. Cx (&1) - inv (Cx (&p) cpow s))) *
                   zeta s)
                  {n | 1 <= n /\
                       (forall p'.
                            prime p' ==> p' divides n ==> ~(p' = p \/ p' IN ps))} [sufficient16] by DISCH_THEN
                ((o) MP_TAC
                   (MATCH_MP
                      (REWRITE_RULE []
                         (ISPEC `\n. Cx(&1) / Cx(&n) cpow s`
                            SERIES_DIVISORS_LEMMA)))), hyp, hyp2, hyp3, part, part2, part3, sufficient17;
              ((\x. Cx (&1) / (Cx (&p) * Cx (&x)) cpow s) sums
               inv (Cx (&p) cpow s) *
               cproduct ps (\p. Cx (&1) - inv (Cx (&p) cpow s)) *
               zeta s)
              {n | 1 <= n /\ (forall p. prime p ==> p divides n ==> ~(p IN ps))}
              ==> ((\n. Cx (&1) / Cx (&n) cpow s) sums
                   ((Cx (&1) - inv (Cx (&p) cpow s)) *
                    cproduct ps (\p. Cx (&1) - inv (Cx (&p) cpow s))) *
                   zeta s)
                  {n | 1 <= n /\
                       (forall p'.
                            prime p' ==> p' divides n ==> ~(p' = p \/ p' IN ps))} [sufficient15] by REWRITE_TAC [GSYM CX_MUL; REAL_OF_NUM_MUL], sufficient16;
              ((\x. Cx (&1) / (Cx (&p) cpow s * Cx (&x) cpow s)) sums
               inv (Cx (&p) cpow s) *
               cproduct ps (\p. Cx (&1) - inv (Cx (&p) cpow s)) *
               zeta s)
              {n | 1 <= n /\ (forall p. prime p ==> p divides n ==> ~(p IN ps))}
              ==> ((\n. Cx (&1) / Cx (&n) cpow s) sums
                   ((Cx (&1) - inv (Cx (&p) cpow s)) *
                    cproduct ps (\p. Cx (&1) - inv (Cx (&p) cpow s))) *
                   zeta s)
                  {n | 1 <= n /\
                       (forall p'.
                            prime p' ==> p' divides n ==> ~(p' = p \/ p' IN ps))} [sufficient14] by ASM_SIMP_TAC [GSYM CPOW_MUL_REAL; REAL_CX; RE_CX; REAL_POS], hyp, hyp2, hyp3, part, part2, part3, sufficient15;
              ((\x. Cx (&1) * inv (Cx (&p) cpow s * Cx (&x) cpow s)) sums
               inv (Cx (&p) cpow s) *
               cproduct ps (\p. Cx (&1) - inv (Cx (&p) cpow s)) *
               zeta s)
              {n | 1 <= n /\ (forall p. prime p ==> p divides n ==> ~(p IN ps))}
              ==> ((\n. Cx (&1) * inv (Cx (&n) cpow s)) sums
                   ((Cx (&1) - inv (Cx (&p) cpow s)) *
                    cproduct ps (\p. Cx (&1) - inv (Cx (&p) cpow s))) *
                   zeta s)
                  {n | 1 <= n /\
                       (forall p'.
                            prime p' ==> p' divides n ==> ~(p' = p \/ p' IN ps))} [sufficient13] by REWRITE_TAC [GSYM complex_div], sufficient14;
              ((\x. Cx (&1) * inv (Cx (&p) cpow s) * inv (Cx (&x) cpow s)) sums
               inv (Cx (&p) cpow s) *
               cproduct ps (\p. Cx (&1) - inv (Cx (&p) cpow s)) *
               zeta s)
              {n | 1 <= n /\ (forall p. prime p ==> p divides n ==> ~(p IN ps))}
              ==> ((\n. Cx (&1) * inv (Cx (&n) cpow s)) sums
                   ((Cx (&1) - inv (Cx (&p) cpow s)) *
                    cproduct ps (\p. Cx (&1) - inv (Cx (&p) cpow s))) *
                   zeta s)
                  {n | 1 <= n /\
                       (forall p'.
                            prime p' ==> p' divides n ==> ~(p' = p \/ p' IN ps))} [sufficient12] by REWRITE_TAC [GSYM COMPLEX_INV_MUL], sufficient13;
              ((\x. inv (Cx (&p) cpow s) * Cx (&1) * inv (Cx (&x) cpow s)) sums
               inv (Cx (&p) cpow s) *
               cproduct ps (\p. Cx (&1) - inv (Cx (&p) cpow s)) *
               zeta s)
              {n | 1 <= n /\ (forall p. prime p ==> p divides n ==> ~(p IN ps))}
              ==> ((\n. Cx (&1) * inv (Cx (&n) cpow s)) sums
                   ((Cx (&1) - inv (Cx (&p) cpow s)) *
                    cproduct ps (\p. Cx (&1) - inv (Cx (&p) cpow s))) *
                   zeta s)
                  {n | 1 <= n /\
                       (forall p'.
                            prime p' ==> p' divides n ==> ~(p' = p \/ p' IN ps))} [sufficient11] by ONCE_REWRITE_TAC
                [COMPLEX_RING `x * Cx(&1) * y = Cx(&1) * x * y`], sufficient12;
              ((\x. inv (Cx (&p) cpow s) * (\n. Cx (&1) / Cx (&n) cpow s) x) sums
               inv (Cx (&p) cpow s) *
               cproduct ps (\p. Cx (&1) - inv (Cx (&p) cpow s)) *
               zeta s)
              {n | 1 <= n /\ (forall p. prime p ==> p divides n ==> ~(p IN ps))}
              ==> ((\n. Cx (&1) / Cx (&n) cpow s) sums
                   ((Cx (&1) - inv (Cx (&p) cpow s)) *
                    cproduct ps (\p. Cx (&1) - inv (Cx (&p) cpow s))) *
                   zeta s)
                  {n | 1 <= n /\
                       (forall p'.
                            prime p' ==> p' divides n ==> ~(p' = p \/ p' IN ps))} [sufficient10] by REWRITE_TAC [complex_div], sufficient11;
            qed by FIRST_ASSUM
              ((o) ((o) MP_TAC (SPEC `inv(Cx(&p) cpow s)`))
                 (MATCH_MP SERIES_COMPLEX_LMUL)), hyp, hyp2, hyp3, part, part2, part3, sufficient10;
          qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, sufficient9;
        end;
        ((forall p. p IN ps ==> prime p)
         ==> ((\n. Cx (&1) / Cx (&n) cpow s) sums
              cproduct ps (\p. Cx (&1) - inv (Cx (&p) cpow s)) * zeta s)
             {n | 1 <= n /\ (forall p. prime p ==> p divides n ==> ~(p IN ps))}) /\
        ~(p IN ps) /\
        FINITE ps
        ==> prime p /\ (forall p'. p' IN ps ==> prime p')
        ==> ((\n. Cx (&1) / Cx (&n) cpow s) sums
             ((Cx (&1) - inv (Cx (&p) cpow s)) *
              cproduct ps (\p. Cx (&1) - inv (Cx (&p) cpow s))) *
             zeta s)
            {n | 1 <= n /\
                 (forall p'.
                      prime p' ==> p' divides n ==> ~(p' = p \/ p' IN ps))} [sufficient7] by DISCH_THEN (fun th -> then_ STRIP_TAC (MP_TAC th)), hyp, sufficient8;
        ((forall p. p IN ps ==> prime p)
         ==> ((\n. Cx (&1) / Cx (&n) cpow s) sums
              cproduct ps (\p. Cx (&1) - inv (Cx (&p) cpow s)) * zeta s)
             {n | 1 <= n /\ (forall p. prime p ==> p divides n ==> ~(p IN ps))}) /\
        ~(p IN ps) /\
        FINITE ps
        ==> (forall p'. (p' = p ==> prime p') /\ (p' IN ps ==> prime p'))
        ==> ((\n. Cx (&1) / Cx (&n) cpow s) sums
             ((Cx (&1) - inv (Cx (&p) cpow s)) *
              cproduct ps (\p. Cx (&1) - inv (Cx (&p) cpow s))) *
             zeta s)
            {n | 1 <= n /\
                 (forall p'.
                      prime p' ==> p' divides n ==> ~(p' = p \/ p' IN ps))} [sufficient6] by SIMP_TAC [FORALL_AND_THM; LEFT_FORALL_IMP_THM; EXISTS_REFL], hyp, sufficient7;
      qed by REWRITE_TAC
        [IN_INSERT; TAUT `a \/ b ==> c <=> (a ==> c) /\ (b ==> c)`], sufficient6;
    end;
    forall x ps.
        ((forall p. p IN ps ==> prime p)
         ==> ((\n. Cx (&1) / Cx (&n) cpow s) sums
              cproduct ps (\p. Cx (&1) - inv (Cx (&p) cpow s)) * zeta s)
             {n | 1 <= n /\
                  (forall p. prime p ==> p divides n ==> ~(p IN ps))}) /\
        ~(x IN ps) /\
        FINITE ps
        ==> (forall p. p IN x INSERT ps ==> prime p)
        ==> ((\n. Cx (&1) / Cx (&n) cpow s) sums
             ((Cx (&1) - inv (Cx (&x) cpow s)) *
              cproduct ps (\p. Cx (&1) - inv (Cx (&p) cpow s))) *
             zeta s)
            {n | 1 <= n /\
                 (forall p.
                      prime p ==> p divides n ==> ~(p IN x INSERT ps))} [sufficient4] by MAP_EVERY X_GEN_TAC [`p:num`; `ps:num->bool`], hyp, sufficient5;
    ((forall p. p IN {} ==> prime p)
     ==> ((\n. Cx (&1) / Cx (&n) cpow s) sums Cx (&1) * zeta s)
         {n | 1 <= n /\ (forall p. prime p ==> p divides n ==> ~(p IN {}))}) /\
    (forall x ps.
         ((forall p. p IN ps ==> prime p)
          ==> ((\n. Cx (&1) / Cx (&n) cpow s) sums
               cproduct ps (\p. Cx (&1) - inv (Cx (&p) cpow s)) * zeta s)
              {n | 1 <= n /\
                   (forall p. prime p ==> p divides n ==> ~(p IN ps))}) /\
         ~(x IN ps) /\
         FINITE ps
         ==> (forall p. p IN x INSERT ps ==> prime p)
         ==> ((\n. Cx (&1) / Cx (&n) cpow s) sums
              ((Cx (&1) - inv (Cx (&x) cpow s)) *
               cproduct ps (\p. Cx (&1) - inv (Cx (&p) cpow s))) *
              zeta s)
             {n | 1 <= n /\
                  (forall p.
                       prime p ==> p divides n ==> ~(p IN x INSERT ps))}) [sufficient3] by exec_tactic "ASM_SIMP_TAC [ZETA_CONVERGES; COMPLEX_MUL_LID; NOT_IN_EMPTY; GSYM from]", hyp, sufficient4;
    ((forall p. p IN {} ==> prime p)
     ==> ((\n. Cx (&1) / Cx (&n) cpow s) sums
          cproduct {} (\p. Cx (&1) - inv (Cx (&p) cpow s)) * zeta s)
         {n | 1 <= n /\ (forall p. prime p ==> p divides n ==> ~(p IN {}))}) /\
    (forall x ps.
         ((forall p. p IN ps ==> prime p)
          ==> ((\n. Cx (&1) / Cx (&n) cpow s) sums
               cproduct ps (\p. Cx (&1) - inv (Cx (&p) cpow s)) * zeta s)
              {n | 1 <= n /\
                   (forall p. prime p ==> p divides n ==> ~(p IN ps))}) /\
         ~(x IN ps) /\
         FINITE ps
         ==> (forall p. p IN x INSERT ps ==> prime p)
         ==> ((\n. Cx (&1) / Cx (&n) cpow s) sums
              cproduct (x INSERT ps) (\p. Cx (&1) - inv (Cx (&p) cpow s)) *
              zeta s)
             {n | 1 <= n /\
                  (forall p.
                       prime p ==> p divides n ==> ~(p IN x INSERT ps))}) [sufficient2] by SIMP_TAC [CPRODUCT_CLAUSES], hyp, sufficient3;
  qed by MATCH_MP_TAC FINITE_INDUCT_STRONG, sufficient2;
qed by REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let SUMMABLE_SUBZETA = Miz3_inline.prove
 (`!s t. &1 < Re s /\ ~(0 IN t)
         ==> summable t (\n. Cx (&1) / Cx (&n) cpow s)`,
  ("@binding:100/pnt.ml:636:4:SUMMABLE_SUBZETA:0", {miz|forall s t.
    &1 < Re s /\ ~(0 IN t)
    ==> summable t (\n. Cx (&1) / Cx (&n) cpow s)
proof
  let s be real^2;
  let t be num->bool;
  assume &1 < Re s /\ ~(0 IN t) [hyp];
  exists t'.
      t SUBSET t' /\
      summable t'
      (\i. if i IN t then (\n. Cx (&1) / Cx (&n) cpow s) i else vec 0) [sufficient]
  proof
    take ((from :num->num->bool)
     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))));
    thus ((((SUBSET) :(num->bool)->(num->bool)->bool) (t :num->bool))
     ((from :num->num->bool)
      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))) by (REWRITE_TAC [SUBSET; IN_FROM] THEN ASM_MESON_TAC [LE_1]), hyp;
    thus (((summable :(num->bool)->(num->real^2)->bool)
      ((from :num->num->bool)
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
     (\(i :num).
      ((((COND :bool->real^2->real^2->real^2)
         ((((IN) :num->(num->bool)->bool) (i :num)) (t :num->bool)))
        ((\(n :num).
          (((complex_div :real^2->real^2->real^2)
            ((Cx :real->real^2)
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((((cpow) :real^2->real^2->real^2)
             ((Cx :real->real^2) ((real_of_num :num->real) (n :num))))
            (s :real^2)))) (i :num)))
       ((vec :num->real^2) ((NUMERAL :num->num) (_0 :num))))))
    proof
      (((?) :((num->real^2)->bool)->bool)
       (\(g :num->real^2).
        ((((/\) :bool->bool->bool)
          (((summable :(num->bool)->(num->real^2)->bool)
            ((from :num->num->bool)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
           (g :num->real^2)))
         ((((/\) :bool->bool->bool)
           (((!) :(num->bool)->bool)
            (\(n :num).
             ((((==>) :bool->bool->bool)
               ((((IN) :num->(num->bool)->bool) (n :num))
                ((from :num->num->bool)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((((/\) :bool->bool->bool)
                ((real :real^2->bool) ((g :num->real^2) (n :num))))
               (((real_le :real->real->bool)
                 ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
                ((Re :real^2->real) ((g :num->real^2) (n :num)))))))))
          (((?) :(num->bool)->bool)
           (\(N :num).
            (((!) :(num->bool)->bool)
             (\(n :num).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((>=) :num->num->bool) (n :num)) (N :num)))
                 ((((IN) :num->(num->bool)->bool) (n :num))
                  ((from :num->num->bool)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
               (((real_le :real->real->bool)
                 ((vector_norm :real^2->real)
                  ((\(i :num).
                    ((((COND :bool->real^2->real^2->real^2)
                       ((((IN) :num->(num->bool)->bool) (i :num))
                        (t :num->bool)))
                      ((\(n :num).
                        (((complex_div :real^2->real^2->real^2)
                          ((Cx :real->real^2)
                           ((real_of_num :num->real)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((((cpow) :real^2->real^2->real^2)
                           ((Cx :real->real^2)
                            ((real_of_num :num->real) (n :num))))
                          (s :real^2)))) (i :num)))
                     ((vec :num->real^2) ((NUMERAL :num->num) (_0 :num)))))
                   (n :num))))
                ((vector_norm :real^2->real) ((g :num->real^2) (n :num))))))))))))) [sufficient2]
      proof
        take \n. Cx (&1) / Cx (&n) cpow Cx (Re s);
        (((summable :(num->bool)->(num->real^2)->bool)
          ((from :num->num->bool)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
         (\(n :num).
          (((complex_div :real^2->real^2->real^2)
            ((Cx :real->real^2)
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((((cpow) :real^2->real^2->real^2)
             ((Cx :real->real^2) ((real_of_num :num->real) (n :num))))
            ((Cx :real->real^2) ((Re :real^2->real) (s :real^2))))))) [branch]
        proof
          (((?) :(real^2->bool)->bool)
           (\(l :real^2).
            (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
               (\(n :num).
                (((complex_div :real^2->real^2->real^2)
                  ((Cx :real->real^2)
                   ((real_of_num :num->real)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((cpow) :real^2->real^2->real^2)
                   ((Cx :real->real^2) ((real_of_num :num->real) (n :num))))
                  ((Cx :real->real^2) ((Re :real^2->real) (s :real^2)))))))
              (l :real^2))
             ((from :num->num->bool)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))) [sufficient3]
          proof
            take zeta (Cx (Re s));
            &1 < Re (Cx (Re s)) [sufficient4] by ASM_REWRITE_TAC [RE_CX], hyp;
          qed by MATCH_MP_TAC ZETA_CONVERGES, sufficient4;
        qed by REWRITE_TAC [summable], sufficient3;
        (((!) :(num->bool)->bool)
         (\(n :num).
          ((((==>) :bool->bool->bool)
            ((((IN) :num->(num->bool)->bool) (n :num))
             ((from :num->num->bool)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((((/\) :bool->bool->bool)
             ((real :real^2->bool)
              ((\(n :num).
                (((complex_div :real^2->real^2->real^2)
                  ((Cx :real->real^2)
                   ((real_of_num :num->real)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((cpow) :real^2->real^2->real^2)
                   ((Cx :real->real^2) ((real_of_num :num->real) (n :num))))
                  ((Cx :real->real^2) ((Re :real^2->real) (s :real^2))))))
               (n :num))))
            (((real_le :real->real->bool)
              ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
             ((Re :real^2->real)
              ((\(n :num).
                (((complex_div :real^2->real^2->real^2)
                  ((Cx :real->real^2)
                   ((real_of_num :num->real)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((cpow) :real^2->real^2->real^2)
                   ((Cx :real->real^2) ((real_of_num :num->real) (n :num))))
                  ((Cx :real->real^2) ((Re :real^2->real) (s :real^2))))))
               (n :num)))))))) [branch2] by SIMP_TAC
          [IN_FROM;
          LE_1;
          CPOW_REAL_REAL;
          REAL_CX;
          RE_CX;
          REAL_OF_NUM_LT;
          GSYM CX_DIV;
          REAL_LE_DIV;
          REAL_POS;
          REAL_EXP_POS_LE];
        (((?) :(num->bool)->bool)
         (\(N :num).
          (((!) :(num->bool)->bool)
           (\(n :num).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((>=) :num->num->bool) (n :num)) (N :num)))
               ((((IN) :num->(num->bool)->bool) (n :num))
                ((from :num->num->bool)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
             (((real_le :real->real->bool)
               ((vector_norm :real^2->real)
                ((\(i :num).
                  ((((COND :bool->real^2->real^2->real^2)
                     ((((IN) :num->(num->bool)->bool) (i :num)) (t :num->bool)))
                    ((\(n :num).
                      (((complex_div :real^2->real^2->real^2)
                        ((Cx :real->real^2)
                         ((real_of_num :num->real)
                          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                       ((((cpow) :real^2->real^2->real^2)
                         ((Cx :real->real^2)
                          ((real_of_num :num->real) (n :num)))) (s :real^2))))
                     (i :num)))
                   ((vec :num->real^2) ((NUMERAL :num->num) (_0 :num)))))
                 (n :num))))
              ((vector_norm :real^2->real)
               ((\(n :num).
                 (((complex_div :real^2->real^2->real^2)
                   ((Cx :real->real^2)
                    ((real_of_num :num->real)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((((cpow) :real^2->real^2->real^2)
                    ((Cx :real->real^2) ((real_of_num :num->real) (n :num))))
                   ((Cx :real->real^2) ((Re :real^2->real) (s :real^2))))))
                (n :num))))))))) [branch3]
        proof
          take 0;
          forall n.
              1 <= n
              ==> norm (if n IN t then Cx (&1) / Cx (&n) cpow s else vec 0) <=
                  norm (Cx (&1) / Cx (&n) cpow Cx (Re s)) [sufficient5]
          proof
            let n be num;
            assume 1 <= n [hyp2];
            cases;
            suppose n IN t [case_hyp];
              norm (Cx (&1) / Cx (&n) cpow s) <=
              norm (Cx (&1) / Cx (&n) cpow Cx (Re s)) [reduced] by ASM_SIMP_TAC
                [COMPLEX_NORM_DIV;
                NORM_CPOW_REAL;
                REAL_CX;
                RE_CX;
                REAL_LE_REFL;
                REAL_OF_NUM_LT;
                LE_1], hyp2;
            qed by REWRITE_TAC, case_hyp, reduced;
            suppose ~(n IN t) [case_hyp2];
            qed by ASM_REWRITE_TAC [NORM_0; NORM_POS_LE], case_hyp2;
          end;
        qed by REWRITE_TAC [GE; LE_0; IN_FROM], sufficient5;
      qed by REPEAT CONJ_TAC, hyp, branch, branch2, branch3;
    qed by MATCH_MP_TAC SERIES_COMPARISON_COMPLEX, sufficient2;
  end;
qed by MATCH_MP_TAC SUMMABLE_SUBSET, sufficient;
|miz}));;

let EULER_PRODUCT_MULTIPLY = prove
 (`!s. &1 < Re s
       ==> ((\n. cproduct {p | prime p /\ p <= n}
                          (\p. Cx(&1) - inv(Cx(&p) cpow s)) * zeta s)
            --> Cx(&1)) sequentially`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC
    `\n. infsum {m | 1 <= m /\ !p. prime p /\ p divides m
                                   ==> ~(p IN {p | prime p /\ p <= n})}
                (\n. Cx (&1) / Cx (&n) cpow s)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `n:num` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC INFSUM_UNIQUE THEN
    MATCH_MP_TAC EULER_PRODUCT_LEMMA THEN
    ASM_SIMP_TAC[IN_ELIM_THM] THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `0..n` THEN REWRITE_TAC[FINITE_NUMSEG] THEN
    SIMP_TAC[SUBSET; IN_ELIM_THM; LE_0; IN_NUMSEG];
    ALL_TAC] THEN
  REWRITE_TAC[LIM_SEQUENTIALLY] THEN X_GEN_TAC `e:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `?l. ((\n. Cx (&1) / Cx (&n) cpow Cx(Re s)) sums l) (from 1)`
  MP_TAC THENL
   [MP_TAC(SPEC `Cx(Re s)` ZETA_CONVERGES) THEN
    ASM_SIMP_TAC[RE_CX] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SERIES_CAUCHY] THEN
  DISCH_THEN(MP_TAC o SPEC `e / &2`) THEN ASM_REWRITE_TAC[REAL_HALF; GE] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`s:complex`;
                 `{m | 1 <= m /\ (!p. prime p /\ p divides m ==> n < p)}`]
                SUMMABLE_SUBZETA) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; ARITH] THEN
  REWRITE_TAC[GSYM SUMS_INFSUM] THEN REWRITE_TAC[sums; LIM_SEQUENTIALLY] THEN
  DISCH_THEN(MP_TAC o SPEC `e / &2`) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `N2:num` (MP_TAC o SPEC `N1 + N2 + 1`)) THEN
  ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN SIMP_TAC[NOT_LE] THEN
  MATCH_MP_TAC(REAL_ARITH
   `dist(x,z) < e / &2 /\ dist(y,z) <= dist(x,y) + dist(x,z)
    ==> dist(x,y) < e / &2 ==> dist(y,z) < e`) THEN
  CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[DIST_TRIANGLE; DIST_SYM]] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `N1 + N2 + 1`) THEN
  MATCH_MP_TAC(REAL_ARITH `x <= y ==> y < e ==> x < e`) THEN
  REWRITE_TAC[dist] THEN SUBGOAL_THEN
   `vsum
     ({m | 1 <= m /\ (!p. prime p /\ p divides m ==> n < p)} INTER
      (0..N1 + N2 + 1))
     (\n. Cx (&1) / Cx (&n) cpow s) - Cx(&1) =
    vsum
     (({m | 1 <= m /\ (!p. prime p /\ p divides m ==> n < p)} INTER
       (0..N1 + N2 + 1)) DELETE 1)
     (\n. Cx (&1) / Cx (&n) cpow s)`
  SUBST1_TAC THENL
   [SIMP_TAC[VSUM_DELETE_CASES; FINITE_INTER_NUMSEG] THEN
    REWRITE_TAC[IN_ELIM_THM; DIVIDES_ONE; IN_INTER] THEN
    REWRITE_TAC[CPOW_1; COMPLEX_DIV_1] THEN
    REWRITE_TAC[MESON[] `(!x. P x /\ x = 1 ==> Q x) <=> P 1 ==> Q 1`] THEN
    REWRITE_TAC[PRIME_1; IN_NUMSEG; ARITH; ARITH_RULE `1 <= a + b + 1`];
    ALL_TAC] THEN
  MATCH_MP_TAC COMPLEX_NORM_VSUM_BOUND_SUBSET THEN
  REWRITE_TAC[FINITE_INTER_NUMSEG] THEN CONJ_TAC THENL
   [SIMP_TAC[SUBSET; IN_DELETE; IN_INTER; IN_ELIM_THM; IN_NUMSEG; IN_FROM] THEN
    ASM_MESON_TAC[PRIME_FACTOR; DIVIDES_LE; NUM_REDUCE_CONV `1 <= 0`;
                  LT_IMP_LE; LE_TRANS];
    ALL_TAC] THEN
  X_GEN_TAC `m:num` THEN REWRITE_TAC[IN_INTER; IN_FROM] THEN STRIP_TAC THEN
  REWRITE_TAC[complex_div; COMPLEX_MUL_LID; COMPLEX_NORM_INV] THEN
  ASM_SIMP_TAC[CPOW_REAL_REAL; REAL_CX; RE_CX; REAL_OF_NUM_LT; LE_1;
               NORM_CPOW_REAL] THEN
  SIMP_TAC[REAL_INV; REAL_CX; GSYM CX_INV; RE_CX; REAL_LE_REFL]);;

let ZETA_NONZERO_LEMMA = Miz3_inline.prove
 (`!s. &1 < Re s ==> ~(zeta s = Cx(&0))`,
  ("@binding:100/pnt.ml:726:4:ZETA_NONZERO_LEMMA:0", {miz|forall s. &1 < Re s ==> ~(zeta s = Cx (&0))
proof
  now [sufficient]
    let s be real^2;
    assume &1 < Re s [hyp];
    assume zeta s = Cx (&0) [hyp2];
    thus false
    proof
      ((\n.
            cproduct {p | prime p /\ p <= n}
            (\p. Cx (&1) - inv (Cx (&p) cpow s)) *
            zeta s) -->
       Cx (&1))
      sequentially [fact] by MATCH_MP EULER_PRODUCT_MULTIPLY, hyp;
      now [sufficient6]
        let n be num;
        thus (n <= n
         ==> dist
             (cproduct {p | prime p /\ p <= n}
              (\p. Cx (&1) - inv (Cx (&p) cpow s)) *
              zeta s,
              Cx (&1)) <
             &1 / &2)
        ==> false
        proof
          ~(dist (Cx (&0),Cx (&1)) < &1 / &2) [sufficient7] by (REWRITE_TAC [dist; COMPLEX_SUB_LZERO; NORM_NEG; COMPLEX_NORM_CX] THEN CONV_TAC REAL_RAT_REDUCE_CONV), hyp, hyp2;
        qed by ASM_REWRITE_TAC [COMPLEX_MUL_RZERO; LE_REFL], hyp, hyp2, sufficient7;
      end;
      ~(exists N.
            forall n.
                N <= n
                ==> dist
                    (cproduct {p | prime p /\ p <= n}
                     (\p. Cx (&1) - inv (Cx (&p) cpow s)) *
                     zeta s,
                     Cx (&1)) <
                    &1 / &2) [sufficient5] by DISCH_THEN
        (X_CHOOSE_THEN `n:num`
           ((o) MP_TAC (SPEC `n:num`))), hyp, hyp2, sufficient6;
      (&0 < &1 / &2
       ==> (exists N.
                forall n.
                    N <= n
                    ==> dist
                        (cproduct {p | prime p /\ p <= n}
                         (\p. Cx (&1) - inv (Cx (&p) cpow s)) *
                         zeta s,
                         Cx (&1)) <
                        &1 / &2))
      ==> false [sufficient4] by CONV_TAC REAL_RAT_REDUCE_CONV, hyp, hyp2, sufficient5;
      ~(forall e.
            &0 < e
            ==> (exists N.
                     forall n.
                         N <= n
                         ==> dist
                             (cproduct {p | prime p /\ p <= n}
                              (\p. Cx (&1) - inv (Cx (&p) cpow s)) *
                              zeta s,
                              Cx (&1)) <
                             e)) [sufficient3] by DISCH_THEN ((o) MP_TAC (SPEC `&1 / &2`)), hyp, hyp2, sufficient4;
      ((\n.
            cproduct {p | prime p /\ p <= n}
            (\p. Cx (&1) - inv (Cx (&p) cpow s)) *
            zeta s) -->
       Cx (&1))
      sequentially
      ==> false [sufficient2] by REWRITE_TAC [LIM_SEQUENTIALLY], sufficient3;
    qed by MATCH_MP_TAC, sufficient2, fact;
  end;
qed by REPEAT STRIP_TAC, sufficient;
|miz}));;

let EULER_PRODUCT = Miz3_inline.prove
 (`!s. &1 < Re s
       ==> ((\n. cproduct {p | prime p /\ p <= n}
                          (\p. inv(Cx(&1) - inv(Cx(&p) cpow s))))
            --> zeta(s)) sequentially`,
  ("@binding:100/pnt.ml:737:4:EULER_PRODUCT:0", {miz|!s. (&1 < Re s
==> ((\n.
          cproduct {p | prime p /\ p <= n}
          (\p. inv (Cx (&1) - inv (Cx (&p) cpow s)))) -->
     zeta s)
    sequentially)
proof
  let s be real^2;
  assume &1 < Re s [hyp];
  ((\n.
        cproduct {p | prime p /\ p <= n}
        (\p. Cx (&1) - inv (Cx (&p) cpow s)) *
        zeta s) -->
   Cx (&1))
  sequentially [fact] by MATCH_MP EULER_PRODUCT_MULTIPLY, hyp;
  ((\x.
        cproduct {p | prime p /\ p <= x}
        (\p. Cx (&1) - inv (Cx (&p) cpow s)) *
        zeta s *
        inv (zeta s)) -->
   inv (zeta s))
  sequentially
  ==> ((\n.
            inv
            (cproduct {p | prime p /\ p <= n}
            (\p. inv (Cx (&1) - inv (Cx (&p) cpow s))))) -->
       inv (zeta s))
      sequentially [sufficient6] by ASM_SIMP_TAC [ZETA_NONZERO_LEMMA; COMPLEX_MUL_RINV; COMPLEX_MUL_RID; GSYM CPRODUCT_INV; FINITE_ATMOST; COMPLEX_INV_INV], hyp;
  ((\x.
        (\n.
             cproduct {p | prime p /\ p <= n}
             (\p. Cx (&1) - inv (Cx (&p) cpow s)) *
             zeta s)
        x *
        inv (zeta s)) -->
   Cx (&1) * inv (zeta s))
  sequentially
  ==> ((\n.
            inv
            (cproduct {p | prime p /\ p <= n}
            (\p. inv (Cx (&1) - inv (Cx (&p) cpow s))))) -->
       inv (zeta s))
      sequentially [sufficient5] by REWRITE_TAC [COMPLEX_MUL_LID; GSYM COMPLEX_MUL_ASSOC], sufficient6;
  ((\n.
        cproduct {p | prime p /\ p <= n}
        (\p. Cx (&1) - inv (Cx (&p) cpow s)) *
        zeta s) -->
   Cx (&1))
  sequentially
  ==> ((\n.
            inv
            (cproduct {p | prime p /\ p <= n}
            (\p. inv (Cx (&1) - inv (Cx (&p) cpow s))))) -->
       inv (zeta s))
      sequentially [sufficient4] by DISCH_THEN
    ((o) ((o) MP_TAC (SPEC `inv(zeta(s))`))
       (MATCH_MP LIM_COMPLEX_RMUL)), hyp, sufficient5;
  ((\n.
        inv
        (cproduct {p | prime p /\ p <= n}
        (\p. inv (Cx (&1) - inv (Cx (&p) cpow s))))) -->
   inv (zeta s))
  sequentially [sufficient3] by MATCH_MP_TAC, sufficient4, fact;
  ((\n.
        inv
        (cproduct {p | prime p /\ p <= n}
        (\p. inv (Cx (&1) - inv (Cx (&p) cpow s))))) -->
   inv (zeta s))
  sequentially /\
  ~(inv (zeta s) = Cx (&0)) [sufficient2] by ASM_SIMP_TAC [COMPLEX_INV_EQ_0; ZETA_NONZERO_LEMMA], hyp, sufficient3;
  ((\n.
        inv
        (inv
        (cproduct {p | prime p /\ p <= n}
        (\p. inv (Cx (&1) - inv (Cx (&p) cpow s)))))) -->
   inv (inv (zeta s)))
  sequentially [sufficient] by MATCH_MP_TAC LIM_COMPLEX_INV, sufficient2;
qed by GEN_REWRITE_TAC (PAT_CONV `\x. ((\n. x) --> x) sq`)
  [GSYM COMPLEX_INV_INV], hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Show that s = 1 is not a zero, just for tidiness.                         *)
(* ------------------------------------------------------------------------- *)

let SUMS_GAMMA = Miz3_inline.prove
 (`((\n. Cx(sum(1..n) (\i. &1 / &i - (log(&(i + 1)) - log(&i))))) -->
    complex_derivative (nearzeta 1) (Cx(&1))) sequentially`,
  ("@binding:100/pnt.ml:757:4:SUMS_GAMMA:0", {miz|((\n. Cx (sum (1..n) (\i. &1 / &i - (log (&(i + 1)) - log (&i))))) -->
 complex_derivative (nearzeta 1) (Cx (&1)))
sequentially
proof
  now [sufficient6]
    let n be num;
    thus ((\(x :num).
      ((((=) :real^2->real^2->bool)
        ((\(n :num).
          (((vsum :(num->bool)->(num->real^2)->real^2)
            ((((INTER) :(num->bool)->(num->bool)->num->bool)
              ((from :num->num->bool)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
             ((((..) :num->num->num->bool) ((NUMERAL :num->num) (_0 :num)))
              (n :num))))
           (\(m :num).
            (((vector_sub :real^2->real^2->real^2)
              (((complex_div :real^2->real^2->real^2)
                (((vector_sub :real^2->real^2->real^2)
                  ((Cx :real->real^2)
                   ((real_of_num :num->real)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((Cx :real->real^2)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) (_0 :num))))))
               ((((COND :bool->real^2->real^2->real^2)
                  ((((=) :real^2->real^2->bool)
                    ((Cx :real->real^2)
                     ((real_of_num :num->real) (m :num))))
                   ((Cx :real->real^2)
                    ((real_of_num :num->real)
                     ((NUMERAL :num->num) (_0 :num))))))
                 ((Cx :real->real^2)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) (_0 :num)))))
                (((complex_pow :real^2->num->real^2)
                  ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
             (((vector_sub :real^2->real^2->real^2)
               (((complex_div :real^2->real^2->real^2)
                 ((clog :real^2->real^2)
                  ((Cx :real->real^2)
                   ((real_of_num :num->real)
                    ((((+) :num->num->num) (m :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
                ((((COND :bool->real^2->real^2->real^2)
                   ((((=) :real^2->real^2->bool)
                     ((Cx :real->real^2)
                      ((real_of_num :num->real)
                       ((((+) :num->num->num) (m :num))
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                    ((Cx :real->real^2)
                     ((real_of_num :num->real)
                      ((NUMERAL :num->num) (_0 :num))))))
                  ((Cx :real->real^2)
                   ((real_of_num :num->real)
                    ((NUMERAL :num->num) (_0 :num)))))
                 (((complex_pow :real^2->num->real^2)
                   ((Cx :real->real^2)
                    ((real_of_num :num->real)
                     ((((+) :num->num->num) (m :num))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                  ((NUMERAL :num->num) (_0 :num))))))
              (((complex_div :real^2->real^2->real^2)
                ((clog :real^2->real^2)
                 ((Cx :real->real^2) ((real_of_num :num->real) (m :num)))))
               ((((COND :bool->real^2->real^2->real^2)
                  ((((=) :real^2->real^2->bool)
                    ((Cx :real->real^2)
                     ((real_of_num :num->real) (m :num))))
                   ((Cx :real->real^2)
                    ((real_of_num :num->real)
                     ((NUMERAL :num->num) (_0 :num))))))
                 ((Cx :real->real^2)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) (_0 :num)))))
                (((complex_pow :real^2->num->real^2)
                  ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
                 ((NUMERAL :num->num) (_0 :num)))))))))) (x :num)))
       ((\(n :num).
         (((vsum :(num->bool)->(num->real^2)->real^2)
           ((((..) :num->num->num->bool)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (n :num)))
          (\(a' :num).
           ((Cx :real->real^2)
            (((real_sub :real->real->real)
              (((real_div :real->real->real)
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
               ((real_of_num :num->real) (a' :num))))
             (((real_sub :real->real->real)
               ((log :real->real)
                ((real_of_num :num->real)
                 ((((+) :num->num->num) (a' :num))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
              ((log :real->real) ((real_of_num :num->real) (a' :num)))))))))
        (x :num)))) (n :num))
    proof
      forall x.
          1 <= x /\ x <= n
          ==> (Cx (&1) - Cx (&0)) / Cx (&x) pow 1 -
              (Cx (log (&(x + 1))) / Cx (&(x + 1)) pow 0 -
               Cx (log (&x)) / Cx (&x) pow 0) =
              Cx (&1 / &x - (log (&(x + 1)) - log (&x))) [sufficient9] by (REWRITE_TAC [complex_pow; COMPLEX_POW_1; COMPLEX_SUB_RZERO] THEN REWRITE_TAC [GSYM CX_DIV; GSYM CX_SUB; REAL_DIV_1]);
      forall x.
          x IN 1..n
          ==> (\m.
                   (Cx (&1) - Cx (&0)) /
                   (if Cx (&m) = Cx (&0) then Cx (&0) else Cx (&m) pow 1) -
                   (clog (Cx (&(m + 1))) /
                    (if Cx (&(m + 1)) = Cx (&0)
                     then Cx (&0)
                     else Cx (&(m + 1)) pow 0) -
                    clog (Cx (&m)) /
                    (if Cx (&m) = Cx (&0) then Cx (&0) else Cx (&m) pow 0)))
              x =
              (\a'. Cx (&1 / &a' - (log (&(a' + 1)) - log (&a')))) x [sufficient8] by SIMP_TAC
        [IN_NUMSEG;
        CX_INJ;
        REAL_OF_NUM_EQ;
        ADD_EQ_0;
        ARITH;
        REAL_OF_NUM_LT;
        ARITH_RULE `1 <= i ==> 0 < i /\ ~(i = 0)`;
        GSYM CX_LOG;
        ARITH_RULE `0 < i + 1`], sufficient9;
      vsum (1..n)
      (\m.
           (Cx (&1) - Cx (&0)) /
           (if Cx (&m) = Cx (&0) then Cx (&0) else Cx (&m) pow 1) -
           (clog (Cx (&(m + 1))) /
            (if Cx (&(m + 1)) = Cx (&0) then Cx (&0) else Cx (&(m + 1)) pow 0) -
            clog (Cx (&m)) /
            (if Cx (&m) = Cx (&0) then Cx (&0) else Cx (&m) pow 0))) =
      vsum (1..n) (\a'. Cx (&1 / &a' - (log (&(a' + 1)) - log (&a')))) [sufficient7] by MATCH_MP_TAC VSUM_EQ, sufficient8;
    qed by REWRITE_TAC [FROM_INTER_NUMSEG], sufficient7;
  end;
  (((!) :(num->bool)->bool)
   (\(x :num).
    ((\(x :num).
      ((((=) :real^2->real^2->bool)
        ((\(n :num).
          (((vsum :(num->bool)->(num->real^2)->real^2)
            ((((INTER) :(num->bool)->(num->bool)->num->bool)
              ((from :num->num->bool)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
             ((((..) :num->num->num->bool)
               ((NUMERAL :num->num) (_0 :num))) (n :num))))
           (\(m :num).
            (((vector_sub :real^2->real^2->real^2)
              (((complex_div :real^2->real^2->real^2)
                (((vector_sub :real^2->real^2->real^2)
                  ((Cx :real->real^2)
                   ((real_of_num :num->real)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((Cx :real->real^2)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) (_0 :num))))))
               ((((COND :bool->real^2->real^2->real^2)
                  ((((=) :real^2->real^2->bool)
                    ((Cx :real->real^2)
                     ((real_of_num :num->real) (m :num))))
                   ((Cx :real->real^2)
                    ((real_of_num :num->real)
                     ((NUMERAL :num->num) (_0 :num))))))
                 ((Cx :real->real^2)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) (_0 :num)))))
                (((complex_pow :real^2->num->real^2)
                  ((Cx :real->real^2)
                   ((real_of_num :num->real) (m :num))))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
             (((vector_sub :real^2->real^2->real^2)
               (((complex_div :real^2->real^2->real^2)
                 ((clog :real^2->real^2)
                  ((Cx :real->real^2)
                   ((real_of_num :num->real)
                    ((((+) :num->num->num) (m :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
                ((((COND :bool->real^2->real^2->real^2)
                   ((((=) :real^2->real^2->bool)
                     ((Cx :real->real^2)
                      ((real_of_num :num->real)
                       ((((+) :num->num->num) (m :num))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))))))
                    ((Cx :real->real^2)
                     ((real_of_num :num->real)
                      ((NUMERAL :num->num) (_0 :num))))))
                  ((Cx :real->real^2)
                   ((real_of_num :num->real)
                    ((NUMERAL :num->num) (_0 :num)))))
                 (((complex_pow :real^2->num->real^2)
                   ((Cx :real->real^2)
                    ((real_of_num :num->real)
                     ((((+) :num->num->num) (m :num))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                  ((NUMERAL :num->num) (_0 :num))))))
              (((complex_div :real^2->real^2->real^2)
                ((clog :real^2->real^2)
                 ((Cx :real->real^2) ((real_of_num :num->real) (m :num)))))
               ((((COND :bool->real^2->real^2->real^2)
                  ((((=) :real^2->real^2->bool)
                    ((Cx :real->real^2)
                     ((real_of_num :num->real) (m :num))))
                   ((Cx :real->real^2)
                    ((real_of_num :num->real)
                     ((NUMERAL :num->num) (_0 :num))))))
                 ((Cx :real->real^2)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) (_0 :num)))))
                (((complex_pow :real^2->num->real^2)
                  ((Cx :real->real^2)
                   ((real_of_num :num->real) (m :num))))
                 ((NUMERAL :num->num) (_0 :num)))))))))) (x :num)))
       ((\(n :num).
         (((vsum :(num->bool)->(num->real^2)->real^2)
           ((((..) :num->num->num->bool)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
            (n :num)))
          (\(a' :num).
           ((Cx :real->real^2)
            (((real_sub :real->real->real)
              (((real_div :real->real->real)
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
               ((real_of_num :num->real) (a' :num))))
             (((real_sub :real->real->real)
               ((log :real->real)
                ((real_of_num :num->real)
                 ((((+) :num->num->num) (a' :num))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
              ((log :real->real) ((real_of_num :num->real) (a' :num)))))))))
        (x :num)))) (x :num)))) [sufficient5] by X_GEN_TAC `n:num`, sufficient6;
  (((eventually :(num->bool)->(num)net->bool)
    (\(x :num).
     ((((=) :real^2->real^2->bool)
       ((\(n :num).
         (((vsum :(num->bool)->(num->real^2)->real^2)
           ((((INTER) :(num->bool)->(num->bool)->num->bool)
             ((from :num->num->bool)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
            ((((..) :num->num->num->bool)
              ((NUMERAL :num->num) (_0 :num))) (n :num))))
          (\(m :num).
           (((vector_sub :real^2->real^2->real^2)
             (((complex_div :real^2->real^2->real^2)
               (((vector_sub :real^2->real^2->real^2)
                 ((Cx :real->real^2)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                ((Cx :real->real^2)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) (_0 :num))))))
              ((((COND :bool->real^2->real^2->real^2)
                 ((((=) :real^2->real^2->bool)
                   ((Cx :real->real^2)
                    ((real_of_num :num->real) (m :num))))
                  ((Cx :real->real^2)
                   ((real_of_num :num->real)
                    ((NUMERAL :num->num) (_0 :num))))))
                ((Cx :real->real^2)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) (_0 :num)))))
               (((complex_pow :real^2->num->real^2)
                 ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
            (((vector_sub :real^2->real^2->real^2)
              (((complex_div :real^2->real^2->real^2)
                ((clog :real^2->real^2)
                 ((Cx :real->real^2)
                  ((real_of_num :num->real)
                   ((((+) :num->num->num) (m :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
               ((((COND :bool->real^2->real^2->real^2)
                  ((((=) :real^2->real^2->bool)
                    ((Cx :real->real^2)
                     ((real_of_num :num->real)
                      ((((+) :num->num->num) (m :num))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                   ((Cx :real->real^2)
                    ((real_of_num :num->real)
                     ((NUMERAL :num->num) (_0 :num))))))
                 ((Cx :real->real^2)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) (_0 :num)))))
                (((complex_pow :real^2->num->real^2)
                  ((Cx :real->real^2)
                   ((real_of_num :num->real)
                    ((((+) :num->num->num) (m :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 ((NUMERAL :num->num) (_0 :num))))))
             (((complex_div :real^2->real^2->real^2)
               ((clog :real^2->real^2)
                ((Cx :real->real^2) ((real_of_num :num->real) (m :num)))))
              ((((COND :bool->real^2->real^2->real^2)
                 ((((=) :real^2->real^2->bool)
                   ((Cx :real->real^2)
                    ((real_of_num :num->real) (m :num))))
                  ((Cx :real->real^2)
                   ((real_of_num :num->real)
                    ((NUMERAL :num->num) (_0 :num))))))
                ((Cx :real->real^2)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) (_0 :num)))))
               (((complex_pow :real^2->num->real^2)
                 ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
                ((NUMERAL :num->num) (_0 :num)))))))))) (x :num)))
      ((\(n :num).
        (((vsum :(num->bool)->(num->real^2)->real^2)
          ((((..) :num->num->num->bool)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (n :num)))
         (\(a' :num).
          ((Cx :real->real^2)
           (((real_sub :real->real->real)
             (((real_div :real->real->real)
               ((real_of_num :num->real)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
              ((real_of_num :num->real) (a' :num))))
            (((real_sub :real->real->real)
              ((log :real->real)
               ((real_of_num :num->real)
                ((((+) :num->num->num) (a' :num))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
             ((log :real->real) ((real_of_num :num->real) (a' :num)))))))))
       (x :num))))) (sequentially :(num)net)) [sufficient4] by MATCH_MP_TAC ALWAYS_EVENTUALLY, sufficient5;
  ((((==>) :bool->bool->bool)
    (((((-->) :(num->real^2)->real^2->(num)net->bool)
       (\(n :num).
        (((vsum :(num->bool)->(num->real^2)->real^2)
          ((((INTER) :(num->bool)->(num->bool)->num->bool)
            ((from :num->num->bool)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
           ((((..) :num->num->num->bool) ((NUMERAL :num->num) (_0 :num)))
            (n :num))))
         (\(m :num).
          (((vector_sub :real^2->real^2->real^2)
            (((complex_div :real^2->real^2->real^2)
              (((vector_sub :real^2->real^2->real^2)
                ((Cx :real->real^2)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((Cx :real->real^2)
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) (_0 :num))))))
             ((((COND :bool->real^2->real^2->real^2)
                ((((=) :real^2->real^2->bool)
                  ((Cx :real->real^2)
                   ((real_of_num :num->real) (m :num))))
                 ((Cx :real->real^2)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) (_0 :num))))))
               ((Cx :real->real^2)
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) (_0 :num)))))
              (((complex_pow :real^2->num->real^2)
                ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
           (((vector_sub :real^2->real^2->real^2)
             (((complex_div :real^2->real^2->real^2)
               ((clog :real^2->real^2)
                ((Cx :real->real^2)
                 ((real_of_num :num->real)
                  ((((+) :num->num->num) (m :num))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
              ((((COND :bool->real^2->real^2->real^2)
                 ((((=) :real^2->real^2->bool)
                   ((Cx :real->real^2)
                    ((real_of_num :num->real)
                     ((((+) :num->num->num) (m :num))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                  ((Cx :real->real^2)
                   ((real_of_num :num->real)
                    ((NUMERAL :num->num) (_0 :num))))))
                ((Cx :real->real^2)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) (_0 :num)))))
               (((complex_pow :real^2->num->real^2)
                 ((Cx :real->real^2)
                  ((real_of_num :num->real)
                   ((((+) :num->num->num) (m :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                ((NUMERAL :num->num) (_0 :num))))))
            (((complex_div :real^2->real^2->real^2)
              ((clog :real^2->real^2)
               ((Cx :real->real^2) ((real_of_num :num->real) (m :num)))))
             ((((COND :bool->real^2->real^2->real^2)
                ((((=) :real^2->real^2->bool)
                  ((Cx :real->real^2)
                   ((real_of_num :num->real) (m :num))))
                 ((Cx :real->real^2)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) (_0 :num))))))
               ((Cx :real->real^2)
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) (_0 :num)))))
              (((complex_pow :real^2->num->real^2)
                ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
               ((NUMERAL :num->num) (_0 :num)))))))))))
      (((complex_derivative :(real^2->real^2)->real^2->real^2)
        ((nearzeta :num->real^2->real^2)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
       ((Cx :real->real^2)
        ((real_of_num :num->real)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
     (sequentially :(num)net)))
   (((((-->) :(num->real^2)->real^2->(num)net->bool)
      (\(n :num).
       (((vsum :(num->bool)->(num->real^2)->real^2)
         ((((..) :num->num->num->bool)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (n :num)))
        (\(a' :num).
         ((Cx :real->real^2)
          (((real_sub :real->real->real)
            (((real_div :real->real->real)
              ((real_of_num :num->real)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
             ((real_of_num :num->real) (a' :num))))
           (((real_sub :real->real->real)
             ((log :real->real)
              ((real_of_num :num->real)
               ((((+) :num->num->num) (a' :num))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
            ((log :real->real) ((real_of_num :num->real) (a' :num))))))))))
     (((complex_derivative :(real^2->real^2)->real^2->real^2)
       ((nearzeta :num->real^2->real^2)
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
      ((Cx :real->real^2)
       ((real_of_num :num->real)
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
    (sequentially :(num)net))) [sufficient3] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] LIM_TRANSFORM_EVENTUALLY), sufficient4;
  ((((==>) :bool->bool->bool)
    (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
       (\(m :num).
        (((vector_sub :real^2->real^2->real^2)
          (((complex_div :real^2->real^2->real^2)
            (((vector_sub :real^2->real^2->real^2)
              ((Cx :real->real^2)
               ((real_of_num :num->real)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
             (((complex_mul :real^2->real^2->real^2)
               (((vector_sub :real^2->real^2->real^2)
                 ((Cx :real->real^2)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                ((Cx :real->real^2)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
              ((clog :real^2->real^2)
               ((Cx :real->real^2) ((real_of_num :num->real) (m :num)))))))
           ((((cpow) :real^2->real^2->real^2)
             ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
            ((Cx :real->real^2)
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
         (((vector_sub :real^2->real^2->real^2)
           (((complex_div :real^2->real^2->real^2)
             ((clog :real^2->real^2)
              ((Cx :real->real^2)
               ((real_of_num :num->real)
                ((((+) :num->num->num) (m :num))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
            ((((cpow) :real^2->real^2->real^2)
              ((Cx :real->real^2)
               ((real_of_num :num->real)
                ((((+) :num->num->num) (m :num))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
             (((vector_sub :real^2->real^2->real^2)
               ((Cx :real->real^2)
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((Cx :real->real^2)
               ((real_of_num :num->real)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))
          (((complex_div :real^2->real^2->real^2)
            ((clog :real^2->real^2)
             ((Cx :real->real^2) ((real_of_num :num->real) (m :num)))))
           ((((cpow) :real^2->real^2->real^2)
             ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
            (((vector_sub :real^2->real^2->real^2)
              ((Cx :real->real^2)
               ((real_of_num :num->real)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
             ((Cx :real->real^2)
              ((real_of_num :num->real)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
      (((complex_derivative :(real^2->real^2)->real^2->real^2)
        ((nearzeta :num->real^2->real^2)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
       ((Cx :real->real^2)
        ((real_of_num :num->real)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
     ((from :num->num->bool)
      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
   (((((-->) :(num->real^2)->real^2->(num)net->bool)
      (\(n :num).
       (((vsum :(num->bool)->(num->real^2)->real^2)
         ((((..) :num->num->num->bool)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (n :num)))
        (\(a' :num).
         ((Cx :real->real^2)
          (((real_sub :real->real->real)
            (((real_div :real->real->real)
              ((real_of_num :num->real)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
             ((real_of_num :num->real) (a' :num))))
           (((real_sub :real->real->real)
             ((log :real->real)
              ((real_of_num :num->real)
               ((((+) :num->num->num) (a' :num))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
            ((log :real->real) ((real_of_num :num->real) (a' :num))))))))))
     (((complex_derivative :(real^2->real^2)->real^2->real^2)
       ((nearzeta :num->real^2->real^2)
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
      ((Cx :real->real^2)
       ((real_of_num :num->real)
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
    (sequentially :(num)net))) [sufficient2] by REWRITE_TAC [COMPLEX_SUB_REFL; COMPLEX_MUL_LZERO; CPOW_N; sums], sufficient3;
  ((((==>) :bool->bool->bool)
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        ((((<=) :num->num->bool)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
       (((real_lt :real->real->bool)
         ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
        ((Re :real^2->real)
         ((Cx :real->real^2)
          ((real_of_num :num->real)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))
     (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
        (\(m :num).
         (((vector_sub :real^2->real^2->real^2)
           (((complex_div :real^2->real^2->real^2)
             (((vector_sub :real^2->real^2->real^2)
               ((Cx :real->real^2)
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              (((complex_mul :real^2->real^2->real^2)
                (((vector_sub :real^2->real^2->real^2)
                  ((Cx :real->real^2)
                   ((real_of_num :num->real)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((Cx :real->real^2)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
               ((clog :real^2->real^2)
                ((Cx :real->real^2) ((real_of_num :num->real) (m :num)))))))
            ((((cpow) :real^2->real^2->real^2)
              ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
             ((Cx :real->real^2)
              ((real_of_num :num->real)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
          (((vector_sub :real^2->real^2->real^2)
            (((complex_div :real^2->real^2->real^2)
              ((clog :real^2->real^2)
               ((Cx :real->real^2)
                ((real_of_num :num->real)
                 ((((+) :num->num->num) (m :num))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
             ((((cpow) :real^2->real^2->real^2)
               ((Cx :real->real^2)
                ((real_of_num :num->real)
                 ((((+) :num->num->num) (m :num))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
              (((vector_sub :real^2->real^2->real^2)
                ((Cx :real->real^2)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((Cx :real->real^2)
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))
           (((complex_div :real^2->real^2->real^2)
             ((clog :real^2->real^2)
              ((Cx :real->real^2) ((real_of_num :num->real) (m :num)))))
            ((((cpow) :real^2->real^2->real^2)
              ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
             (((vector_sub :real^2->real^2->real^2)
               ((Cx :real->real^2)
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((Cx :real->real^2)
               ((real_of_num :num->real)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
       (((complex_derivative :(real^2->real^2)->real^2->real^2)
         ((nearzeta :num->real^2->real^2)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
        ((Cx :real->real^2)
         ((real_of_num :num->real)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
      ((from :num->num->bool)
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
   (((((-->) :(num->real^2)->real^2->(num)net->bool)
      (\(n :num).
       ((Cx :real->real^2)
        (((sum :(num->bool)->(num->real)->real)
          ((((..) :num->num->num->bool)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (n :num)))
         (\(i :num).
          (((real_sub :real->real->real)
            (((real_div :real->real->real)
              ((real_of_num :num->real)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
             ((real_of_num :num->real) (i :num))))
           (((real_sub :real->real->real)
             ((log :real->real)
              ((real_of_num :num->real)
               ((((+) :num->num->num) (i :num))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
            ((log :real->real) ((real_of_num :num->real) (i :num))))))))))
     (((complex_derivative :(real^2->real^2)->real^2->real^2)
       ((nearzeta :num->real^2->real^2)
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
      ((Cx :real->real^2)
       ((real_of_num :num->real)
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
    (sequentially :(num)net))) [sufficient] by SIMP_TAC [GSYM VSUM_CX; FINITE_NUMSEG; RE_CX; REAL_LT_01; LE_REFL], sufficient2;
qed by MP_TAC
  (SPECL [`1`; `Cx(&1)`]
     SUMS_COMPLEX_DERIVATIVE_NEARZETA), sufficient;
|miz}));;

let ZETA_1_NZ = Miz3_inline.prove
 (`~(zeta(Cx(&1)) = Cx(&0))`,
  ("@binding:100/pnt.ml:772:4:ZETA_1_NZ:0", {miz|~(zeta (Cx (&1)) = Cx (&0))
proof
  now [sufficient2]
    assume complex_derivative (nearzeta 1) (Cx (&1)) = Cx (&0) [hyp];
    thus false
    proof
      &1 - log (&2) <= Re (complex_derivative (nearzeta 1) (Cx (&1))) [first]
      proof
        exists f.
            ~trivial_limit sequentially /\
            (f --> complex_derivative (nearzeta 1) (Cx (&1))) sequentially /\
            eventually (\x. &1 - log (&2) <= f x$1) sequentially /\
            1 <= 1 /\
            1 <= dimindex (:2) [sufficient4]
        proof
          take \n. Cx (sum (1..n) (\i. &1 / &i - (log (&(i + 1)) - log (&i))));
          exists N.
              forall n.
                  N <= n
                  ==> &1 - log (&2) <=
                      Cx (sum (1..n) (\i. &1 / &i - (log (&(i + 1)) - log (&i))))$
                      1 [sufficient6]
          proof
            take 1;
            let n be num;
            assume 1 <= n [hyp2];
            forall x. 2 <= x /\ x <= n ==> log ((&x + &1) / &x) <= &1 / &x [sufficient13] by SIMP_TAC [REAL_FIELD `&0 < x ==> (x + &1) / x = &1 + &1 / x`; REAL_OF_NUM_LT; ARITH_RULE `2 <= x ==> 0 < x`; LOG_LE; REAL_LE_DIV; REAL_POS];
            forall x. 2 <= x /\ x <= n ==> log (&(x + 1) / &x) <= &1 / &x [sufficient12] by REWRITE_TAC [GSYM REAL_OF_NUM_ADD], sufficient13;
            forall x.
                2 <= x /\ x <= n ==> &0 <= &1 / &x - (log (&(x + 1)) - log (&x)) [sufficient11] by SIMP_TAC
              [REAL_SUB_LE;
              GSYM LOG_DIV;
              REAL_OF_NUM_LT;
              ARITH_RULE `2 <= x ==> 0 < x /\ 0 < x + 1`], hyp, hyp2, sufficient12;
            forall x.
                x IN 2..n ==> &0 <= (\i. &1 / &i - (log (&(i + 1)) - log (&i))) x [sufficient10] by REWRITE_TAC [FINITE_NUMSEG; IN_NUMSEG], sufficient11;
            &0 <= sum (2..n) (\i. &1 / &i - (log (&(i + 1)) - log (&i))) [sufficient9] by MATCH_MP_TAC SUM_POS_LE, sufficient10;
            &1 - log (&2) <=
            &1 - (log (&2) - &0) +
            sum (2..n) (\i. &1 / &i - (log (&(i + 1)) - log (&i))) [sufficient8] by REWRITE_TAC [REAL_ARITH `a - b <= a - (b - &0) + c <=> &0 <= c`], sufficient9;
            &1 - log (&2) <= sum (1..n) (\i. &1 / &i - (log (&(i + 1)) - log (&i))) [sufficient7] by ASM_SIMP_TAC [SUM_CLAUSES_LEFT; ARITH; REAL_DIV_1; LOG_1], hyp, hyp2, sufficient8;
          qed by REWRITE_TAC [GSYM RE_DEF; RE_CX], sufficient7;
          eventually
          (\x.
               &1 - log (&2) <=
               Cx (sum (1..x) (\i. &1 / &i - (log (&(i + 1)) - log (&i))))$1)
          sequentially [sufficient5] by REWRITE_TAC [EVENTUALLY_SEQUENTIALLY], sufficient6;
        qed by REWRITE_TAC [SUMS_GAMMA; TRIVIAL_LIMIT_SEQUENTIALLY; DIMINDEX_2; ARITH], sufficient5;
        &1 - log (&2) <= complex_derivative (nearzeta 1) (Cx (&1))$1 [sufficient3] by MATCH_MP_TAC (ISPEC `sequentially` LIM_COMPONENT_LBOUND), sufficient4;
      qed by REWRITE_TAC [RE_DEF], sufficient3;
      &1 - log (&2) <= Re (complex_derivative (nearzeta 1) (Cx (&1)))
      ==> false [second]
      proof
        (&1 + &1 / &2) pow 2 <= exp (&1 / &2) pow 2 [first2]
        proof
          &0 <= &1 + &1 / &2 /\ &1 + &1 / &2 <= exp (&1 / &2) [sufficient17]
          proof
            thus &0 <= &1 + &1 / &2 by CONV_TAC REAL_RAT_REDUCE_CONV, hyp;
            thus &1 + &1 / &2 <= exp (&1 / &2) by REWRITE_TAC [REAL_EXP_LE_X];
          end;
        qed by MATCH_MP_TAC REAL_POW_LE2, sufficient17;
        (&1 + &1 / &2) pow 2 <= exp (&1 / &2) pow 2 ==> &2 < exp (&1) [second2] by (SIMP_TAC [GSYM REAL_EXP_N; REAL_DIV_LMUL; REAL_OF_NUM_EQ; ARITH] THEN REAL_ARITH_TAC), hyp;
        &2 < exp (&1) [sufficient16] by SUBGOAL_THEN `(&1 + &1 / &2) pow 2 <= exp(&1 / &2) pow 2` MP_TAC, hyp, first2, second2;
        exp (log (&2)) < exp (&1) [sufficient15] by SIMP_TAC [EXP_LOG; REAL_OF_NUM_LT; ARITH], hyp, sufficient16;
        log (&2) < &1 [sufficient14] by GEN_REWRITE_TAC I [GSYM REAL_EXP_MONO_LT], hyp, sufficient15;
      qed by ASM_REWRITE_TAC [RE_CX; REAL_NOT_LE; REAL_SUB_LT], hyp, sufficient14;
    qed by SUBGOAL_THEN
      `&1 - log(&2) <= Re(complex_derivative (nearzeta 1) (Cx(&1)))`
      MP_TAC, hyp, first, second;
  end;
  ~(complex_derivative (nearzeta 1) (Cx (&1)) = Cx (&0)) [sufficient] by DISCH_TAC, sufficient2;
qed by REWRITE_TAC [zeta; genzeta], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Lack of zeros on Re(s) >= 1. Nice proof from Bak & Newman.                *)
(* ------------------------------------------------------------------------- *)

let ZETA_MULTIPLE_BOUND = prove
 (`!x y. real x /\ real y /\ &1 < Re x
       ==> &1 <= norm(zeta(x) pow 3 *
                      zeta(x + ii * y) pow 4 *
                      zeta(x + Cx(&2) * ii * y) pow 2)`,
  let lemma1 = prove
   (`&0 <= a /\ &0 <= b /\ &0 <= c /\
     c * (&2 * a + b) pow 3 / &27 <= x
     ==> c * a pow 2 * b <= x`,
    REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> b <= x ==> a <= x`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_ARITH
     `a pow 2 * b <= (&2 * a + b) pow 3 / &27 <=>
      &0 <= (&8 / &27 * a + &1 / &27 * b) * (a - b) pow 2`] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POW_2; REAL_LE_SQUARE] THEN
    ASM_REAL_ARITH_TAC)
  and lemma2 = prove
   (`-- &1 <= t /\ t <= &1
     ==> &0 <= &1 + r pow 2 - &2 * r * t`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC(REAL_ARITH
     `&0 <= (&1 - t) * (&1 + t) /\ &0 <= (r - t) pow 2
      ==> &0 <= &1 + r pow 2 - &2 * r * t`) THEN
    REWRITE_TAC[REAL_POW_2; REAL_LE_SQUARE] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC) in
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(ISPEC `sequentially` LIM_NORM_LBOUND) THEN
  EXISTS_TAC
   `\n. cproduct {p | prime p /\ p <= n}
                 (\p. inv(Cx(&1) - inv(Cx(&p) cpow x))) pow 3 *
        cproduct {p | prime p /\ p <= n}
                 (\p. inv(Cx(&1) - inv(Cx(&p) cpow (x + ii * y)))) pow 4 *
        cproduct {p | prime p /\ p <= n}
                 (\p. inv(Cx(&1) -
                      inv(Cx(&p) cpow (x + Cx(&2) * ii * y)))) pow 2` THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY; TRIVIAL_LIMIT_SEQUENTIALLY] THEN
  CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC LIM_COMPLEX_MUL THEN CONJ_TAC) THEN
    MATCH_MP_TAC LIM_COMPLEX_POW THEN
    MATCH_MP_TAC EULER_PRODUCT THEN
    RULE_ASSUM_TAC(REWRITE_RULE[real]) THEN
    ASM_REWRITE_TAC[RE_ADD; RE_MUL_CX; RE_MUL_II;
                    REAL_NEG_0; REAL_ADD_RID; REAL_MUL_RZERO];
    ALL_TAC] THEN
  EXISTS_TAC `0` THEN REWRITE_TAC[LE_0] THEN X_GEN_TAC `n:num` THEN
  GEN_REWRITE_TAC BINOP_CONV [GSYM REAL_INV_INV] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN
  REWRITE_TAC[GSYM COMPLEX_NORM_INV; COMPLEX_NORM_NZ; COMPLEX_INV_EQ_0] THEN
  ASM_SIMP_TAC[COMPLEX_ENTIRE; COMPLEX_POW_EQ_0; ARITH; COMPLEX_INV_EQ_0;
               CPRODUCT_EQ_0; IN_ELIM_THM; FINITE_ATMOST] THEN
  REWRITE_TAC[COMPLEX_RING `Cx(&1) - x = Cx(&0) <=> x = Cx(&1)`] THEN
  REWRITE_TAC[DE_MORGAN_THM; NOT_EXISTS_THM] THEN CONJ_TAC THENL
   [REWRITE_TAC[TAUT `(~p \/ ~q) \/ ~r <=> p /\ q ==> ~r`] THEN
    REPEAT CONJ_TAC THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    DISCH_THEN(MP_TAC o AP_TERM `(norm:complex->real) o inv`) THEN
    REWRITE_TAC[COMPLEX_NORM_INV; o_THM; COMPLEX_NORM_CX; REAL_ABS_NUM;
                REAL_INV_INV; REAL_INV_1] THEN
    ASM_SIMP_TAC[NORM_CPOW_REAL; REAL_OF_NUM_LT; PRIME_IMP_NZ; LT_NZ;
                 REAL_EXP_EQ_1; REAL_CX; RE_CX] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[real]) THEN
    ASM_REWRITE_TAC[REAL_ENTIRE; RE_ADD; RE_MUL_CX; RE_MUL_II;
                    REAL_NEG_0; REAL_ADD_RID; REAL_MUL_RZERO] THEN
    MATCH_MP_TAC(REAL_ARITH `&1 < x /\ &0 < y ==> ~(x = &0 \/ y = &0)`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LOG_POS_LT THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    REWRITE_TAC[REAL_OF_NUM_LT] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM CPRODUCT_POW; FINITE_ATMOST; GSYM CPRODUCT_MUL] THEN
  SIMP_TAC[GSYM CPRODUCT_INV; COMPLEX_INV_INV; FINITE_ATMOST] THEN
  REWRITE_TAC[COMPLEX_INV_MUL; GSYM COMPLEX_POW_INV; COMPLEX_INV_INV] THEN
  SIMP_TAC[NORM_CPRODUCT; FINITE_ATMOST; REAL_INV_1] THEN
  MATCH_MP_TAC PRODUCT_LE_1 THEN SIMP_TAC[NORM_POS_LE; FINITE_ATMOST] THEN
  X_GEN_TAC `p:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[CPOW_ADD; COMPLEX_MUL_2; GSYM COMPLEX_POW_2] THEN
  REWRITE_TAC[COMPLEX_INV_MUL] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  ASM_REWRITE_TAC[cpow; CX_INJ; REAL_OF_NUM_EQ] THEN
  ASM_SIMP_TAC[GSYM CX_LOG; REAL_OF_NUM_LT; LT_NZ] THEN
  REWRITE_TAC[GSYM CEXP_NEG; GSYM CEXP_N] THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o CONV_RULE(REWR_CONV REAL))) THEN
  SIMP_TAC[GSYM CX_MUL; GSYM CX_NEG; GSYM CX_EXP; GSYM COMPLEX_MUL_ASSOC] THEN
  REWRITE_TAC[COMPLEX_RING `--(ii * x) = ii * --x`] THEN
  REWRITE_TAC[COMPLEX_RING `--(Cx(&2) * ii * x) = ii * Cx(&2) * --x`] THEN
  REWRITE_TAC[CEXP_EULER] THEN
  REWRITE_TAC[CCOS_NEG; CSIN_NEG; GSYM CX_SIN; GSYM CX_COS; GSYM CX_NEG;
              GSYM CX_MUL] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW] THEN
  SIMP_TAC[REAL_RING `(z:real) pow 4 = (z pow 2) pow 2`; COMPLEX_SQNORM] THEN
  REWRITE_TAC[COMPLEX_SQNORM] THEN
  REWRITE_TAC[RE_SUB; RE_CX; RE_MUL_CX; RE_ADD; RE_MUL_II;
              IM_SUB; IM_CX; IM_MUL_CX; IM_ADD; IM_MUL_II] THEN
  REWRITE_TAC[REAL_NEG_0; REAL_ADD_RID; REAL_SUB_LZERO; REAL_ADD_LID] THEN
  REWRITE_TAC[REAL_RING
   `(&1 - r * c) pow 2 + --(r * s) pow 2 =
    &1 + r pow 2 * (s pow 2 + c pow 2) - &2 * r * c`] THEN
  REWRITE_TAC[SIN_CIRCLE; REAL_POW_NEG; ARITH] THEN
  ABBREV_TAC `r = exp(--(Re x * log(&p)))` THEN
  REWRITE_TAC[COS_DOUBLE_COS; COS_NEG; GSYM CX_SUB; COMPLEX_NORM_CX] THEN
  ABBREV_TAC `t = cos(Re y * log(&p))` THEN
  REWRITE_TAC[REAL_MUL_RID; REAL_ARITH
   `x - &2 * r * (&2 * y - &1) = x + &2 * r - &4 * r * y`] THEN
  MP_TAC(SPEC `Re y * log(&p)` COS_BOUNDS) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < r /\ r < &1` MP_TAC THENL
   [EXPAND_TAC "r" THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN
    SUBST1_TAC(GSYM REAL_EXP_0) THEN REWRITE_TAC[REAL_EXP_MONO_LT] THEN
    REWRITE_TAC[REAL_LT_LNEG; REAL_ADD_RID] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_SIMP_TAC[LOG_POS_LT; REAL_OF_NUM_LT; ARITH_RULE `1 < t <=> 2 <= t`;
                 PRIME_GE_2] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SIMP_TAC[REAL_ARITH `r < &1 ==> abs(&1 - r) = (&1 - r)`] THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP REAL_LT_IMP_LE)) THEN
  MATCH_MP_TAC lemma1 THEN
  ASM_SIMP_TAC[REAL_POW_LE; REAL_SUB_LE; lemma2] THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_ARITH
     `&1 + s + &2 * r - &4 * r * t = &1 + s - &2 * r * (&2 * t - &1)`] THEN
    MATCH_MP_TAC lemma2 THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_ARITH `-- &1 <= &2 * x pow 2 - &1 <=> &0 <= x * x`;
                REAL_ARITH `&2 * t pow 2 - &1 <= &1 <=> t pow 2 <= &1 pow 2`;
                REAL_LE_SQUARE] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW2_ABS] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH
   `x pow 3 * y pow 3 / &27 <= &1 <=> (x * y) pow 3 <= &3 pow 3`] THEN
  MATCH_MP_TAC REAL_POW_LE2_ODD THEN REWRITE_TAC[ARITH] THEN
  REWRITE_TAC[REAL_ARITH
   `&2 * (&1 + r pow 2 - &2 * r * t) + &1 + r pow 2 +
    &2 * r - &4 * r * t pow 2 =
    (&3 + &3 * r pow 2) - &2 * r * (&2 * t pow 2 + &2 * t - &1)`] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(&1 - r) * ((&3 + &3 * r pow 2) + &3 * r)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_SUB_LE] THEN
    REWRITE_TAC[REAL_ARITH
     `c - &2 * r * y <= c + &3 * r <=> &0 <= r * (&2 * y + &3)`] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_ARITH `&0 <= &2 * (&2 * t pow 2 + &2 * t - &1) + &3 <=>
                            &0 <= (t + &1 / &2) pow 2`] THEN
    REWRITE_TAC[REAL_POW_2; REAL_LE_SQUARE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= r pow 3` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LE]; REAL_ARITH_TAC]);;

let ZETA_NONZERO = Miz3_inline.prove
 (`!s. &1 <= Re s ==> ~(zeta s = Cx(&0))`,
  ("@binding:100/pnt.ml:952:4:ZETA_NONZERO:0", {miz|forall s. &1 <= Re s ==> ~(zeta s = Cx (&0))
proof
  forall s. &1 < Re s \/ Re s = &1 ==> ~(zeta s = Cx (&0)) [sufficient]
  proof
    let s be real^2;
    now [first]
      assume &1 < Re s [hyp];
      thus ~(zeta s = Cx (&0)) by ASM_SIMP_TAC [ZETA_NONZERO_LEMMA], hyp;
    end;
    now [second]
      assume Re s = &1 [hyp2];
      thus ~(zeta s = Cx (&0))
      proof
        ~(zeta (Cx (&1) + ii * Cx (Im s)) = Cx (&0)) [sufficient3]
        proof
          set y = Im s [definition];
          Im s = y [fold] by SYM, definition;
          ~(zeta (Cx (&1) + ii * Cx y) = Cx (&0)) [result]
          proof
            cases;
            suppose y = &0 [case_hyp];
            qed by ASM_REWRITE_TAC [COMPLEX_MUL_RZERO; COMPLEX_ADD_RID; ZETA_1_NZ], case_hyp;
            suppose ~(y = &0) [case_hyp2];
              now [sufficient4]
                assume zeta (Cx (&1) + ii * Cx y) = Cx (&0) [hyp3];
                thus false
                proof
                  ~(&1 <=
                    norm
                    ((Cx (&0) *
                      complex_derivative (\x. zeta (x + ii * Cx y)) (Cx (&1)) pow 4) *
                     zeta (Cx (&1) + Cx (&2) * ii * Cx y) pow 2)) [first2] by (REWRITE_TAC [COMPLEX_NORM_CX; COMPLEX_MUL_LZERO] THEN REAL_ARITH_TAC), hyp2, fold, case_hyp2, hyp3;
                  ~(&1 <=
                    norm
                    ((Cx (&0) *
                      complex_derivative (\x. zeta (x + ii * Cx y)) (Cx (&1)) pow 4) *
                     zeta (Cx (&1) + Cx (&2) * ii * Cx y) pow 2))
                  ==> false [second2]
                  proof
                    exists f.
                        ~trivial_limit (at (Cx (&1)) within {s | real s /\ &1 < Re s}) /\
                        (f -->
                         (Cx (&0) *
                          complex_derivative (\x. zeta (x + ii * Cx y)) (Cx (&1)) pow 4) *
                         zeta (Cx (&1) + Cx (&2) * ii * Cx y) pow 2)
                        (at (Cx (&1)) within {s | real s /\ &1 < Re s}) /\
                        eventually (\x. &1 <= norm (f x))
                        (at (Cx (&1)) within {s | real s /\ &1 < Re s}) [sufficient6]
                    proof
                      take \x.
                          zeta x pow 3 *
                          zeta (x + ii * Cx y) pow 4 *
                          zeta (x + Cx (&2) * ii * Cx y) pow 2;
                      Cx (&1) limit_point_of {s | real s /\ &1 < Re s} [fact]
                      proof
                        forall e.
                            &0 < e
                            ==> (exists x'.
                                     x' IN {s | real s /\ &1 < Re s} /\
                                     ~(x' = Cx (&1)) /\
                                     dist (x',Cx (&1)) <= e) [sufficient45]
                        proof
                          let e be real;
                          assume &0 < e [hyp4];
                          take Cx (&1 + e);
                          &0 < e ==> &1 < &1 + e /\ ~(&1 + e = &1) /\ abs e <= e [sufficient48] by REAL_ARITH_TAC, hyp2, fold, case_hyp2, hyp3;
                          &1 < &1 + e /\ ~(&1 + e = &1) /\ abs e <= e [sufficient47] by MATCH_MP_TAC, sufficient48, hyp4;
                          &1 < &1 + e /\ ~(&1 + e = &1) /\ norm (Cx (&1 + e) - Cx (&1)) <= e [sufficient46] by REWRITE_TAC [GSYM CX_SUB; REAL_ADD_SUB; COMPLEX_NORM_CX], sufficient47;
                        qed by REWRITE_TAC [dist; CX_INJ; IN_ELIM_THM; REAL_CX; RE_CX], sufficient46;
                      qed by REWRITE_TAC [LIMPT_APPROACHABLE_LE], sufficient45;
                      ((\x.
                            zeta x pow 3 *
                            zeta (x + ii * Cx y) pow 4 *
                            zeta (x + Cx (&2) * ii * Cx y) pow 2) -->
                       (Cx (&0) *
                        complex_derivative (\x. zeta (x + ii * Cx y)) (Cx (&1)) pow 4) *
                       zeta (Cx (&1) + Cx (&2) * ii * Cx y) pow 2)
                      (at (Cx (&1)) within {s | real s /\ &1 < Re s}) /\
                      (exists d.
                           &0 < d /\
                           (forall x.
                                x IN {s | real s /\ &1 < Re s} /\
                                &0 < dist (x,Cx (&1)) /\
                                dist (x,Cx (&1)) < d
                                ==> &1 <=
                                    norm
                                    (zeta x pow 3 *
                                     zeta (x + ii * Cx y) pow 4 *
                                     zeta (x + Cx (&2) * ii * Cx y) pow 2))) [sufficient8]
                      proof
                        thus ((\x.
                              zeta x pow 3 *
                              zeta (x + ii * Cx y) pow 4 *
                              zeta (x + Cx (&2) * ii * Cx y) pow 2) -->
                         (Cx (&0) *
                          complex_derivative (\x. zeta (x + ii * Cx y)) (Cx (&1)) pow 4) *
                         zeta (Cx (&1) + Cx (&2) * ii * Cx y) pow 2)
                        (at (Cx (&1)) within {s | real s /\ &1 < Re s})
                        proof
                          ((\x. zeta x pow 3 * zeta (x + ii * Cx y) pow 4) -->
                           Cx (&0) *
                           complex_derivative (\x. zeta (x + ii * Cx y)) (Cx (&1)) pow 4)
                          (at (Cx (&1)) within {s | real s /\ &1 < Re s}) /\
                          ((\x. zeta (x + (Cx (&2) * ii) * Cx y) pow 2) -->
                           zeta (Cx (&1) + (Cx (&2) * ii) * Cx y) pow 2)
                          (at (Cx (&1)) within {s | real s /\ &1 < Re s}) [sufficient10]
                          proof
                            thus ((\x. zeta x pow 3 * zeta (x + ii * Cx y) pow 4) -->
                             Cx (&0) *
                             complex_derivative (\x. zeta (x + ii * Cx y)) (Cx (&1)) pow 4)
                            (at (Cx (&1)) within {s | real s /\ &1 < Re s})
                            proof
                              exists f.
                                  ((\x. f x - (\x. zeta x pow 3 * zeta (x + ii * Cx y) pow 4) x) -->
                                   vec 0)
                                  (at (Cx (&1)) within {s | real s /\ &1 < Re s}) /\
                                  (f -->
                                   Cx (&0) *
                                   complex_derivative (\x. zeta (x + ii * Cx y)) (Cx (&1)) pow 4)
                                  (at (Cx (&1)) within {s | real s /\ &1 < Re s}) [sufficient21]
                              proof
                                take \x.
                                    (zeta x pow 3 * (x - Cx (&1)) pow 4) *
                                    (zeta (x + ii * Cx y) / (x - Cx (&1))) pow 4;
                                ((\x.
                                      (zeta x pow 3 * (x - Cx (&1)) pow 4) *
                                      (zeta (x + ii * Cx y) / (x - Cx (&1))) pow 4 -
                                      zeta x pow 3 * zeta (x + ii * Cx y) pow 4) -->
                                 vec 0)
                                (at (Cx (&1)) within {s | real s /\ &1 < Re s}) /\
                                ((\x.
                                      (zeta x pow 3 * (x - Cx (&1)) pow 4) *
                                      (zeta (x + ii * Cx y) / (x - Cx (&1))) pow 4) -->
                                 Cx (&0) *
                                 complex_derivative (\x. zeta (x + ii * Cx y)) (Cx (&1)) pow 4)
                                (at (Cx (&1)) within {s | real s /\ &1 < Re s}) [sufficient22]
                                proof
                                  thus ((\x.
                                        (zeta x pow 3 * (x - Cx (&1)) pow 4) *
                                        (zeta (x + ii * Cx y) / (x - Cx (&1))) pow 4 -
                                        zeta x pow 3 * zeta (x + ii * Cx y) pow 4) -->
                                   vec 0)
                                  (at (Cx (&1)) within {s | real s /\ &1 < Re s})
                                  proof
                                    forall e.
                                        &0 < e
                                        ==> (exists d.
                                                 &0 < d /\
                                                 (forall x.
                                                      x IN {s | real s /\ &1 < Re s} /\
                                                      ~(x = Cx (&1)) /\
                                                      dist (x,Cx (&1)) < d
                                                      ==> dist (Cx (&0),vec 0) < e)) [sufficient44] by (SIMP_TAC [dist; COMPLEX_VEC_0; COMPLEX_SUB_REFL; COMPLEX_NORM_0] THEN MESON_TAC [REAL_LT_01]), hyp2, fold, case_hyp2, hyp3, fact;
                                  qed by SIMP_TAC
                                    [LIM_WITHIN;
                                    GSYM DIST_NZ;
                                    COMPLEX_SUB_0;
                                    COMPLEX_FIELD
                                      `~(x = Cx(&0))
                                        ==> (y * x pow 4) * (z / x) pow 4 - y * z pow 4 = Cx(&0)`], hyp2, fold, case_hyp2, hyp3, fact, sufficient44;
                                  thus ((\x.
                                        (zeta x pow 3 * (x - Cx (&1)) pow 4) *
                                        (zeta (x + ii * Cx y) / (x - Cx (&1))) pow 4) -->
                                   Cx (&0) *
                                   complex_derivative (\x. zeta (x + ii * Cx y)) (Cx (&1)) pow 4)
                                  (at (Cx (&1)) within {s | real s /\ &1 < Re s})
                                  proof
                                    ((\x. zeta x pow 3 * (x - Cx (&1)) pow 4) --> Cx (&0))
                                    (at (Cx (&1)) within {s | real s /\ &1 < Re s}) /\
                                    ((\x. (zeta (x + ii * Cx y) / (x - Cx (&1))) pow 4) -->
                                     complex_derivative (\x. zeta (x + ii * Cx y)) (Cx (&1)) pow 4)
                                    (at (Cx (&1)) within {s | real s /\ &1 < Re s}) [sufficient23]
                                    proof
                                      thus ((\x. zeta x pow 3 * (x - Cx (&1)) pow 4) --> Cx (&0))
                                      (at (Cx (&1)) within {s | real s /\ &1 < Re s})
                                      proof
                                        exists f.
                                            ((\x. f x - (\x. zeta x pow 3 * (x - Cx (&1)) pow 4) x) --> vec 0)
                                            (at (Cx (&1)) within {s | real s /\ &1 < Re s}) /\
                                            (f --> Cx (&0)) (at (Cx (&1)) within {s | real s /\ &1 < Re s}) [sufficient32]
                                        proof
                                          take \x. (nearzeta 1 x + Cx (&1)) pow 3 * (x - Cx (&1));
                                          thus ((\x.
                                                (\x. (nearzeta 1 x + Cx (&1)) pow 3 * (x - Cx (&1))) x -
                                                (\x. zeta x pow 3 * (x - Cx (&1)) pow 4) x) -->
                                           vec 0)
                                          (at (Cx (&1)) within {s | real s /\ &1 < Re s})
                                          proof
                                            forall e.
                                                &0 < e
                                                ==> (exists d.
                                                         &0 < d /\
                                                         (forall x.
                                                              x IN {s | real s /\ &1 < Re s} /\
                                                              ~(x = Cx (&1)) /\
                                                              norm (x - Cx (&1)) < d
                                                              ==> norm (vec 0 * (x - Cx (&1))) < e)) [sufficient43] by (SIMP_TAC [COMPLEX_VEC_0; COMPLEX_MUL_LZERO; COMPLEX_NORM_0] THEN MESON_TAC [REAL_LT_01]), hyp2, fold, case_hyp2, hyp3, fact;
                                            forall e.
                                                &0 < e
                                                ==> (exists d.
                                                         &0 < d /\
                                                         (forall x.
                                                              x IN {s | real s /\ &1 < Re s} /\
                                                              ~(x = Cx (&1)) /\
                                                              dist (x,Cx (&1)) < d
                                                              ==> dist
                                                                  (((nearzeta 1 x + Cx (&1)) pow 3 -
                                                                    (nearzeta 1 x + Cx (&1)) pow 3) *
                                                                   (x - Cx (&1)),
                                                                   vec 0) <
                                                                  e)) [sufficient42] by REWRITE_TAC [dist; VECTOR_SUB_RZERO; VECTOR_SUB_REFL], sufficient43;
                                          qed by SIMP_TAC
                                            [LIM_WITHIN;
                                            CPOW_1;
                                            GSYM DIST_NZ;
                                            zeta;
                                            genzeta;
                                            COMPLEX_DIV_1;
                                            COMPLEX_FIELD
                                              `~(x:complex = a)
                                               ==> b * (x - a) - (c / (x - a)) pow 3 * (x - a) pow 4 =
                                                   (b - c pow 3) * (x - a)`], hyp2, fold, case_hyp2, hyp3, fact, sufficient42;
                                          thus ((\x. (nearzeta 1 x + Cx (&1)) pow 3 * (x - Cx (&1))) --> Cx (&0))
                                          (at (Cx (&1)) within {s | real s /\ &1 < Re s})
                                          proof
                                            (\x. nearzeta 1 x) complex_differentiable at (Cx (&1)) [sufficient41] by ASM_SIMP_TAC
                                              [ETA_AX; COMPLEX_DIFFERENTIABLE_NEARZETA; RE_CX; REAL_OF_NUM_LT; ARITH];
                                            (\x. nearzeta 1 x) continuous at (Cx (&1)) [sufficient40] by MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT, sufficient41;
                                            ((\x. nearzeta 1 x) --> nearzeta 1 (Cx (&1))) (at (Cx (&1))) [sufficient39] by REWRITE_TAC [GSYM CONTINUOUS_AT], sufficient40;
                                            ((\x. nearzeta 1 x) --> nearzeta 1 (Cx (&1))) (at (Cx (&1))) /\
                                            ((\x. Cx (&1)) --> Cx (&1)) (at (Cx (&1))) [sufficient38] by REWRITE_TAC [LIM_CONST], sufficient39;
                                            ((\x. nearzeta 1 x + Cx (&1)) --> nearzeta 1 (Cx (&1)) + Cx (&1))
                                            (at (Cx (&1))) [sufficient37] by MATCH_MP_TAC LIM_ADD, sufficient38;
                                            ((\x. (nearzeta 1 x + Cx (&1)) pow 3) -->
                                             (nearzeta 1 (Cx (&1)) + Cx (&1)) pow 3)
                                            (at (Cx (&1))) [sufficient36] by MATCH_MP_TAC LIM_COMPLEX_POW, sufficient37;
                                            ((\x. (nearzeta 1 x + Cx (&1)) pow 3) -->
                                             (nearzeta 1 (Cx (&1)) + Cx (&1)) pow 3)
                                            (at (Cx (&1))) /\
                                            ((\x. x - Cx (&1)) --> Cx (&1) - Cx (&1)) (at (Cx (&1))) [sufficient35] by SIMP_TAC [LIM_SUB; LIM_CONST; LIM_AT_ID], hyp2, fold, case_hyp2, hyp3, fact, sufficient36;
                                            ((\x. (nearzeta 1 x + Cx (&1)) pow 3 * (x - Cx (&1))) -->
                                             (nearzeta 1 (Cx (&1)) + Cx (&1)) pow 3 * (Cx (&1) - Cx (&1)))
                                            (at (Cx (&1))) [sufficient34] by MATCH_MP_TAC LIM_COMPLEX_MUL, sufficient35;
                                            ((\x. (nearzeta 1 x + Cx (&1)) pow 3 * (x - Cx (&1))) --> Cx (&0))
                                            (at (Cx (&1))) [sufficient33] by SUBST1_TAC
                                              (COMPLEX_RING
                                                 `Cx(&0) = (nearzeta 1 (Cx(&1)) + Cx(&1)) pow 3 * (Cx(&1) - Cx(&1))`), hyp2, fold, case_hyp2, hyp3, fact, sufficient34;
                                          qed by MATCH_MP_TAC LIM_AT_WITHIN, sufficient33;
                                        end;
                                      qed by MATCH_MP_TAC LIM_TRANSFORM, sufficient32;
                                      thus ((\x. (zeta (x + ii * Cx y) / (x - Cx (&1))) pow 4) -->
                                       complex_derivative (\x. zeta (x + ii * Cx y)) (Cx (&1)) pow 4)
                                      (at (Cx (&1)) within {s | real s /\ &1 < Re s})
                                      proof
                                        ((\x. zeta (x + ii * Cx y)) has_complex_derivative
                                         complex_derivative (\x. zeta (x + ii * Cx y)) (Cx (&1)))
                                        (at (Cx (&1)) within {s | real s /\ &1 < Re s}) [first3]
                                        proof
                                          &0 < &1 + -- &0 [sufficient31] by REAL_ARITH_TAC, hyp2, fold, case_hyp2, hyp3, fact;
                                          &0 < Re (Cx (&1) + ii * Cx y) /\ ~(Cx (&1) + ii * Cx y = Cx (&1)) [sufficient30] by ASM_REWRITE_TAC
                                            [RE_ADD;
                                            RE_MUL_II;
                                            COMPLEX_RING `x + y = x <=> y = Cx(&0)`;
                                            IM_CX;
                                            COMPLEX_ENTIRE;
                                            II_NZ;
                                            RE_CX;
                                            CX_INJ], hyp2, fold, case_hyp2, hyp3, fact, sufficient31;
                                          zeta complex_differentiable at (Cx (&1) + ii * Cx y) [sufficient29] by MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_AT_ZETA, sufficient30;
                                          (\x. x + ii * Cx y) complex_differentiable at (Cx (&1)) /\
                                          zeta complex_differentiable at ((\x. x + ii * Cx y) (Cx (&1))) [sufficient28] by SIMP_TAC
                                            [COMPLEX_DIFFERENTIABLE_ADD;
                                            COMPLEX_DIFFERENTIABLE_CONST;
                                            COMPLEX_DIFFERENTIABLE_ID], hyp2, fold, case_hyp2, hyp3, fact, sufficient29;
                                          zeta o (\x. x + ii * Cx y) complex_differentiable at (Cx (&1)) [sufficient27] by MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_COMPOSE_AT, sufficient28;
                                          (\x. zeta (x + ii * Cx y)) complex_differentiable at (Cx (&1)) [sufficient26] by GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF], hyp2, fold, case_hyp2, hyp3, fact, sufficient27;
                                          ((\x. zeta (x + ii * Cx y)) has_complex_derivative
                                           complex_derivative (\x. zeta (x + ii * Cx y)) (Cx (&1)))
                                          (at (Cx (&1))) [sufficient25] by REWRITE_TAC [HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE], sufficient26;
                                        qed by MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_AT_WITHIN, sufficient25;
                                        ((\x. zeta (x + ii * Cx y)) has_complex_derivative
                                         complex_derivative (\x. zeta (x + ii * Cx y)) (Cx (&1)))
                                        (at (Cx (&1)) within {s | real s /\ &1 < Re s})
                                        ==> ((\x. zeta (x + ii * Cx y) / (x - Cx (&1))) -->
                                             complex_derivative (\x. zeta (x + ii * Cx y)) (Cx (&1)))
                                            (at (Cx (&1)) within {s | real s /\ &1 < Re s}) [second3] by hyp3 from ASM_REWRITE_TAC [HAS_COMPLEX_DERIVATIVE_WITHIN; COMPLEX_SUB_RZERO];
                                        ((\x. zeta (x + ii * Cx y) / (x - Cx (&1))) -->
                                         complex_derivative (\x. zeta (x + ii * Cx y)) (Cx (&1)))
                                        (at (Cx (&1)) within {s | real s /\ &1 < Re s}) [sufficient24] by SUBGOAL_THEN
                                          `((\x. zeta (x + ii * Cx y)) has_complex_derivative
                                                           complex_derivative (\x. zeta (x + ii * Cx y)) (Cx (&1)))
                                                          (at (Cx (&1)) within {s | real s /\ &1 < Re s})`
                                          MP_TAC, hyp2, fold, case_hyp2, hyp3, fact, first3, second3;
                                      qed by MATCH_MP_TAC LIM_COMPLEX_POW, sufficient24;
                                    end;
                                  qed by MATCH_MP_TAC LIM_COMPLEX_MUL, sufficient23;
                                end;
                              qed by REWRITE_TAC [], sufficient22;
                            qed by MATCH_MP_TAC LIM_TRANSFORM, sufficient21;
                            thus ((\x. zeta (x + (Cx (&2) * ii) * Cx y) pow 2) -->
                             zeta (Cx (&1) + (Cx (&2) * ii) * Cx y) pow 2)
                            (at (Cx (&1)) within {s | real s /\ &1 < Re s})
                            proof
                              &0 < &1 + (&2 * &0) * y /\ ~((Cx (&2) * ii) * Cx y = Cx (&0)) [sufficient20] by (ASM_REWRITE_TAC [COMPLEX_ENTIRE; II_NZ; CX_INJ; REAL_OF_NUM_EQ; ARITH] THEN REAL_ARITH_TAC), hyp2, fold, case_hyp2, hyp3, fact;
                              &0 < &1 + (&2 * &0) * y /\ ~(Cx (&1) + (Cx (&2) * ii) * Cx y = Cx (&1)) [sufficient19] by REWRITE_TAC [COMPLEX_RING `x + y = x <=> y = Cx(&0)`], sufficient20;
                              &0 < Re (Cx (&1) + (Cx (&2) * ii) * Cx y) /\
                              ~(Cx (&1) + (Cx (&2) * ii) * Cx y = Cx (&1)) [sufficient18] by REWRITE_TAC [RE_ADD; RE_MUL_CX; RE_MUL_II; RE_II; RE_CX], sufficient19;
                              zeta complex_differentiable at (Cx (&1) + (Cx (&2) * ii) * Cx y) [sufficient17] by MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_AT_ZETA, sufficient18;
                              zeta continuous at (Cx (&1) + (Cx (&2) * ii) * Cx y) [sufficient16] by MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT, sufficient17;
                              (\x. x + (Cx (&2) * ii) * Cx y) continuous at (Cx (&1)) /\
                              zeta continuous at ((\x. x + (Cx (&2) * ii) * Cx y) (Cx (&1))) [sufficient15] by SIMP_TAC [CONTINUOUS_ADD; CONTINUOUS_CONST; CONTINUOUS_AT_ID], hyp2, fold, case_hyp2, hyp3, fact, sufficient16;
                              zeta o (\x. x + (Cx (&2) * ii) * Cx y) continuous at (Cx (&1)) [sufficient14] by MATCH_MP_TAC CONTINUOUS_AT_COMPOSE, sufficient15;
                              (\x. zeta (x + (Cx (&2) * ii) * Cx y)) continuous at (Cx (&1)) [sufficient13] by GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF], hyp2, fold, case_hyp2, hyp3, fact, sufficient14;
                              (\x. zeta (x + (Cx (&2) * ii) * Cx y) pow 2) continuous at (Cx (&1)) [sufficient12] by MATCH_MP_TAC CONTINUOUS_COMPLEX_POW, sufficient13;
                              (\x. zeta (x + (Cx (&2) * ii) * Cx y) pow 2) continuous
                              at (Cx (&1)) within {s | real s /\ &1 < Re s} [sufficient11] by MATCH_MP_TAC CONTINUOUS_AT_WITHIN, sufficient12;
                            qed by REWRITE_TAC [GSYM CONTINUOUS_WITHIN], sufficient11;
                          end;
                          ((\x.
                                (zeta x pow 3 * zeta (x + ii * Cx y) pow 4) *
                                zeta (x + (Cx (&2) * ii) * Cx y) pow 2) -->
                           (Cx (&0) *
                            complex_derivative (\x. zeta (x + ii * Cx y)) (Cx (&1)) pow 4) *
                           zeta (Cx (&1) + (Cx (&2) * ii) * Cx y) pow 2)
                          (at (Cx (&1)) within {s | real s /\ &1 < Re s}) [sufficient9] by MATCH_MP_TAC LIM_COMPLEX_MUL, sufficient10;
                        qed by REWRITE_TAC [COMPLEX_MUL_ASSOC], sufficient9;
                        thus exists d.
                            &0 < d /\
                            (forall x.
                                 x IN {s | real s /\ &1 < Re s} /\
                                 &0 < dist (x,Cx (&1)) /\
                                 dist (x,Cx (&1)) < d
                                 ==> &1 <=
                                     norm
                                     (zeta x pow 3 *
                                      zeta (x + ii * Cx y) pow 4 *
                                      zeta (x + Cx (&2) * ii * Cx y) pow 2))
                        proof
                          take &1;
                        qed by (REWRITE_TAC [REAL_LT_01; IN_ELIM_THM] THEN SIMP_TAC [ZETA_MULTIPLE_BOUND; REAL_CX]), hyp2, fold, case_hyp2, hyp3, fact;
                      end;
                      Cx (&1) limit_point_of {s | real s /\ &1 < Re s} /\
                      ((\x.
                            zeta x pow 3 *
                            zeta (x + ii * Cx y) pow 4 *
                            zeta (x + Cx (&2) * ii * Cx y) pow 2) -->
                       (Cx (&0) *
                        complex_derivative (\x. zeta (x + ii * Cx y)) (Cx (&1)) pow 4) *
                       zeta (Cx (&1) + Cx (&2) * ii * Cx y) pow 2)
                      (at (Cx (&1)) within {s | real s /\ &1 < Re s}) /\
                      (exists d.
                           &0 < d /\
                           (forall x.
                                x IN {s | real s /\ &1 < Re s} /\
                                &0 < dist (x,Cx (&1)) /\
                                dist (x,Cx (&1)) < d
                                ==> &1 <=
                                    norm
                                    (zeta x pow 3 *
                                     zeta (x + ii * Cx y) pow 4 *
                                     zeta (x + Cx (&2) * ii * Cx y) pow 2))) [sufficient7] by ASM_REWRITE_TAC [], hyp2, fold, case_hyp2, hyp3, fact, sufficient8;
                    qed by REWRITE_TAC [EVENTUALLY_WITHIN; TRIVIAL_LIMIT_WITHIN], sufficient7;
                    &1 <=
                    norm
                    ((Cx (&0) *
                      complex_derivative (\x. zeta (x + ii * Cx y)) (Cx (&1)) pow 4) *
                     zeta (Cx (&1) + Cx (&2) * ii * Cx y) pow 2) [sufficient5] by MATCH_MP_TAC
                      (ISPEC `at (Cx(&1)) within {s | real s /\ &1 < Re s}`
                         LIM_NORM_LBOUND), sufficient6;
                  qed by SIMP_TAC [], hyp2, fold, case_hyp2, hyp3, sufficient5;
                qed by SUBGOAL_THEN
                  `~(&1 <= norm((Cx(&0) *
                                complex_derivative (\x. zeta(x + ii * Cx y)) (Cx(&1)) pow 4) *
                                zeta (Cx(&1) + Cx (&2) * ii * Cx(y)) pow 2))`
                  MP_TAC, hyp2, fold, case_hyp2, hyp3, first2, second2;
              end;
            qed by DISCH_TAC, hyp2, fold, case_hyp2, sufficient4;
          end;
        qed by SUBS, definition, result;
        ~(zeta (Cx (Re s) + ii * Cx (Im s)) = Cx (&0)) [sufficient2] by ASM_REWRITE_TAC [], hyp2, sufficient3;
      qed by SUBST1_TAC (SPEC `s:complex` COMPLEX_EXPAND), hyp2, sufficient2;
    end;
  qed by STRIP_TAC, first, second;
qed by REWRITE_TAC [REAL_ARITH `&1 <= x <=> &1 < x \/ x = &1`], sufficient;
|miz}));;

let NEARZETA_NONZERO = Miz3_inline.prove
 (`!s. &1 <= Re s ==> ~(nearzeta 1 s + Cx (&1) = Cx(&0))`,
  ("@binding:100/pnt.ml:1050:4:NEARZETA_NONZERO:0", {miz|!s.
    real_le (real_of_num 1) (Re s)
    ==> ~(vector_add (nearzeta 1 s) (Cx (real_of_num 1)) =
          Cx (real_of_num 0)) [1]
proof
  let s be real^2;
  real_le (real_of_num 1) (Re s)
  ==> ~(vector_add (nearzeta 1 s) (Cx (real_of_num 1)) =
        Cx (real_of_num 0)) [2]
  proof
    assume real_le (real_of_num 1) (Re s) [3];
    s = Cx (real_of_num 1)
    ==> ~(complex_derivative (nearzeta 1) (Cx (real_of_num 1)) =
    Cx (real_of_num 0))
    ==> ~(vector_add (nearzeta 1 s) (Cx (real_of_num 1)) = Cx (real_of_num 0)) [4]
    proof
      assume s = Cx (real_of_num 1) [5];
      real_le (real_of_num 1) (Re s)
      ==> s = Cx (real_of_num 1)
      ==> ~(complex_derivative (nearzeta 1) (Cx (real_of_num 1)) =
            Cx (real_of_num 0))
      ==> ~(vector_add (Cx (real_of_num 0)) (Cx (real_of_num 1)) =
            Cx (real_of_num 0)) [6] from CONV_TAC COMPLEX_FIELD;
      ~(complex_derivative (nearzeta 1) (Cx (real_of_num 1)) =
        Cx (real_of_num 0))
      ==> ~(vector_add (Cx (real_of_num 0)) (Cx (real_of_num 1)) =
            Cx (real_of_num 0)) [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),3,5,6;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [NEARZETA_1; ARITH; CPOW_1]),3,5,7;
    ~(s = Cx (real_of_num 1))
    ==> ~(complex_div
    (vector_add (nearzeta 1 s)
    (complex_div (Cx (real_of_num 1))
    (Cx (real_of_num 1) cpow vector_sub s (Cx (real_of_num 1)))))
    (vector_sub s (Cx (real_of_num 1))) =
    Cx (real_of_num 0))
    ==> ~(vector_add (nearzeta 1 s) (Cx (real_of_num 1)) = Cx (real_of_num 0)) [8]
    proof
      assume ~(s = Cx (real_of_num 1)) [9];
      real_le (real_of_num 1) (Re s)
      ==> ~(s = Cx (real_of_num 1))
      ==> ~(complex_div
            (vector_add (nearzeta 1 s)
            (complex_div (Cx (real_of_num 1)) (Cx (real_of_num 1))))
            (vector_sub s (Cx (real_of_num 1))) =
            Cx (real_of_num 0))
      ==> ~(vector_add (nearzeta 1 s) (Cx (real_of_num 1)) =
            Cx (real_of_num 0)) [10] from CONV_TAC COMPLEX_FIELD;
      ~(complex_div
        (vector_add (nearzeta 1 s)
        (complex_div (Cx (real_of_num 1)) (Cx (real_of_num 1))))
        (vector_sub s (Cx (real_of_num 1))) =
        Cx (real_of_num 0))
      ==> ~(vector_add (nearzeta 1 s) (Cx (real_of_num 1)) =
            Cx (real_of_num 0)) [11]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),3,9,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [NEARZETA_1; ARITH; CPOW_1]),3,9,11;
    ~((if s = Cx (real_of_num 1)
     then complex_derivative (nearzeta 1) (Cx (real_of_num 1))
     else complex_div
    (vector_add (nearzeta 1 s)
    (complex_div (Cx (real_of_num 1))
    (Cx (real_of_num 1) cpow vector_sub s (Cx (real_of_num 1)))))
    (vector_sub s (Cx (real_of_num 1)))) =
    Cx (real_of_num 0))
    ==> ~(vector_add (nearzeta 1 s) (Cx (real_of_num 1)) = Cx (real_of_num 0)) [12]
      by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),3,4,8;
    ~(zeta s = Cx (real_of_num 0))
    ==> ~(vector_add (nearzeta 1 s) (Cx (real_of_num 1)) = Cx (real_of_num 0)) [13]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [zeta; genzeta]),3,12;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP ZETA_NONZERO))),3,13;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The logarithmic derivative of the zeta function.                          *)
(* ------------------------------------------------------------------------- *)

let NORM_CLOG_BOUND = Miz3_inline.prove
 (`norm(z) <= &1 / &2 ==> norm(clog(Cx(&1) - z)) <= &2 * norm(z)`,
  ("@binding:100/pnt.ml:1062:4:NORM_CLOG_BOUND:0", {miz|parameter z be real^2;
norm z <= &1 / &2 ==> norm (clog (Cx (&1) - z)) <= &2 * norm z
proof
  assume norm z <= &1 / &2 [hyp];
  convex (cball (Cx (&0),&1 / &2)) /\
  (forall x.
       x IN cball (Cx (&0),&1 / &2)
       ==> ((\z. clog (Cx (&1) - z)) has_complex_derivative
            (\z. inv (z - Cx (&1))) x)
           (at x within cball (Cx (&0),&1 / &2)) /\
           norm ((\z. inv (z - Cx (&1))) x) <= &2) [first]
  proof
    now [sufficient3]
      let w be real^2;
      thus norm w <= &1 / &2
      ==> ((\z. clog (Cx (&1) - z)) has_complex_derivative inv (w - Cx (&1)))
          (at w within cball (Cx (&0),&1 / &2)) /\
          norm (inv (w - Cx (&1))) <= &2
      proof
        assume norm w <= &1 / &2 [hyp2];
        thus ((\z. clog (Cx (&1) - z)) has_complex_derivative inv (w - Cx (&1)))
        (at w within cball (Cx (&0),&1 / &2))
        proof
          abs (Re w) <= norm w /\ abs (Im w) <= norm w ==> Re w < Re (Cx (&1)) [sufficient12] by (REWRITE_TAC [RE_SUB; RE_CX] THEN ASM_REAL_ARITH_TAC), hyp, hyp2;
          Re w < Re (Cx (&1)) [sufficient11] by MP_TAC (SPEC `w:complex` COMPLEX_NORM_GE_RE_IM), hyp, hyp2, sufficient12;
          &0 < Re (Cx (&1) - w) [sufficient10] by REWRITE_TAC [RE_SUB; REAL_SUB_LT], sufficient11;
          Im (Cx (&1) - w) = &0 ==> &0 < Re (Cx (&1) - w) [sufficient9] by DISCH_THEN (K ALL_TAC), hyp, hyp2, sufficient10;
          (Im (Cx (&1) - w) = &0 ==> &0 < Re (Cx (&1) - w)) /\
          --inv (Cx (&1) - w) = inv (w - Cx (&1)) [sufficient8] by REWRITE_TAC [COMPLEX_NEG_INV; COMPLEX_NEG_SUB], sufficient9;
          (Im (Cx (&1) - w) = &0 ==> &0 < Re (Cx (&1) - w)) /\
          (Cx (&0) - Cx (&1)) * inv (Cx (&1) - w) = inv (w - Cx (&1)) [sufficient7] by REWRITE_TAC [COMPLEX_RING `(Cx(&0) - Cx(&1)) * x = --x`], sufficient8;
        qed by COMPLEX_DIFF_TAC, hyp, hyp2, sufficient7;
        thus norm (inv (w - Cx (&1))) <= &2
        proof
          &0 < &1 / &2 /\ &1 / &2 <= norm (w - Cx (&1)) [sufficient6] by (MP_TAC (SPEC `1` COMPLEX_NORM_NUM) THEN ASM_NORM_ARITH_TAC), hyp, hyp2;
          inv (norm (w - Cx (&1))) <= inv (&1 / &2) [sufficient5] by MATCH_MP_TAC REAL_LE_INV2, sufficient6;
          norm (inv (w - Cx (&1))) <= inv (&1 / &2) [sufficient4] by REWRITE_TAC [COMPLEX_NORM_INV], sufficient5;
        qed by SUBST1_TAC (SYM (REAL_RAT_REDUCE_CONV `inv(&1 / &2)`)), hyp, hyp2, sufficient4;
      end;
    end;
    forall x.
        norm x <= &1 / &2
        ==> ((\z. clog (Cx (&1) - z)) has_complex_derivative
             inv (x - Cx (&1)))
            (at x within cball (Cx (&0),&1 / &2)) /\
            norm (inv (x - Cx (&1))) <= &2 [sufficient2] by X_GEN_TAC `w:complex`, hyp, sufficient3;
  qed by REWRITE_TAC [CONVEX_CBALL; IN_CBALL; dist; COMPLEX_SUB_LZERO; NORM_NEG], sufficient2;
  (forall x y.
       x IN cball (Cx (&0),&1 / &2) /\ y IN cball (Cx (&0),&1 / &2)
       ==> norm ((\z. clog (Cx (&1) - z)) x - (\z. clog (Cx (&1) - z)) y) <=
           &2 * norm (x - y))
  ==> norm (clog (Cx (&1) - z)) <= &2 * norm z [second]
  proof
    dist (Cx (&0),z) <= &1 / &2 /\ &0 <= &1 / &2 [sufficient17] by (ASM_REWRITE_TAC [dist; COMPLEX_SUB_LZERO; NORM_NEG] THEN CONV_TAC REAL_RAT_REDUCE_CONV), hyp;
    z IN cball (Cx (&0),&1 / &2) /\ &0 <= &1 / &2 [sufficient16] by REWRITE_TAC [IN_CBALL], sufficient17;
    z IN cball (Cx (&0),&1 / &2) /\ Cx (&0) IN cball (Cx (&0),&1 / &2) [sufficient15] by ASM_REWRITE_TAC [CENTRE_IN_CBALL], hyp, sufficient16;
    (z IN cball (Cx (&0),&1 / &2) /\ Cx (&0) IN cball (Cx (&0),&1 / &2)
     ==> norm (clog (Cx (&1) - z)) <= &2 * norm z)
    ==> norm (clog (Cx (&1) - z)) <= &2 * norm z [sufficient14] by DISCH_THEN MATCH_MP_TAC, hyp, sufficient15;
    (z IN cball (Cx (&0),&1 / &2) /\ Cx (&0) IN cball (Cx (&0),&1 / &2)
     ==> norm
         ((\z. clog (Cx (&1) - z)) z - (\z. clog (Cx (&1) - z)) (Cx (&0))) <=
         &2 * norm (z - Cx (&0)))
    ==> norm (clog (Cx (&1) - z)) <= &2 * norm z [sufficient13] by REWRITE_TAC [COMPLEX_SUB_RZERO; CLOG_1], sufficient14;
  qed by DISCH_THEN ((o) MP_TAC (SPECL [`z:complex`; `Cx(&0)`])), hyp, sufficient13;
  (convex (cball (Cx (&0),&1 / &2)) /\
   (forall x.
        x IN cball (Cx (&0),&1 / &2)
        ==> ((\z. clog (Cx (&1) - z)) has_complex_derivative
             (\z. inv (z - Cx (&1))) x)
            (at x within cball (Cx (&0),&1 / &2)) /\
            norm ((\z. inv (z - Cx (&1))) x) <= &2)
   ==> (forall x y.
            x IN cball (Cx (&0),&1 / &2) /\ y IN cball (Cx (&0),&1 / &2)
            ==> norm
                ((\z. clog (Cx (&1) - z)) x - (\z. clog (Cx (&1) - z)) y) <=
                &2 * norm (x - y)))
  ==> norm (clog (Cx (&1) - z)) <= &2 * norm z [sufficient] by ANTS_TAC, hyp, first, second;
qed by MP_TAC
  (ISPECL
     [`\z. clog(Cx(&1) - z)`;
     `\z. inv(z - Cx(&1))`;
     `cball(Cx(&0),&1 / &2)`;
     `&2`] COMPLEX_DIFFERENTIABLE_BOUND), hyp, sufficient;
|miz}));;

let LOGZETA_EXISTS = prove
 (`?logzeta logzeta'.
        !s. s IN {s | Re s > &1}
            ==> ((\p. clog(Cx(&1) - inv(Cx(&p) cpow s)))
                 sums logzeta(s))
                {p | prime p} /\
                ((\p. clog(Cx(&p)) / (Cx(&p) cpow s - Cx(&1)))
                 sums logzeta'(s))
                {p | prime p} /\
                (logzeta has_complex_derivative logzeta'(s)) (at s)`,
  MATCH_MP_TAC SERIES_AND_DERIVATIVE_COMPARISON_COMPLEX THEN
  REWRITE_TAC[OPEN_HALFSPACE_RE_GT] THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; real_gt] THEN
    REPEAT STRIP_TAC THEN COMPLEX_DIFF_TAC THEN
    ASM_SIMP_TAC[CPOW_EQ_0; CX_INJ; REAL_OF_NUM_EQ; PRIME_IMP_NZ;
      COMPLEX_SUB_LZERO; COMPLEX_MUL_LID; COMPLEX_FIELD
       `~(x = Cx(&0)) ==> --(a * x) / x pow 2 = --(a / x)`] THEN
    REWRITE_TAC[complex_div; COMPLEX_MUL_LNEG; COMPLEX_NEG_NEG] THEN
    REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC; GSYM COMPLEX_INV_MUL] THEN
    ASM_SIMP_TAC[CPOW_EQ_0; CX_INJ; REAL_OF_NUM_EQ; PRIME_IMP_NZ; COMPLEX_FIELD
     `~(y = Cx(&0)) ==> y * (Cx(&1) - inv(y)) = y - Cx(&1)`] THEN
    DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[RE_SUB; REAL_SUB_LT] THEN
    MATCH_MP_TAC(REAL_ARITH `!y. abs x <= y /\ y < w ==> x < w`) THEN
    EXISTS_TAC `norm(inv (Cx (&p) cpow s))` THEN
    REWRITE_TAC[COMPLEX_NORM_GE_RE_IM] THEN REWRITE_TAC[RE_CX] THEN
    ASM_SIMP_TAC[COMPLEX_NORM_INV; NORM_CPOW_REAL; REAL_CX; RE_CX;
                 REAL_OF_NUM_LT; LT_NZ; PRIME_IMP_NZ] THEN
    REWRITE_TAC[GSYM REAL_EXP_NEG; GSYM REAL_EXP_0; REAL_EXP_MONO_LT] THEN
    REWRITE_TAC[REAL_LT_LNEG; REAL_ADD_RID] THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_SIMP_TAC[LOG_POS_LT; REAL_OF_NUM_LT; ARITH_RULE `1 < p <=> 2 <= p`;
                 PRIME_GE_2] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM; real_gt] THEN X_GEN_TAC `s:complex` THEN
  DISCH_TAC THEN EXISTS_TAC `(Re(s) - &1) / &2` THEN
  EXISTS_TAC `\p. Cx(&2) / Cx(&p) cpow (Cx(&1 + (Re(s) - &1) / &2))` THEN
  ASM_REWRITE_TAC[REAL_HALF; REAL_SUB_LT; RIGHT_EXISTS_AND_THM] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[complex_div] THEN MATCH_MP_TAC SUMMABLE_COMPLEX_LMUL THEN
    MATCH_MP_TAC SUMMABLE_SUBSET_COMPLEX THEN EXISTS_TAC `from 1` THEN
    SIMP_TAC[CPOW_REAL_REAL; IN_FROM; REAL_CX; RE_CX; REAL_OF_NUM_LT;
             ARITH_RULE `0 < n <=> 1 <= n`; GSYM CX_INV; REAL_LE_INV_EQ;
             REAL_EXP_POS_LE] THEN
    SIMP_TAC[SUBSET; IN_ELIM_THM; IN_FROM; PRIME_GE_2;
             ARITH_RULE `2 <= p ==> 1 <= p`] THEN
    REWRITE_TAC[summable] THEN
    EXISTS_TAC `zeta(Cx(&1 + (Re s - &1) / &2))` THEN
    ONCE_REWRITE_TAC[COMPLEX_RING `inv(x) = Cx(&1) * inv x`] THEN
    REWRITE_TAC[GSYM complex_div] THEN MATCH_MP_TAC ZETA_CONVERGES THEN
    REWRITE_TAC[RE_CX] THEN POP_ASSUM MP_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SIMP_TAC[CPOW_REAL_REAL; IN_FROM; REAL_CX; RE_CX; REAL_OF_NUM_LT; LT_NZ;
             PRIME_IMP_NZ; GSYM CX_DIV; REAL_CX; REAL_LE_DIV; REAL_POS;
             REAL_EXP_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `summable (from 1) (\n. Cx (&1) / Cx (&n) cpow (Cx(&1 + (Re s - &1) / &2)))`
  MP_TAC THENL
   [REWRITE_TAC[summable] THEN
    EXISTS_TAC `zeta(Cx(&1 + (Re s - &1) / &2))` THEN
    MATCH_MP_TAC ZETA_CONVERGES THEN
    REWRITE_TAC[RE_CX] THEN POP_ASSUM MP_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `&1 / &2` o MATCH_MP SERIES_GOESTOZERO) THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `p:num` THEN
  DISCH_THEN(fun th ->
    X_GEN_TAC `y:complex` THEN STRIP_TAC THEN MP_TAC th) THEN
  ASM_SIMP_TAC[IN_FROM; PRIME_IMP_NZ; ARITH_RULE `1 <= n <=> ~(n = 0)`] THEN
  DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&2 * norm(inv(Cx(&p) cpow y))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NORM_CLOG_BOUND THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
     `x < a ==> y <= x ==> y <= a`)) THEN
    REWRITE_TAC[complex_div; COMPLEX_MUL_LID];
    SIMP_TAC[complex_div; COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS]] THEN
  REWRITE_TAC[GSYM CPOW_NEG] THEN
  ASM_SIMP_TAC[NORM_CPOW_REAL_MONO; REAL_CX; RE_CX; REAL_OF_NUM_LT; PRIME_GE_2;
               ARITH_RULE `2 <= p ==> 1 < p`] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP IN_BALL_RE) THEN
  REWRITE_TAC[RE_NEG; RE_CX] THEN REAL_ARITH_TAC);;

let LOGZETA_PROPERTIES =
  new_specification ["logzeta"; "logzeta'"] LOGZETA_EXISTS;;

let [LOGZETA_CONVERGES; LOGZETA'_CONVERGES; HAS_COMPLEX_DERIVATIVE_LOGZETA] =
    [(Miz3_inline.theorem "@binding:100/pnt.ml:1176:5:LOGZETA_CONVERGES:0" {miz|!s.
    real_lt (real_of_num 1) (Re s)
    ==> ((\p.
              clog
              (vector_sub (Cx (real_of_num 1))
              (complex_inv (Cx (real_of_num p) cpow s)))) sums
         logzeta s)
        {p | prime p} [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (CONJUNCTS\n     (REWRITE_RULE\n        [IN_ELIM_THM;\n        FORALL_AND_THM;\n        real_gt;\n        TAUT (parse_term \"a ==> b /\\\\ c <=> (a ==> b) /\\\\ (a ==> c)\")]\n        LOGZETA_PROPERTIES)) 0)";
|miz});(Miz3_inline.theorem "@binding:100/pnt.ml:1176:24:LOGZETA'_CONVERGES:0" {miz|!s.
    real_lt (real_of_num 1) (Re s)
    ==> ((\p.
              complex_div (clog (Cx (real_of_num p)))
              (vector_sub (Cx (real_of_num p) cpow s)
              (Cx (real_of_num 1)))) sums
         logzeta' s)
        {p | prime p} [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (CONJUNCTS\n     (REWRITE_RULE\n        [IN_ELIM_THM;\n        FORALL_AND_THM;\n        real_gt;\n        TAUT (parse_term \"a ==> b /\\\\ c <=> (a ==> b) /\\\\ (a ==> c)\")]\n        LOGZETA_PROPERTIES)) 1)";
|miz});(Miz3_inline.theorem "@binding:100/pnt.ml:1176:44:HAS_COMPLEX_DERIVATIVE_LOGZETA:0" {miz|!s.
    real_lt (real_of_num 1) (Re s)
    ==> (logzeta has_complex_derivative logzeta' s) (at s) [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (CONJUNCTS\n     (REWRITE_RULE\n        [IN_ELIM_THM;\n        FORALL_AND_THM;\n        real_gt;\n        TAUT (parse_term \"a ==> b /\\\\ c <=> (a ==> b) /\\\\ (a ==> c)\")]\n        LOGZETA_PROPERTIES)) 2)";
|miz})];;

let CEXP_LOGZETA = Miz3_inline.prove
 (`!s. &1 < Re s ==> cexp(--(logzeta s)) = zeta s`,
  ("@binding:100/pnt.ml:1181:4:CEXP_LOGZETA:0", {miz|forall s. &1 < Re s ==> cexp (--logzeta s) = zeta s
proof
  let s be real^2;
  assume &1 < Re s [hyp];
  exists f.
      ~trivial_limit sequentially /\
      (f --> cexp (--logzeta s)) sequentially /\
      (f --> zeta s) sequentially [sufficient]
  proof
    take \n.
        cexp
        (vsum ({p | prime p} INTER (0..n))
        (\p. --clog (Cx (&1) - inv (Cx (&p) cpow s))));
    ((\n.
          cexp
          (vsum ({p | prime p} INTER (0..n))
          (\p. --clog (Cx (&1) - inv (Cx (&p) cpow s))))) -->
     cexp (--logzeta s))
    sequentially /\
    ((\n.
          cexp
          (vsum ({p | prime p} INTER (0..n))
          (\p. --clog (Cx (&1) - inv (Cx (&p) cpow s))))) -->
     zeta s)
    sequentially [sufficient2]
    proof
      thus ((\n.
            cexp
            (vsum ({p | prime p} INTER (0..n))
            (\p. --clog (Cx (&1) - inv (Cx (&p) cpow s))))) -->
       cexp (--logzeta s))
      sequentially
      proof
        ((\p. clog (Cx (&1) - inv (Cx (&p) cpow s))) sums logzeta s)
        {p | prime p} [sufficient31] by ASM_SIMP_TAC [LOGZETA_CONVERGES], hyp;
        ((\p. --clog (Cx (&1) - inv (Cx (&p) cpow s))) sums --logzeta s)
        {p | prime p} [sufficient30] by MATCH_MP_TAC SERIES_NEG, sufficient31;
        ((\n.
              vsum ({p | prime p} INTER (0..n))
              (\p. --clog (Cx (&1) - inv (Cx (&p) cpow s)))) -->
         --logzeta s)
        sequentially [sufficient29] by REWRITE_TAC [GSYM sums], sufficient30;
        (forall x.
             (x --> --logzeta s) sequentially
             ==> ((\x'. cexp (x x')) --> cexp (--logzeta s)) sequentially)
        ==> ((\n.
                  cexp
                  (vsum ({p | prime p} INTER (0..n))
                  (\p. --clog (Cx (&1) - inv (Cx (&p) cpow s))))) -->
             cexp (--logzeta s))
            sequentially [sufficient28] by DISCH_THEN MATCH_MP_TAC, hyp, sufficient29;
        (cexp continuous at (--logzeta s) <=>
         (forall x.
              (x --> --logzeta s) sequentially
              ==> (cexp o x --> cexp (--logzeta s)) sequentially))
        ==> ((\n.
                  cexp
                  (vsum ({p | prime p} INTER (0..n))
                  (\p. --clog (Cx (&1) - inv (Cx (&p) cpow s))))) -->
             cexp (--logzeta s))
            sequentially [sufficient27] by REWRITE_TAC [CONTINUOUS_AT_CEXP; o_DEF], sufficient28;
      qed by MP_TAC
        (ISPECL [`cexp`; `--logzeta s`]
           CONTINUOUS_AT_SEQUENTIALLY), hyp, sufficient27;
      thus ((\n.
            cexp
            (vsum ({p | prime p} INTER (0..n))
            (\p. --clog (Cx (&1) - inv (Cx (&p) cpow s))))) -->
       zeta s)
      sequentially
      proof
        exists f.
            ((\x.
                  f x -
                  (\n.
                       cproduct ({p | prime p} INTER (0..n))
                       (\x. cexp (--clog (Cx (&1) - inv (Cx (&x) cpow s)))))
                  x) -->
             vec 0)
            sequentially /\
            (f --> zeta s) sequentially [sufficient4]
        proof
          take \n.
              cproduct {p | prime p /\ p <= n}
              (\p. inv (Cx (&1) - inv (Cx (&p) cpow s)));
          now [sufficient8]
            let n be num;
            thus (\x.
                 (\x.
                      cproduct {p | prime p /\ p <= x}
                      (\p. inv (Cx (&1) - inv (Cx (&p) cpow s))) -
                      cproduct ({p | prime p} INTER (0..x))
                      (\x. cexp (--clog (Cx (&1) - inv (Cx (&x) cpow s)))))
                 x =
                 vec 0)
            n
            proof
              now [sufficient12]
                let p be num;
                thus p IN {p | prime p /\ p <= n}
                ==> (\p. inv (Cx (&1) - inv (Cx (&p) cpow s))) p =
                    (\x. cexp (--clog (Cx (&1) - inv (Cx (&x) cpow s)))) p
                proof
                  prime p /\ p <= n
                  ==> inv (Cx (&1) - inv (Cx (&p) cpow s)) =
                      inv (cexp (clog (Cx (&1) - inv (Cx (&p) cpow s)))) [sufficient13]
                  proof
                    assume prime p /\ p <= n [hyp2];
                    prime p [part] by MESON_TAC, hyp2;
                    p <= n [part2] by MESON_TAC, hyp2;
                    2 <= p [fact] by MATCH_MP PRIME_GE_2, part;
                    2 <= p ==> &1 < &p [sufficient26] by (REWRITE_TAC [REAL_OF_NUM_LT] THEN ARITH_TAC), hyp, part, part2;
                    &1 < &p [sufficient25] by MATCH_MP_TAC, sufficient26, fact;
                    &0 < log (&p) [sufficient24] by MATCH_MP_TAC LOG_POS_LT, sufficient25;
                    ~(log (&p) = &0) [sufficient23] by MATCH_MP_TAC REAL_LT_IMP_NZ, sufficient24;
                    ~(Re s = &0 \/ log (&p) = &0) [sufficient22] by ASM_SIMP_TAC [REAL_ARITH `&1 < s ==> ~(s = &0)`], hyp, part, part2, sufficient23;
                    ~(--(Re s * log (&p)) = &0) [sufficient21] by REWRITE_TAC [REAL_NEG_EQ_0; REAL_ENTIRE], sufficient22;
                    ~(inv (exp (Re s * log (&p))) = &1) [sufficient20] by REWRITE_TAC [GSYM REAL_EXP_0; GSYM REAL_EXP_NEG; REAL_EXP_INJ], sufficient21;
                    ~(&1 = inv (exp (Re s * log (&p)))) [sufficient19] by CONV_TAC (RAND_CONV SYM_CONV), hyp, part, part2, sufficient20;
                    norm (Cx (&1)) = norm (inv (Cx (&p) cpow s)) ==> false [sufficient18] by ASM_SIMP_TAC
                      [NORM_CPOW_REAL;
                      REAL_CX;
                      REAL_OF_NUM_LT;
                      RE_CX;
                      REAL_ABS_NUM;
                      COMPLEX_NORM_INV;
                      PRIME_IMP_NZ;
                      LT_NZ;
                      COMPLEX_NORM_CX;
                      REAL_EXP_EQ_1], hyp, part, part2, sufficient19;
                    ~(Cx (&1) = inv (Cx (&p) cpow s)) [sufficient17] by DISCH_THEN ((o) MP_TAC (AP_TERM `norm:complex->real`)), hyp, part, part2, sufficient18;
                    ~(Cx (&1) - inv (Cx (&p) cpow s) = Cx (&0)) [sufficient16] by REWRITE_TAC [COMPLEX_SUB_0], sufficient17;
                    cexp (clog (Cx (&1) - inv (Cx (&p) cpow s))) =
                    Cx (&1) - inv (Cx (&p) cpow s) [sufficient15] by MATCH_MP_TAC CEXP_CLOG, sufficient16;
                    Cx (&1) - inv (Cx (&p) cpow s) =
                    cexp (clog (Cx (&1) - inv (Cx (&p) cpow s))) [sufficient14] by CONV_TAC SYM_CONV, hyp, part, part2, sufficient15;
                  qed by AP_TERM_TAC, sufficient14;
                qed by REWRITE_TAC [IN_ELIM_THM; CEXP_NEG], sufficient13;
              end;
              forall x.
                  x IN {p | prime p /\ p <= n}
                  ==> (\p. inv (Cx (&1) - inv (Cx (&p) cpow s))) x =
                      (\x. cexp (--clog (Cx (&1) - inv (Cx (&x) cpow s)))) x [sufficient11] by X_GEN_TAC `p:num`, hyp, sufficient12;
              cproduct {p | prime p /\ p <= n}
              (\p. inv (Cx (&1) - inv (Cx (&p) cpow s))) =
              cproduct {p | prime p /\ p <= n}
              (\x. cexp (--clog (Cx (&1) - inv (Cx (&x) cpow s)))) [sufficient10] by MATCH_MP_TAC CPRODUCT_EQ, sufficient11;
              cproduct {p | prime p /\ p <= n}
              (\p. inv (Cx (&1) - inv (Cx (&p) cpow s))) =
              cproduct ({p | prime p} INTER {x | x <= n})
              (\x. cexp (--clog (Cx (&1) - inv (Cx (&x) cpow s)))) [sufficient9] by REWRITE_TAC
                [SET_RULE `{x | P x} INTER {x | Q x} = {x | P x /\ Q x}`], sufficient10;
            qed by REWRITE_TAC [VECTOR_SUB_EQ; numseg; LE_0], sufficient9;
          end;
          forall x.
              (\x.
                   (\x.
                        cproduct {p | prime p /\ p <= x}
                        (\p. inv (Cx (&1) - inv (Cx (&p) cpow s))) -
                        cproduct ({p | prime p} INTER (0..x))
                        (\x. cexp (--clog (Cx (&1) - inv (Cx (&x) cpow s)))))
                   x =
                   vec 0)
              x [sufficient7] by X_GEN_TAC `n:num`, hyp, sufficient8;
          eventually
          (\x.
               (\x.
                    cproduct {p | prime p /\ p <= x}
                    (\p. inv (Cx (&1) - inv (Cx (&p) cpow s))) -
                    cproduct ({p | prime p} INTER (0..x))
                    (\x. cexp (--clog (Cx (&1) - inv (Cx (&x) cpow s)))))
               x =
               vec 0)
          sequentially [sufficient6] by MATCH_MP_TAC ALWAYS_EVENTUALLY, sufficient7;
          ((\x.
                cproduct {p | prime p /\ p <= x}
                (\p. inv (Cx (&1) - inv (Cx (&p) cpow s))) -
                cproduct ({p | prime p} INTER (0..x))
                (\x. cexp (--clog (Cx (&1) - inv (Cx (&x) cpow s))))) -->
           vec 0)
          sequentially [sufficient5] by MATCH_MP_TAC LIM_EVENTUALLY, sufficient6;
        qed by ASM_SIMP_TAC [EULER_PRODUCT], hyp, sufficient5;
        ((\n.
              cproduct ({p | prime p} INTER (0..n))
              (\x. cexp (--clog (Cx (&1) - inv (Cx (&x) cpow s))))) -->
         zeta s)
        sequentially [sufficient3] by MATCH_MP_TAC LIM_TRANSFORM, sufficient4;
      qed by SIMP_TAC [CEXP_VSUM; FINITE_INTER_NUMSEG], hyp, sufficient3;
    end;
  qed by REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY], sufficient2;
qed by MATCH_MP_TAC (ISPEC `sequentially` LIM_UNIQUE), sufficient;
|miz}));;

let HAS_COMPLEX_DERIVATIVE_ZETA = Miz3_inline.prove
 (`!s. &1 < Re s ==> (zeta has_complex_derivative
                      (--(logzeta'(s)) * zeta(s))) (at s)`,
  ("@binding:100/pnt.ml:1215:4:HAS_COMPLEX_DERIVATIVE_ZETA:0", {miz|!s. (&1 < Re s
==> (zeta has_complex_derivative --logzeta' s * zeta s) (at s))
proof
  let s be real^2;
  assume &1 < Re s [hyp];
  exists f d.
      &0 < d /\
      (forall x'. dist (x',s) < d ==> f x' = zeta x') /\
      (f has_complex_derivative --logzeta' s * zeta s) (at s) [sufficient]
  proof
    take \s. cexp (--logzeta s);
    take Re s - &1;
    (forall x'. dist (x',s) < Re s - &1 ==> cexp (--logzeta x') = zeta x') /\
    ((\s. cexp (--logzeta s)) has_complex_derivative --logzeta' s * zeta s)
    (at s) [sufficient2]
    proof
      thus forall x'. dist (x',s) < Re s - &1 ==> cexp (--logzeta x') = zeta x'
      proof
        forall x'. x' IN ball (s,Re s - &1) ==> cexp (--logzeta x') = zeta x' [sufficient9]
        proof
          let x' be real^2;
          assume x' IN ball (s,Re s - &1) [hyp2];
          abs (Re x' - Re s) < Re s - &1 [fact] by MATCH_MP IN_BALL_RE, hyp2;
          &1 < Re s ==> abs (Re x' - Re s) < Re s - &1 ==> &1 < Re x' [sufficient12] by REAL_ARITH_TAC;
          abs (Re x' - Re s) < Re s - &1 ==> &1 < Re x' [sufficient11] by MATCH_MP_TAC, sufficient12, hyp;
          &1 < Re x' [sufficient10] by MATCH_MP_TAC, sufficient11, fact;
        qed by MATCH_MP_TAC CEXP_LOGZETA, sufficient10;
        forall x'. dist (s,x') < Re s - &1 ==> cexp (--logzeta x') = zeta x' [sufficient8] by REWRITE_TAC [GSYM IN_BALL], sufficient9;
      qed by ONCE_REWRITE_TAC [DIST_SYM], sufficient8;
      thus ((\s. cexp (--logzeta s)) has_complex_derivative --logzeta' s * zeta s)
      (at s)
      proof
        (logzeta has_complex_derivative logzeta' s) (at s) [sufficient7] by ASM_SIMP_TAC [HAS_COMPLEX_DERIVATIVE_LOGZETA], hyp;
        ((\s. --logzeta s) has_complex_derivative --logzeta' s) (at s) [sufficient6] by MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_NEG, sufficient7;
        ((\s. --logzeta s) has_complex_derivative --logzeta' s) (at s) /\
        (cexp has_complex_derivative zeta s) (at ((\s. --logzeta s) s)) [sufficient5] by ASM_SIMP_TAC [GSYM CEXP_LOGZETA; HAS_COMPLEX_DERIVATIVE_CEXP], hyp, sufficient6;
        (cexp o (\s. --logzeta s) has_complex_derivative zeta s * --logzeta' s)
        (at s) [sufficient4] by MATCH_MP_TAC COMPLEX_DIFF_CHAIN_AT, sufficient5;
        (cexp o (\s. --logzeta s) has_complex_derivative --logzeta' s * zeta s)
        (at s) [sufficient3] by ONCE_REWRITE_TAC [COMPLEX_MUL_SYM], sufficient4;
      qed by GEN_REWRITE_TAC ((o) RATOR_CONV LAND_CONV) [GSYM o_DEF], hyp, sufficient3;
    end;
  qed by ASM_REWRITE_TAC [REAL_SUB_LT], hyp, sufficient2;
qed by MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_AT, sufficient;
|miz}));;

let COMPLEX_DERIVATIVE_ZETA = Miz3_inline.prove
 (`!s. &1 < Re s
       ==> complex_derivative zeta s = --(logzeta'(s)) * zeta(s)`,
  ("@binding:100/pnt.ml:1234:4:COMPLEX_DERIVATIVE_ZETA:0", {miz|forall s.
    &1 < Re s ==> complex_derivative zeta s = --logzeta' s * zeta s
proof
  let s be real^2;
  assume &1 < Re s [hyp];
  (zeta has_complex_derivative --logzeta' s * zeta s) (at s) [sufficient] by ASM_SIMP_TAC [HAS_COMPLEX_DERIVATIVE_ZETA], hyp;
qed by MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE, sufficient;
|miz}));;

let CONVERGES_LOGZETA'' = Miz3_inline.prove
 (`!s. &1 < Re s
       ==> ((\p. Cx(log(&p)) / (Cx(&p) cpow s - Cx(&1))) sums
            (--(complex_derivative zeta s / zeta s))) {p | prime p}`,
  ("@binding:100/pnt.ml:1240:4:CONVERGES_LOGZETA'':0", {miz|!s. (&1 < Re s
==> ((\p. Cx (log (&p)) / (Cx (&p) cpow s - Cx (&1))) sums
     --(complex_derivative zeta s / zeta s))
    {p | prime p})
proof
  let s be real^2;
  assume &1 < Re s [hyp];
  --(complex_derivative zeta s / zeta s) = logzeta' s [first] by ASM_SIMP_TAC
    [ZETA_NONZERO_LEMMA;
    Miz3_import_facts.get
      "@binding:100/pnt.ml:1234:4:COMPLEX_DERIVATIVE_ZETA:0";
    COMPLEX_FIELD
      `~(b = Cx(&0)) ==> (--(a / b) = c <=> a = --c * b)`], hyp;
  ((\p. Cx (log (&p)) / (Cx (&p) cpow s - Cx (&1))) sums logzeta' s)
  {p | prime p} [second]
  proof
    exists f.
        (forall x.
             x IN {p | prime p}
             ==> f x = (\p. Cx (log (&p)) / (Cx (&p) cpow s - Cx (&1))) x) /\
        (f sums logzeta' s) {p | prime p} [sufficient]
    proof
      take \p. clog (Cx (&p)) / (Cx (&p) cpow s - Cx (&1));
    qed by (ASM_SIMP_TAC [LOGZETA'_CONVERGES; IN_ELIM_THM] THEN SIMP_TAC [CX_LOG; REAL_OF_NUM_LT; LT_NZ; PRIME_IMP_NZ]), hyp;
  qed by MATCH_MP_TAC SUMS_EQ, sufficient;
qed by SUBGOAL_THEN
  `--(complex_derivative zeta s / zeta s) = logzeta'(s)`
  SUBST1_TAC, hyp, first, second;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Some lemmas about negating a path.                                        *)
(* ------------------------------------------------------------------------- *)

let VALID_PATH_NEGATEPATH = Miz3_inline.prove
 (`!g. valid_path g ==> valid_path ((--) o g)`,
  ("@binding:100/pnt.ml:1258:4:VALID_PATH_NEGATEPATH:0", {miz|forall g. valid_path g ==> valid_path ((--) o g) by (REWRITE_TAC [valid_path; o_DEF] THEN ASM_SIMP_TAC [PIECEWISE_DIFFERENTIABLE_NEG]);
|miz}));;

let PATHSTART_NEGATEPATH = Miz3_inline.prove
 (`!g. pathstart((--) o g) = --(pathstart g)`,
  ("@binding:100/pnt.ml:1263:4:PATHSTART_NEGATEPATH:0", {miz|forall g. pathstart ((--) o g) = --pathstart g by REWRITE_TAC [pathstart; o_THM];
|miz}));;

let PATHFINISH_NEGATEPATH = Miz3_inline.prove
 (`!g. pathfinish((--) o g) = --(pathfinish g)`,
  ("@binding:100/pnt.ml:1267:4:PATHFINISH_NEGATEPATH:0", {miz|forall g. pathfinish ((--) o g) = --pathfinish g by REWRITE_TAC [pathfinish; o_THM];
|miz}));;

let PATH_IMAGE_NEGATEPATH = Miz3_inline.prove
 (`!g. path_image((--) o g) = IMAGE (--) (path_image g)`,
  ("@binding:100/pnt.ml:1271:4:PATH_IMAGE_NEGATEPATH:0", {miz|forall g. path_image ((--) o g) = IMAGE (--) (path_image g) by REWRITE_TAC [path_image; IMAGE_o];
|miz}));;

let HAS_PATH_INTEGRAL_NEGATEPATH = Miz3_inline.prove
 (`!g z. valid_path g /\ ((\z. f(--z)) has_path_integral (--i)) g
         ==> (f has_path_integral i) ((--) o g)`,
  ("@binding:100/pnt.ml:1275:4:HAS_PATH_INTEGRAL_NEGATEPATH:0", {miz|parameter f be real^2->real^2;
parameter i be real^2;
!g (z :?2014460).
    valid_path g /\
    ((\z. f (vector_neg z)) has_path_integral vector_neg i) g
    ==> (f has_path_integral i) (vector_neg o g) [1]
proof
  !g.
      valid_path g /\
      ((\z. f (vector_neg z)) has_path_integral vector_neg i) g
      ==> (f has_path_integral i) (vector_neg o g) [2]
  proof
    let g be real^1->real^2;
    valid_path g
    ==> ((\z. f (vector_neg z)) has_path_integral vector_neg i) g
    ==> (f has_path_integral i) (vector_neg o g) [3]
    proof
      assume valid_path g [4];
      g continuous_on closed_interval [vec 0,vec 1]
      ==> (?s.
               FINITE s /\
               (!x.
                    x IN closed_interval [vec 0,vec 1] DIFF s
                    ==> g differentiable at x))
      ==> (?s.
               negligible s /\
               (!x.
                    x IN closed_interval [vec 0,vec 1] DIFF s
                    ==> complex_mul (f ((vector_neg o g) x))
                        (vector_derivative (vector_neg o g)
                        (at x within closed_interval [vec 0,vec 1])) =
                        vector_neg
                        (complex_mul (f (vector_neg (g x)))
                        (vector_derivative g
                        (at x within closed_interval [vec 0,vec 1]))))) [5]
      proof
        assume (g continuous_on closed_interval [vec 0,vec 1]) [6];
        !s.
            FINITE s /\
            (!x.
                 x IN closed_interval [vec 0,vec 1] DIFF s
                 ==> g differentiable at x)
            ==> (!x.
                     x IN closed_interval [vec 0,vec 1] DIFF s
                     ==> complex_mul (f ((vector_neg o g) x))
                         (vector_derivative (vector_neg o g)
                         (at x within closed_interval [vec 0,vec 1])) =
                         vector_neg
                         (complex_mul (f (vector_neg (g x)))
                         (vector_derivative g
                         (at x within closed_interval [vec 0,vec 1])))) [7]
        proof
          let s be real^1->bool;
          FINITE s
          ==> (!x.
                   x IN closed_interval [vec 0,vec 1] DIFF s
                   ==> g differentiable at x)
          ==> (!x.
                   x IN closed_interval [vec 0,vec 1] DIFF s
                   ==> complex_mul (f ((vector_neg o g) x))
                       (vector_derivative (vector_neg o g)
                       (at x within closed_interval [vec 0,vec 1])) =
                       vector_neg
                       (complex_mul (f (vector_neg (g x)))
                       (vector_derivative g
                       (at x within closed_interval [vec 0,vec 1])))) [8]
          proof
            assume FINITE s [9];
            !t.
                (t IN closed_interval [vec 0,vec 1] DIFF s
                 ==> g differentiable at t)
                ==> t IN closed_interval [vec 0,vec 1] DIFF s
                ==> complex_mul (f ((vector_neg o g) t))
                    (vector_derivative (vector_neg o g)
                    (at t within closed_interval [vec 0,vec 1])) =
                    vector_neg
                    (complex_mul (f (vector_neg (g t)))
                    (vector_derivative g
                    (at t within closed_interval [vec 0,vec 1]))) [10]
            proof
              let t be real^1;
              t IN closed_interval [vec 0,vec 1] /\ ~(t IN s)
              ==> (t IN closed_interval [vec 0,vec 1] /\ ~(t IN s)
                   ==> g differentiable at t)
              ==> complex_mul (f ((vector_neg o g) t))
                  (vector_derivative (vector_neg o g)
                  (at t within closed_interval [vec 0,vec 1])) =
                  vector_neg
                  (complex_mul (f (vector_neg (g t)))
                  (vector_derivative g
                  (at t within closed_interval [vec 0,vec 1]))) [11]
              proof
                assume t IN closed_interval [vec 0,vec 1] /\ ~(t IN s) [12];
                g differentiable at t
                ==> complex_mul (f ((vector_neg o g) t))
                    (vector_derivative (vector_neg o g)
                    (at t within closed_interval [vec 0,vec 1])) =
                    vector_neg
                    (complex_mul (f (vector_neg (g t)))
                    (vector_derivative g
                    (at t within closed_interval [vec 0,vec 1]))) [13]
                proof
                  assume g differentiable at t [14];
                  (g has_vector_derivative
                   vector_derivative g
                   (at t within closed_interval [vec 0,vec 1]))
                  (at t within closed_interval [vec 0,vec 1]) [15]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC [GSYM VECTOR_DERIVATIVE_WORKS; DIFFERENTIABLE_AT_WITHIN]),4,6,9,12,14;
                  ((\x. vector_neg (g x)) has_vector_derivative
                   vector_neg
                   (vector_derivative g
                   (at t within closed_interval [vec 0,vec 1])))
                  (at t within closed_interval [vec 0,vec 1]) [16]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_NEG),4,6,9,12,14,15;
                  real_lt (drop (vec 0)) (drop (vec 1)) /\
                  t IN closed_interval [vec 0,vec 1] /\
                  ((\x. vector_neg (g x)) has_vector_derivative
                   vector_neg
                   (vector_derivative g
                   (at t within closed_interval [vec 0,vec 1])))
                  (at t within closed_interval [vec 0,vec 1]) [17]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [DROP_VEC; REAL_LT_01]),4,6,9,12,14,16;
                  vector_derivative (\x. vector_neg (g x))
                  (at t within closed_interval [vec 0,vec 1]) =
                  vector_neg
                  (vector_derivative g
                  (at t within closed_interval [vec 0,vec 1])) [18]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC VECTOR_DERIVATIVE_WITHIN_CLOSED_INTERVAL),4,6,9,12,14,17;
                  complex_mul (f (vector_neg (g t)))
                  (vector_derivative (\x. vector_neg (g x))
                  (at t within closed_interval [vec 0,vec 1])) =
                  complex_mul (f (vector_neg (g t)))
                  (vector_neg
                  (vector_derivative g
                  (at t within closed_interval [vec 0,vec 1]))) [19]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (AP_TERM_TAC),4,6,9,12,14,18;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [o_DEF; GSYM COMPLEX_MUL_RNEG]),4,6,9,12,14,19;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,6,9,12,13;
              (t IN closed_interval [vec 0,vec 1] /\ ~(t IN s)
               ==> g differentiable at t)
              ==> t IN closed_interval [vec 0,vec 1] /\ ~(t IN s)
              ==> complex_mul (f ((vector_neg o g) t))
                  (vector_derivative (vector_neg o g)
                  (at t within closed_interval [vec 0,vec 1])) =
                  vector_neg
                  (complex_mul (f (vector_neg (g t)))
                  (vector_derivative g
                  (at t within closed_interval [vec 0,vec 1]))) [20]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (fun th -> then_ DISCH_TAC (MP_TAC th))),4,6,9,11;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_DIFF]),4,6,9,20;
            !x.
                (x IN closed_interval [vec 0,vec 1] DIFF s
                 ==> g differentiable at x)
                ==> x IN closed_interval [vec 0,vec 1] DIFF s
                ==> complex_mul (f ((vector_neg o g) x))
                    (vector_derivative (vector_neg o g)
                    (at x within closed_interval [vec 0,vec 1])) =
                    vector_neg
                    (complex_mul (f (vector_neg (g x)))
                    (vector_derivative g
                    (at x within closed_interval [vec 0,vec 1]))) [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "t:real^1")),4,6,9,10;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MONO_FORALL),4,6,9,21;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),4,6,8;
        !s.
            FINITE s /\
            (!x.
                 x IN closed_interval [vec 0,vec 1] DIFF s
                 ==> g differentiable at x)
            ==> negligible s /\
                (!x.
                     x IN closed_interval [vec 0,vec 1] DIFF s
                     ==> complex_mul (f ((vector_neg o g) x))
                         (vector_derivative (vector_neg o g)
                         (at x within closed_interval [vec 0,vec 1])) =
                         vector_neg
                         (complex_mul (f (vector_neg (g x)))
                         (vector_derivative g
                         (at x within closed_interval [vec 0,vec 1])))) [22]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [NEGLIGIBLE_FINITE]),4,6,7;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),4,6,22;
      g continuous_on closed_interval [vec 0,vec 1] /\
      (?s.
           FINITE s /\
           (!x.
                x IN closed_interval [vec 0,vec 1] DIFF s
                ==> g differentiable at x))
      ==> (?s.
               negligible s /\
               (!x.
                    x IN closed_interval [vec 0,vec 1] DIFF s
                    ==> complex_mul (f ((vector_neg o g) x))
                        (vector_derivative (vector_neg o g)
                        (at x within closed_interval [vec 0,vec 1])) =
                        vector_neg
                        (complex_mul (f (vector_neg (g x)))
                        (vector_derivative g
                        (at x within closed_interval [vec 0,vec 1]))))) [23]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),4,5;
      valid_path g
      ==> (?s.
               negligible s /\
               (!x.
                    x IN closed_interval [vec 0,vec 1] DIFF s
                    ==> (\x.
                             complex_mul (f ((vector_neg o g) x))
                             (vector_derivative (vector_neg o g)
                             (at x within
                              closed_interval [vec 0,vec 1])))
                        x =
                        (\x.
                             vector_neg
                             (complex_mul (f (vector_neg (g x)))
                             (vector_derivative g
                             (at x within
                              closed_interval [vec 0,vec 1]))))
                        x)) [24]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [valid_path; piecewise_differentiable_on])),4,23;
      ?s.
          negligible s /\
          (!x.
               x IN closed_interval [vec 0,vec 1] DIFF s
               ==> (\x.
                        complex_mul (f ((vector_neg o g) x))
                        (vector_derivative (vector_neg o g)
                        (at x within closed_interval [vec 0,vec 1])))
                   x =
                   (\x.
                        vector_neg
                        (complex_mul (f (vector_neg (g x)))
                        (vector_derivative g
                        (at x within closed_interval [vec 0,vec 1]))))
                   x) [25]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM MP_TAC)),4,24;
      ((\x.
            vector_neg
            (complex_mul (f (vector_neg (g x)))
            (vector_derivative g
            (at x within closed_interval [vec 0,vec 1])))) has_integral
       i)
      (closed_interval [vec 0,vec 1]) =
      ((\x.
            complex_mul (f ((vector_neg o g) x))
            (vector_derivative (vector_neg o g)
            (at x within closed_interval [vec 0,vec 1]))) has_integral
       i)
      (closed_interval [vec 0,vec 1]) [26]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC HAS_INTEGRAL_SPIKE_EQ),4,25;
      ((\x.
            vector_neg
            (complex_mul (f (vector_neg (g x)))
            (vector_derivative g
            (at x within closed_interval [vec 0,vec 1])))) has_integral
       i)
      (closed_interval [vec 0,vec 1])
      ==> ((\x.
                complex_mul (f ((vector_neg o g) x))
                (vector_derivative (vector_neg o g)
                (at x within closed_interval [vec 0,vec 1]))) has_integral
           i)
          (closed_interval [vec 0,vec 1]) [27]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC EQ_IMP),4,26;
      ((\x.
            vector_neg
            ((\x.
                  complex_mul (f (vector_neg (g x)))
                  (vector_derivative g
                  (at x within closed_interval [vec 0,vec 1])))
            x)) has_integral
       vector_neg (vector_neg i))
      (closed_interval [vec 0,vec 1])
      ==> ((\x.
                complex_mul (f ((vector_neg o g) x))
                (vector_derivative (vector_neg o g)
                (at x within closed_interval [vec 0,vec 1]))) has_integral
           i)
          (closed_interval [vec 0,vec 1]) [28]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [VECTOR_NEG_NEG])),4,27;
      ((\x.
            complex_mul (f (vector_neg (g x)))
            (vector_derivative g
            (at x within closed_interval [vec 0,vec 1]))) has_integral
       vector_neg i)
      (closed_interval [vec 0,vec 1])
      ==> ((\x.
                complex_mul (f ((vector_neg o g) x))
                (vector_derivative (vector_neg o g)
                (at x within closed_interval [vec 0,vec 1]))) has_integral
           i)
          (closed_interval [vec 0,vec 1]) [29]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP HAS_INTEGRAL_NEG))),4,28;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [has_path_integral]),4,29;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let WINDING_NUMBER_NEGATEPATH = Miz3_inline.prove
 (`!g z. valid_path g /\ ~(Cx(&0) IN path_image g)
         ==> winding_number((--) o g,Cx(&0)) = winding_number(g,Cx(&0))`,
  ("@binding:100/pnt.ml:1296:4:WINDING_NUMBER_NEGATEPATH:0", {miz|!g (z:?2014530). (valid_path g /\ ~(Cx (&0) IN path_image g)
==> winding_number ((--) o g,Cx (&0)) = winding_number (g,Cx (&0)))
proof
  let g be real^1->real^2;
  let z be ?2014530;
  assume valid_path g /\ ~(Cx (&0) IN path_image g) [hyp];
  (\z. Cx (&1) * inv (z - Cx (&0))) path_integrable_on g [sufficient8] by ASM_SIMP_TAC [GSYM complex_div; PATH_INTEGRABLE_INVERSEDIFF], hyp;
  ((\z. Cx (&1) * inv (z - Cx (&0))) has_path_integral
   path_integral g (\w. Cx (&1) * inv (w - Cx (&0))))
  g [sufficient7] by MATCH_MP_TAC HAS_PATH_INTEGRAL_INTEGRAL, sufficient8;
  ((\z. --(Cx (&1) * inv (z - Cx (&0)))) has_path_integral
   --path_integral g (\w. Cx (&1) * inv (w - Cx (&0))))
  g [sufficient6] by MATCH_MP_TAC HAS_PATH_INTEGRAL_NEG, sufficient7;
  ((\z. Cx (&1) / --(z - Cx (&0))) has_path_integral
   --path_integral g (\w. Cx (&1) / (w - Cx (&0))))
  g [sufficient5] by REWRITE_TAC [complex_div; COMPLEX_INV_NEG; COMPLEX_MUL_RNEG], sufficient6;
  valid_path g /\
  ((\z. (\w. Cx (&1) / (w - Cx (&0))) (--z)) has_path_integral
   --path_integral g (\w. Cx (&1) / (w - Cx (&0))))
  g [sufficient4] by ASM_REWRITE_TAC [COMPLEX_RING `--z - Cx(&0) = --(z - Cx(&0))`], hyp, sufficient5;
  ((\w. Cx (&1) / (w - Cx (&0))) has_path_integral
   path_integral g (\w. Cx (&1) / (w - Cx (&0))))
  ((--) o g) [sufficient3] by MATCH_MP_TAC HAS_PATH_INTEGRAL_NEGATEPATH, sufficient4;
  path_integral ((--) o g) (\w. Cx (&1) / (w - Cx (&0))) =
  path_integral g (\w. Cx (&1) / (w - Cx (&0))) [sufficient2] by MATCH_MP_TAC PATH_INTEGRAL_UNIQUE, sufficient3;
  Cx (&1) / (Cx (&2) * Cx pi * ii) *
  path_integral ((--) o g) (\w. Cx (&1) / (w - Cx (&0))) =
  Cx (&1) / (Cx (&2) * Cx pi * ii) *
  path_integral g (\w. Cx (&1) / (w - Cx (&0))) [sufficient] by AP_TERM_TAC, sufficient2;
qed by ASM_SIMP_TAC
  [WINDING_NUMBER_VALID_PATH;
  VALID_PATH_NEGATEPATH;
  PATH_IMAGE_NEGATEPATH;
  IN_IMAGE;
  UNWIND_THM2;
  COMPLEX_RING `Cx(&0) = --x <=> x = Cx(&0)`], hyp, sufficient;
|miz}));;

let PATH_INTEGRABLE_NEGATEPATH = Miz3_inline.prove
 (`!g z. valid_path g /\ (\z. f(--z)) path_integrable_on g
         ==> f path_integrable_on ((--) o g)`,
  ("@binding:100/pnt.ml:1311:4:PATH_INTEGRABLE_NEGATEPATH:0", {miz|parameter f be real^2->real^2;
!g (z:?2014578). (valid_path g /\ (\z. f (--z)) path_integrable_on g
==> f path_integrable_on (--) o g) by (REWRITE_TAC [path_integrable_on] THEN MESON_TAC [HAS_PATH_INTEGRAL_NEGATEPATH; COMPLEX_NEG_NEG]);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Some bounding lemmas given by Newman. BOUND_LEMMA_2 is my variant since I *)
(* use a slightly different contour.                                         *)
(* ------------------------------------------------------------------------- *)

let BOUND_LEMMA_0 = Miz3_inline.prove
 (`!z R. norm(z) = R
         ==> Cx(&1) / z + z / Cx(R) pow 2 = Cx(&2 * Re z / R pow 2)`,
  ("@binding:100/pnt.ml:1322:4:BOUND_LEMMA_0:0", {miz|forall z R.
    norm z = R
    ==> Cx (&1) / z + z / Cx R pow 2 = Cx (&2 * Re z / R pow 2)
proof
  let z be real^2;
  let R be real;
  assume norm z = R [hyp];
  Cx (&2 * Re z) * inv (Cx R pow 2) = Cx (&2 * Re z / R pow 2) [sufficient5] by REWRITE_TAC [CX_MUL; CX_DIV; CX_POW; complex_div; GSYM COMPLEX_MUL_ASSOC];
  (cnj z + z) * inv (Cx R pow 2) = Cx (&2 * Re z / R pow 2) [sufficient4] by REWRITE_TAC [COMPLEX_ADD_CNJ; COMPLEX_NORM_MUL], sufficient5;
  cnj z / Cx R pow 2 + z / Cx R pow 2 = Cx (&2 * Re z / R pow 2) [sufficient3] by ASM_REWRITE_TAC [complex_div; GSYM COMPLEX_ADD_RDISTRIB], hyp, sufficient4;
  inv z + z / Cx R pow 2 = Cx (&2 * Re z / R pow 2) [sufficient2] by ASM_REWRITE_TAC [COMPLEX_INV_CNJ], hyp, sufficient3;
  inv z + z * inv (Cx R pow 2) = Cx (&2 * Re z / R pow 2) [sufficient] by REWRITE_TAC [GSYM complex_div], sufficient2;
qed by ASM_REWRITE_TAC [complex_div; COMPLEX_MUL_LID], hyp, sufficient;
|miz}));;

let BOUND_LEMMA_1 = Miz3_inline.prove
 (`!z R. norm(z) = R
         ==> norm(Cx(&1) / z + z / Cx(R) pow 2) = &2 * abs(Re z) / R pow 2`,
  ("@binding:100/pnt.ml:1332:4:BOUND_LEMMA_1:0", {miz|forall z R.
    norm z = R
    ==> norm (Cx (&1) / z + z / Cx R pow 2) = &2 * abs (Re z) / R pow 2
proof
  let z be real^2;
  let R be real;
  assume norm z = R [hyp];
  &2 * abs (Re z) / abs R pow 2 = &2 * abs (Re z) / R pow 2 [sufficient2] by ASM_MESON_TAC [NORM_ARITH `norm z = R ==> abs R = R`], hyp;
  abs (&2 * Re z / R pow 2) = &2 * abs (Re z) / R pow 2 [sufficient] by ASM_REWRITE_TAC [REAL_ABS_MUL; REAL_ABS_DIV; REAL_ABS_POW; REAL_ABS_NUM], hyp, sufficient2;
qed by ASM_SIMP_TAC [BOUND_LEMMA_0; COMPLEX_NORM_CX], hyp, sufficient;
|miz}));;

let BOUND_LEMMA_2 = Miz3_inline.prove
 (`!R x z. Re(z) = --x /\ abs(Im(z)) = R /\ &0 <= x /\ &0 < R
           ==> norm (Cx (&1) / z + z / Cx R pow 2) <= &2 * x / R pow 2`,
  ("@binding:100/pnt.ml:1339:4:BOUND_LEMMA_2:0", {miz|forall R x z.
    Re z = --x /\ abs (Im z) = R /\ &0 <= x /\ &0 < R
    ==> norm (Cx (&1) / z + z / Cx R pow 2) <= &2 * x / R pow 2
proof
  let R x be real;
  let z be real^2;
  assume Re z = --x /\ abs (Im z) = R /\ &0 <= x /\ &0 < R [hyp];
  &0 < x pow 2 + R pow 2 [fact]
  proof
    &0 <= x pow 2 /\ &0 < R pow 2 [sufficient19] by (ASM_SIMP_TAC [REAL_POW_LT] THEN REWRITE_TAC [REAL_POW_2; REAL_LE_SQUARE]), hyp;
  qed by MATCH_MP_TAC (REAL_ARITH `&0 <= x /\ &0 < y ==> &0 < x + y`), sufficient19;
  Im z pow 2 = R pow 2 [first] by ASM_MESON_TAC [REAL_POW2_ABS], hyp, fact;
  x pow 2 * (inv (x pow 2 + R pow 2) + inv (R pow 2)) pow 2 +
  R pow 2 * (inv (R pow 2) - inv (x pow 2 + R pow 2)) pow 2 <=
  (&2 * x / R pow 2) pow 2 [second]
  proof
    &0 <= &3 * R pow 2 * x pow 2 [first2]
    proof
      &0 <= &3 [branch] by ASM_SIMP_TAC [REAL_POS; REAL_POW_LE; REAL_LT_IMP_LE];
      &0 <= R pow 2 [branch2] by ASM_SIMP_TAC [REAL_POS; REAL_POW_LE; REAL_LT_IMP_LE], hyp;
      &0 <= x pow 2 [branch3] by ASM_SIMP_TAC [REAL_POS; REAL_POW_LE; REAL_LT_IMP_LE], hyp;
    qed by REPEAT (then_ (MATCH_MP_TAC REAL_LE_MUL) CONJ_TAC), hyp, fact, branch, branch2, branch3;
    &0 <= &3 * x pow 4 [second2]
    proof
      &0 <= &3 [first3] by ASM_SIMP_TAC [REAL_POS; REAL_POW_LE; REAL_LT_IMP_LE];
      &0 <= x pow 4 [second3] by ASM_SIMP_TAC [REAL_POS; REAL_POW_LE; REAL_LT_IMP_LE], hyp;
    qed by REPEAT (then_ (MATCH_MP_TAC REAL_LE_MUL) CONJ_TAC), hyp, fact, first3, second3;
    &0 <= &3 * R pow 2 * x pow 2 + &3 * x pow 4 [sufficient18] by REPEAT (then_ (MATCH_MP_TAC REAL_LE_ADD) CONJ_TAC), hyp, fact, first2, second2;
    &0 <=
    &4 * (x pow 2 + R pow 2) pow 2 -
    (x pow 4 + &5 * R pow 2 * x pow 2 + &4 * R pow 4) [sufficient17] by CONV_TAC (RAND_CONV REAL_POLY_CONV), hyp, fact, sufficient18;
    x pow 4 + &5 * R pow 2 * x pow 2 + &4 * R pow 4 <=
    &4 * (x pow 2 + R pow 2) pow 2 [sufficient16] by ONCE_REWRITE_TAC [GSYM REAL_SUB_LE], sufficient17;
    (x pow 4 + &5 * R pow 2 * x pow 2 + &4 * R pow 4) /
    (x pow 2 + R pow 2) pow 2 <=
    &4 [sufficient15] by ASM_SIMP_TAC [REAL_LE_LDIV_EQ; REAL_POW_LT], hyp, fact, sufficient16;
    (x pow 4 + &5 * R pow 2 * x pow 2 + &4 * R pow 4) /
    (x pow 2 + R pow 2) pow 2 <=
    &4 /\
    &0 <= x pow 2 / R pow 4 [sufficient14] by ASM_SIMP_TAC [REAL_LE_DIV; REAL_POW_LE; REAL_LT_IMP_LE], hyp, fact, sufficient15;
    (x pow 4 + &5 * R pow 2 * x pow 2 + &4 * R pow 4) /
    (x pow 2 + R pow 2) pow 2 *
    x pow 2 / R pow 4 <=
    &4 * x pow 2 / R pow 4 [sufficient13] by MATCH_MP_TAC REAL_LE_RMUL, sufficient14;
    (x pow 4 + &5 * R pow 2 * x pow 2 + &4 * R pow 4) /
    (x pow 2 + R pow 2) pow 2 *
    x pow 2 / R pow 4 <=
    (&2 * x / R pow 2) pow 2 [sufficient12] by ASM_SIMP_TAC
      [REAL_POW_LT;
      REAL_FIELD
        `&0 < R pow 2 ==> (&2 * x / R pow 2) pow 2 = &4 * x pow 2 / R pow 4`], hyp, fact, sufficient13;
  qed by ASM_SIMP_TAC
    [REAL_POW_LT;
    REAL_FIELD
      `&0 < R pow 2 /\ &0 < x pow 2 + R pow 2
      ==> x pow 2 * (inv (x pow 2 + R pow 2) + inv (R pow 2)) pow 2 +
          R pow 2 * (inv (R pow 2) - inv (x pow 2 + R pow 2)) pow 2 =
          (x pow 4 + &5 * R pow 2 * x pow 2 + &4 * R pow 4) /
          (x pow 2 + R pow 2) pow 2 *
          (x pow 2 / R pow 4)`], hyp, fact, sufficient12;
  x pow 2 * (inv (x pow 2 + Im z pow 2) + inv (R pow 2)) pow 2 +
  Im z pow 2 * (inv (R pow 2) - inv (x pow 2 + Im z pow 2)) pow 2 <=
  (&2 * x / R pow 2) pow 2 [sufficient11] by SUBGOAL_THEN `Im z pow 2 = R pow 2` SUBST1_TAC, hyp, fact, first, second;
  (--x * inv (x pow 2 + Im z pow 2) + Re z * inv (R pow 2)) pow 2 +
  (--Im z * inv (x pow 2 + Im z pow 2) + Im z * inv (R pow 2)) pow 2 <=
  (&2 * x / R pow 2) pow 2 [sufficient10] by ASM_REWRITE_TAC
    [REAL_RING `(--x:real) pow 2 = x pow 2`;
    REAL_RING
      `(--x * a + --x * b:real) pow 2 = x pow 2 * (a + b) pow 2`;
    REAL_RING
      `(--R * a + R * b:real) pow 2 = R pow 2 * (b - a) pow 2`], hyp, sufficient11;
  Re
  (complex (--x,--Im z) * Cx (inv (x pow 2 + Im z pow 2)) +
   z * Cx (inv (R pow 2))) pow
  2 +
  Im
  (complex (--x,--Im z) * Cx (inv (x pow 2 + Im z pow 2)) +
   z * Cx (inv (R pow 2))) pow
  2 <=
  (&2 * x / R pow 2) pow 2 [sufficient9] by REWRITE_TAC
    [complex_mul;
    complex_add;
    RE;
    IM;
    RE_CX;
    IM_CX;
    REAL_MUL_RZERO;
    REAL_SUB_RZERO;
    REAL_ADD_LID], sufficient10;
  Re
  (complex (--x,--Im z) / Cx (x pow 2 + Im z pow 2) +
   z * inv (Cx (R pow 2))) pow
  2 +
  Im
  (complex (--x,--Im z) / Cx (x pow 2 + Im z pow 2) +
   z * inv (Cx (R pow 2))) pow
  2 <=
  (&2 * x / R pow 2) pow 2 [sufficient8] by REWRITE_TAC [GSYM CX_INV; complex_div], sufficient9;
  Re
  (complex (--x,--Im z) / Cx (Re z pow 2 + Im z pow 2) +
   z * inv (Cx (R pow 2))) pow
  2 +
  Im
  (complex (--x,--Im z) / Cx (Re z pow 2 + Im z pow 2) +
   z * inv (Cx (R pow 2))) pow
  2 <=
  (&2 * x / R pow 2) pow 2 [sufficient7] by ASM_REWRITE_TAC [REAL_RING `(--x:real) pow 2 = x pow 2`], hyp, sufficient8;
  Re (complex (--x,--Im z) / Cx (norm z) pow 2 + z * inv (Cx R pow 2)) pow
  2 +
  Im (complex (--x,--Im z) / Cx (norm z) pow 2 + z * inv (Cx R pow 2)) pow
  2 <=
  (&2 * x / R pow 2) pow 2 [sufficient6] by REWRITE_TAC [GSYM CX_POW; COMPLEX_SQNORM; RE; IM], sufficient7;
  Re (Cx (&1) * cnj z / Cx (norm z) pow 2 + z * inv (Cx R pow 2)) pow 2 +
  Im (Cx (&1) * cnj z / Cx (norm z) pow 2 + z * inv (Cx R pow 2)) pow 2 <=
  (&2 * x / R pow 2) pow 2 [sufficient5] by ASM_SIMP_TAC [cnj; RE; IM; COMPLEX_MUL_LID; REAL_LE_MUL; REAL_POS], hyp, sufficient6;
  Re (Cx (&1) * inv z + z * inv (Cx R pow 2)) pow 2 +
  Im (Cx (&1) * inv z + z * inv (Cx R pow 2)) pow 2 <=
  (&2 * x / R pow 2) pow 2 [sufficient4] by SUBST1_TAC (SPEC `z:complex` COMPLEX_INV_CNJ), hyp, sufficient5;
  Re (Cx (&1) / z + z / Cx R pow 2) pow 2 +
  Im (Cx (&1) / z + z / Cx R pow 2) pow 2 <=
  (&2 * x / R pow 2) pow 2 [sufficient3] by REWRITE_TAC [complex_div], sufficient4;
  &0 <= x / R pow 2 /\
  Re (Cx (&1) / z + z / Cx R pow 2) pow 2 +
  Im (Cx (&1) / z + z / Cx R pow 2) pow 2 <=
  (&2 * x / R pow 2) pow 2 [sufficient2] by ASM_SIMP_TAC [REAL_POS; REAL_LE_DIV; REAL_LT_IMP_LE; REAL_POW_LT], hyp, sufficient3;
  &0 <= &2 * x / R pow 2 /\
  Re (Cx (&1) / z + z / Cx R pow 2) pow 2 +
  Im (Cx (&1) / z + z / Cx R pow 2) pow 2 <=
  (&2 * x / R pow 2) pow 2 [sufficient] by REWRITE_TAC [REAL_ARITH `&0 <= &2 * x <=> &0 <= x`], sufficient2;
qed by REWRITE_TAC [NORM_LE_SQUARE; COMPLEX_SQNORM; DOT_SQUARE_NORM], sufficient;
|miz}));;

let BOUND_LEMMA_3 = Miz3_inline.prove
 (`!a n. (!m. 1 <= m ==> norm(a(m)) <= &1) /\
         1 <= n /\ &1 <= Re w /\ &0 < Re z
         ==> norm(vsum(1..n) (\n. a(n) / Cx(&n) cpow (w - z)))
                  <= exp(Re(z) * log(&n)) * (&1 / &n + &1 / Re(z))`,
  ("@binding:100/pnt.ml:1381:4:BOUND_LEMMA_3:0", {miz|parameter w z be real^2;
!a n. ((forall m. 1 <= m ==> norm (a m) <= &1) /\
1 <= n /\
&1 <= Re w /\
&0 < Re z
==> norm (vsum (1..n) (\n. a n / Cx (&n) cpow (w - z))) <=
    exp (Re z * log (&n)) * (&1 / &n + &1 / Re z))
proof
  let a be num->real^2;
  let n be num;
  assume (forall m. 1 <= m ==> norm (a m) <= &1) /\
  1 <= n /\
  &1 <= Re w /\
  &0 < Re z [hyp];
  forall m. 1 <= m ==> norm (a m) <= &1 [part] by MESON_TAC, hyp;
  1 <= n [part2] by MESON_TAC, hyp;
  &1 <= Re w [part3] by MESON_TAC, hyp;
  &0 < Re z [part4] by MESON_TAC, hyp;
  exists y.
      norm (vsum (1..n) (\n. a n / Cx (&n) cpow (w - z))) <= y /\
      y <= exp (Re z * log (&n)) * (&1 / &n + &1 / Re z) [sufficient]
  proof
    take sum (1..n) (\n. exp ((Re z - &1) * log (&n)));
    thus norm (vsum (1..n) (\n. a n / Cx (&n) cpow (w - z))) <=
    sum (1..n) (\n. exp ((Re z - &1) * log (&n)))
    proof
      now [sufficient13]
        let m be num;
        thus 1 <= m /\ m <= n
        ==> norm (a m / Cx (&m) cpow (w - z)) <= exp ((Re z - &1) * log (&m))
        proof
          assume 1 <= m /\ m <= n [hyp4];
          1 <= m [part5] by MESON_TAC, hyp4;
          m <= n [part6] by MESON_TAC, hyp4;
          &1 <= Re w ==> Re z - Re w <= Re z - &1 [sufficient23] by REAL_ARITH_TAC, part, part2, part4, part5, part6;
          Re z - Re w <= Re z - &1 [sufficient22] by MATCH_MP_TAC, sufficient23, part3;
          Re (z - w) <= Re z - &1 [sufficient21] by REWRITE_TAC [RE_SUB], sufficient22;
          --Re (w - z) <= Re z - &1 /\ &0 <= log (&m) [sufficient20] by ASM_SIMP_TAC [LOG_POS; REAL_OF_NUM_LE; GSYM RE_NEG; COMPLEX_NEG_SUB], part, part2, part3, part4, part5, part6, sufficient21;
          --Re (w - z) * log (&m) <= (Re z - &1) * log (&m) [sufficient19] by MATCH_MP_TAC REAL_LE_RMUL, sufficient20;
          --(Re (w - z) * log (&m)) <= (Re z - &1) * log (&m) [sufficient18] by REWRITE_TAC [GSYM REAL_MUL_LNEG], sufficient19;
          &0 <= norm (a m) /\
          norm (a m) <= &1 /\
          &0 <= exp (--(Re (w - z) * log (&m))) /\
          exp (--(Re (w - z) * log (&m))) <= exp ((Re z - &1) * log (&m)) [sufficient17] by ASM_SIMP_TAC [NORM_POS_LE; REAL_EXP_POS_LE; REAL_EXP_MONO_LE], part, part2, part3, part4, part5, part6, sufficient18;
          norm (a m) * exp (--(Re (w - z) * log (&m))) <=
          &1 * exp ((Re z - &1) * log (&m)) [sufficient16] by MATCH_MP_TAC REAL_LE_MUL2, sufficient17;
          norm (a m) * exp (--(Re (w - z) * log (&m))) <=
          exp ((Re z - &1) * log (&m)) [sufficient15] by GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID], part, part2, part3, part4, part5, part6, sufficient16;
          norm (a m) / exp (Re (w - z) * log (&m)) <=
          exp ((Re z - &1) * log (&m)) [sufficient14] by REWRITE_TAC [real_div; GSYM REAL_EXP_NEG], sufficient15;
        qed by ASM_SIMP_TAC
          [COMPLEX_NORM_DIV;
          NORM_CPOW_REAL;
          REAL_CX;
          RE_CX;
          REAL_OF_NUM_LT;
          ARITH_RULE `0 < k <=> 1 <= k`], part, part2, part3, part4, part5, part6, sufficient14;
      end;
      forall x.
          1 <= x /\ x <= n
          ==> norm (a x / Cx (&x) cpow (w - z)) <=
              exp ((Re z - &1) * log (&x)) [sufficient12] by X_GEN_TAC `m:num`, part, part2, part3, part4, sufficient13;
      FINITE (1..n) /\
      (forall x.
           x IN 1..n
           ==> norm ((\n. a n / Cx (&n) cpow (w - z)) x) <=
               (\n. exp ((Re z - &1) * log (&n))) x) [sufficient11] by REWRITE_TAC [FINITE_NUMSEG; IN_NUMSEG], sufficient12;
    qed by MATCH_MP_TAC VSUM_NORM_LE, sufficient11;
    thus sum (1..n) (\n. exp ((Re z - &1) * log (&n))) <=
    exp (Re z * log (&n)) * (&1 / &n + &1 / Re z)
    proof
      set x = Re z [definition];
      Re z = x [fold] by SYM, definition;
      &0 < x [given] by SUBS, fold, part4;
      now [first]
        assume x <= &1 [hyp2];
        thus sum (1..n) (\n. exp ((x - &1) * log (&n))) <=
        exp (x * log (&n)) * (&1 / &n + &1 / x)
        proof
          exists y.
              sum (1..n) (\n. exp ((x - &1) * log (&n))) <= y /\
              y <= exp (x * log (&n)) * (&1 / &n + &1 / x) [sufficient2]
          proof
            take exp (x * log (&n)) / x;
            &0 <= exp (x * log (&n)) * inv (&n) [sufficient5] by ASM_SIMP_TAC [REAL_LE_MUL; REAL_EXP_POS_LE; REAL_LE_INV_EQ; REAL_POS];
            exp (x * log (&n)) * inv x <=
            exp (x * log (&n)) * inv (&n) + exp (x * log (&n)) * inv x [sufficient4] by REWRITE_TAC [REAL_ARITH `x <= a + x <=> &0 <= a`], sufficient5;
            exp (x * log (&n)) / x <= exp (x * log (&n)) * (&1 / &n + &1 / x) [sufficient3] by REWRITE_TAC [real_div; REAL_MUL_LID; REAL_ADD_LDISTRIB], sufficient4;
          qed by exec_tactic "let lemma1' =\n  prove\n    ((parse_term\n        \"!n x.\\n          &0 < x /\\\\ x <= &1\\n          ==> sum(1..n) (\\\\n. exp((x - &1) * log(&n))) <=\\n                  exp(x * log(&n)) / x\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (thenl_\n                     (then_\n                        (then_\n                           (then_\n                              (then_\n                                 (thenl_\n                                    (then_\n                                       (then_\n                                          (then_\n                                             (thenl_\n                                                (then_\n                                                   (then_\n                                                      (then_\n                                                         (thenl_\n                                                            (then_\n                                                               (REPEAT\n                                                                  STRIP_TAC)\n                                                               (DISJ_CASES_TAC\n                                                                  (ARITH_RULE\n                                                                    (parse_term\n                                                                    \"n = 0 \\\\/ 1 <= n\"))))\n                                                            [then_\n                                                               (ASM_REWRITE_TAC\n                                                                  [NUMSEG_CLAUSES;\n                                                                  ARITH;\n                                                                  SUM_CLAUSES])\n                                                               (ASM_SIMP_TAC\n                                                                  [REAL_LE_DIV;\n                                                                  REAL_EXP_POS_LE;\n                                                                  REAL_LT_IMP_LE]);\n                                                            ALL_TAC])\n                                                         (ASM_SIMP_TAC\n                                                            [SUM_CLAUSES_LEFT]))\n                                                      (REWRITE_TAC\n                                                         [LOG_1;\n                                                         REAL_MUL_RZERO;\n                                                         REAL_EXP_0;\n                                                         ARITH]))\n                                                   (ASM_CASES_TAC\n                                                      (parse_term \"2 <= n\")))\n                                                [ALL_TAC;\n                                                then_\n                                                  (thenl_\n                                                     (then_\n                                                        (then_\n                                                           (then_\n                                                              (FIRST_ASSUM\n                                                                 ((o) MP_TAC\n                                                                    (\n                                                                    GEN_REWRITE_RULE\n                                                                    I\n                                                                    [NOT_LE])))\n                                                              (SIMP_TAC\n                                                                 [GSYM\n                                                                    NUMSEG_EMPTY;\n                                                                 SUM_CLAUSES]))\n                                                           (DISCH_THEN\n                                                              (K ALL_TAC)))\n                                                        (SUBGOAL_THEN\n                                                           (parse_term\n                                                              \"n = 1\")\n                                                           SUBST1_TAC))\n                                                     [ASM_ARITH_TAC; ALL_TAC])\n                                                  (ASM_SIMP_TAC\n                                                     [LOG_1;\n                                                     REAL_MUL_RZERO;\n                                                     REAL_EXP_0;\n                                                     real_div;\n                                                     REAL_MUL_LID;\n                                                     REAL_ADD_RID;\n                                                     REAL_INV_1_LE])])\n                                             (MP_TAC\n                                                (ISPECL\n                                                   [parse_term\n                                                      \"\\\\n. n cpow (Cx(x) - Cx(&1))\";\n                                                   parse_term\n                                                     \"\\\\n. n cpow (Cx(x)) / (Cx(x))\";\n                                                   parse_term \"2\";\n                                                   parse_term \"n:num\"]\n                                                   SUM_INTEGRAL_UBOUND_DECREASING)))\n                                          (ASM_REWRITE_TAC [])) ANTS_TAC)\n                                    [then_\n                                       (thenl_\n                                          (then_\n                                             (then_\n                                                (then_\n                                                   (then_\n                                                      (then_\n                                                         (thenl_\n                                                            (then_\n                                                               (then_\n                                                                  (then_\n                                                                    (thenl_\n                                                                    (then_\n                                                                    (CONV_TAC\n                                                                    REAL_RAT_REDUCE_CONV)\n                                                                    CONJ_TAC)\n                                                                    [\n                                                                    thenl_\n                                                                    (then_\n                                                                    (thenl_\n                                                                    (then_\n                                                                    (then_\n                                                                    (then_\n                                                                    (X_GEN_TAC\n                                                                    (parse_term\n                                                                    \"u:complex\"))\n                                                                    STRIP_TAC)\n                                                                    COMPLEX_DIFF_TAC)\n                                                                    CONJ_TAC)\n                                                                    [\n                                                                    then_\n                                                                    (then_\n                                                                    (then_\n                                                                    (then_\n                                                                    (thenl_\n                                                                    (SUBGOAL_THEN\n                                                                    (parse_term\n                                                                    \"?y. u = Cx y\")\n                                                                    (CHOOSE_THEN\n                                                                    SUBST_ALL_TAC))\n                                                                    [\n                                                                    ASM_MESON_TAC\n                                                                    [REAL_SEGMENT;\n                                                                    REAL_CX;\n                                                                    REAL];\n                                                                    ALL_TAC])\n                                                                    (FIRST_X_ASSUM\n                                                                    ((o)\n                                                                    MP_TAC\n                                                                    (GEN_REWRITE_RULE\n                                                                    I\n                                                                    [IN_SEGMENT_CX]))))\n                                                                    (REWRITE_TAC\n                                                                    [RE_CX]))\n                                                                    (REPEAT\n                                                                    (FIRST_X_ASSUM\n                                                                    ((o)\n                                                                    MP_TAC\n                                                                    (GEN_REWRITE_RULE\n                                                                    I\n                                                                    [\n                                                                    GSYM\n                                                                    REAL_OF_NUM_LE])))))\n                                                                    REAL_ARITH_TAC;\n                                                                    ALL_TAC])\n                                                                    (SUBGOAL_THEN\n                                                                    (parse_term\n                                                                    \"~(Cx x = Cx(&0))\")\n                                                                    MP_TAC))\n                                                                    [\n                                                                    then_\n                                                                    (then_\n                                                                    (REWRITE_TAC\n                                                                    [CX_INJ])\n                                                                    (UNDISCH_TAC\n                                                                    (parse_term\n                                                                    \"&0 < x\")))\n                                                                    REAL_ARITH_TAC;\n                                                                    CONV_TAC\n                                                                    COMPLEX_FIELD];\n                                                                    ALL_TAC])\n                                                                    (MAP_EVERY\n                                                                    X_GEN_TAC\n                                                                    [\n                                                                    parse_term\n                                                                    \"a:real\";\n                                                                    parse_term\n                                                                    \"b:real\"]))\n                                                                  STRIP_TAC)\n                                                               (SUBGOAL_THEN\n                                                                  (parse_term\n                                                                    \"&1 <= b\")\n                                                                  ASSUME_TAC))\n                                                            [ASM_REAL_ARITH_TAC;\n                                                            ALL_TAC])\n                                                         (ASM_SIMP_TAC\n                                                            [GSYM CX_SUB;\n                                                            CPOW_REAL_REAL;\n                                                            REAL_CX;\n                                                            RE_CX;\n                                                            REAL_ARITH\n                                                              (parse_term\n                                                                 \"&1 <= x ==> &0 < x\")]))\n                                                      (REWRITE_TAC\n                                                         [REAL_EXP_MONO_LE]))\n                                                   (MATCH_MP_TAC\n                                                      (REAL_ARITH\n                                                         (parse_term\n                                                            \"(&1 - x) * a <= (&1 - x) * b ==> (x - &1) * b <= (x - &1) * a\"))))\n                                                (MATCH_MP_TAC REAL_LE_LMUL))\n                                             CONJ_TAC)\n                                          [ALL_TAC;\n                                          MATCH_MP_TAC LOG_MONO_LE_IMP])\n                                       ASM_REAL_ARITH_TAC;\n                                    ALL_TAC])\n                                 (MATCH_MP_TAC\n                                    (REAL_ARITH\n                                       (parse_term\n                                          \"x = y /\\\\ &1 + u <= v ==> x <= u ==> &1 + y <= v\"))))\n                              (CONV_TAC REAL_RAT_REDUCE_CONV))\n                           (REWRITE_TAC [CPOW_1])) CONJ_TAC)\n                     [then_ (MATCH_MP_TAC SUM_EQ_NUMSEG)\n                        (REWRITE_TAC [GSYM CX_SUB]);\n                     ALL_TAC])\n                  (ASM_SIMP_TAC\n                     [CPOW_REAL_REAL;\n                     REAL_CX;\n                     RE_CX;\n                     REAL_OF_NUM_LT;\n                     ARITH_RULE (parse_term \"2 <= i ==> 0 < i\")]))\n               (REWRITE_TAC [GSYM CX_DIV; GSYM CX_SUB; RE_CX]))\n            (MATCH_MP_TAC\n               (REAL_ARITH (parse_term \"&1 <= x ==> &1 + a - x <= a\"))))\n         (ASM_SIMP_TAC [REAL_INV_1_LE; real_div; REAL_MUL_LID]))) in\nASM_SIMP_TAC [lemma1']", part, part2, part3, given, fold, hyp2, sufficient3;
        qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient2;
      end;
      now [second]
        assume &1 <= x [hyp3];
        thus sum (1..n) (\n. exp ((x - &1) * log (&n))) <=
        exp (x * log (&n)) * (&1 / &n + &1 / x)
        proof
          exp ((x - &1) * log (&n)) <= exp (x * log (&n)) * &1 / &n /\
          sum (1..n - 1) (\n. exp ((x - &1) * log (&n))) <=
          exp (x * log (&n)) * &1 / x [sufficient7]
          proof
            thus exp ((x - &1) * log (&n)) <= exp (x * log (&n)) * &1 / &n
            proof
              exp (x * log (&n)) / exp (log (&n)) <= exp (x * log (&n)) * &1 / &n [sufficient10] by ASM_SIMP_TAC
                [real_div;
                REAL_MUL_LID;
                EXP_LOG;
                REAL_OF_NUM_LT;
                ARITH_RULE `0 < n <=> 1 <= n`;
                REAL_LE_REFL], part, part2, part3, given, fold, hyp3;
            qed by REWRITE_TAC [REAL_SUB_RDISTRIB; REAL_EXP_SUB; REAL_MUL_LID], sufficient10;
            thus sum (1..n - 1) (\n. exp ((x - &1) * log (&n))) <=
            exp (x * log (&n)) * &1 / x
            proof
              exists y.
                  sum (1..n - 1) (\n. exp ((x - &1) * log (&n))) <= y /\
                  y <= exp (x * log (&n)) * &1 / x [sufficient8]
              proof
                take exp (x * log (&(n - 1) + &1)) / x;
                thus sum (1..n - 1) (\n. exp ((x - &1) * log (&n))) <=
                exp (x * log (&(n - 1) + &1)) / x by exec_tactic "let lemma1 =\n  prove\n    ((parse_term\n        \"!n x.\\n          &1 <= x\\n          ==> sum(1..n) (\\\\n. exp((x - &1) * log(&n))) <=\\n                  exp(x * log(&n + &1)) / x\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (then_\n                           (thenl_\n                              (then_\n                                 (then_\n                                    (thenl_\n                                       (then_\n                                          (then_\n                                             (then_\n                                                (thenl_\n                                                   (then_ (REPEAT STRIP_TAC)\n                                                      (DISJ_CASES_TAC\n                                                         (ARITH_RULE\n                                                            (parse_term\n                                                               \"n = 0 \\\\/ 1 <= n\"))))\n                                                   [then_\n                                                      (then_\n                                                         (then_\n                                                            (then_\n                                                               (ASM_REWRITE_TAC\n                                                                  [NUMSEG_CLAUSES;\n                                                                  ARITH;\n                                                                  SUM_CLAUSES])\n                                                               (MATCH_MP_TAC\n                                                                  REAL_LE_DIV))\n                                                            (REWRITE_TAC\n                                                               [REAL_EXP_POS_LE]))\n                                                         (UNDISCH_TAC\n                                                            (parse_term\n                                                               \"&1 <= x\")))\n                                                      REAL_ARITH_TAC;\n                                                   ALL_TAC])\n                                                (MP_TAC\n                                                   (ISPECL\n                                                      [parse_term\n                                                         \"\\\\n. n cpow (Cx(x) - Cx(&1))\";\n                                                      parse_term\n                                                        \"\\\\n. n cpow (Cx(x)) / (Cx(x))\";\n                                                      parse_term \"1\";\n                                                      parse_term \"n:num\"]\n                                                      SUM_INTEGRAL_UBOUND_INCREASING)))\n                                             (ASM_REWRITE_TAC [])) ANTS_TAC)\n                                       [then_\n                                          (thenl_\n                                             (then_\n                                                (then_\n                                                   (then_\n                                                      (then_\n                                                         (thenl_\n                                                            (then_\n                                                               (then_\n                                                                  (then_\n                                                                    (thenl_\n                                                                    CONJ_TAC\n                                                                    [\n                                                                    thenl_\n                                                                    (then_\n                                                                    (thenl_\n                                                                    (then_\n                                                                    (then_\n                                                                    (then_\n                                                                    (X_GEN_TAC\n                                                                    (parse_term\n                                                                    \"u:complex\"))\n                                                                    STRIP_TAC)\n                                                                    COMPLEX_DIFF_TAC)\n                                                                    CONJ_TAC)\n                                                                    [\n                                                                    then_\n                                                                    (then_\n                                                                    (then_\n                                                                    (thenl_\n                                                                    (SUBGOAL_THEN\n                                                                    (parse_term\n                                                                    \"?y. u = Cx y\")\n                                                                    (CHOOSE_THEN\n                                                                    SUBST_ALL_TAC))\n                                                                    [\n                                                                    ASM_MESON_TAC\n                                                                    [REAL_SEGMENT;\n                                                                    REAL_CX;\n                                                                    REAL];\n                                                                    ALL_TAC])\n                                                                    (FIRST_X_ASSUM\n                                                                    ((o)\n                                                                    MP_TAC\n                                                                    (GEN_REWRITE_RULE\n                                                                    I\n                                                                    [IN_SEGMENT_CX]))))\n                                                                    (REWRITE_TAC\n                                                                    [RE_CX]))\n                                                                    REAL_ARITH_TAC;\n                                                                    ALL_TAC])\n                                                                    (SUBGOAL_THEN\n                                                                    (parse_term\n                                                                    \"~(Cx x = Cx(&0))\")\n                                                                    MP_TAC))\n                                                                    [\n                                                                    then_\n                                                                    (then_\n                                                                    (REWRITE_TAC\n                                                                    [CX_INJ])\n                                                                    (UNDISCH_TAC\n                                                                    (parse_term\n                                                                    \"&1 <= x\")))\n                                                                    REAL_ARITH_TAC;\n                                                                    CONV_TAC\n                                                                    COMPLEX_FIELD];\n                                                                    ALL_TAC])\n                                                                    (MAP_EVERY\n                                                                    X_GEN_TAC\n                                                                    [\n                                                                    parse_term\n                                                                    \"a:real\";\n                                                                    parse_term\n                                                                    \"b:real\"]))\n                                                                  STRIP_TAC)\n                                                               (SUBGOAL_THEN\n                                                                  (parse_term\n                                                                    \"&1 <= b\")\n                                                                  ASSUME_TAC))\n                                                            [ASM_REAL_ARITH_TAC;\n                                                            ALL_TAC])\n                                                         (ASM_SIMP_TAC\n                                                            [GSYM CX_SUB;\n                                                            CPOW_REAL_REAL;\n                                                            REAL_CX;\n                                                            RE_CX;\n                                                            REAL_ARITH\n                                                              (parse_term\n                                                                 \"&1 <= x ==> &0 < x\")]))\n                                                      (REWRITE_TAC\n                                                         [REAL_EXP_MONO_LE]))\n                                                   (MATCH_MP_TAC REAL_LE_LMUL))\n                                                CONJ_TAC)\n                                             [ALL_TAC;\n                                             MATCH_MP_TAC LOG_MONO_LE_IMP])\n                                          ASM_REAL_ARITH_TAC;\n                                       ALL_TAC])\n                                    (MATCH_MP_TAC\n                                       (REAL_ARITH\n                                          (parse_term\n                                             \"x = y /\\\\ u <= v ==> x <= u ==> y <= v\"))))\n                                 CONJ_TAC)\n                              [then_ (MATCH_MP_TAC SUM_EQ_NUMSEG)\n                                 (REWRITE_TAC [GSYM CX_SUB]);\n                              ALL_TAC])\n                           (ASM_SIMP_TAC\n                              [CPOW_REAL_REAL;\n                              REAL_CX;\n                              RE_CX;\n                              REAL_OF_NUM_LT;\n                              ARITH_RULE (parse_term \"0 < n <=> 1 <= n\");\n                              REAL_ARITH (parse_term \"&0 < &n + &1\")]))\n                        (REWRITE_TAC [CPOW_1]))\n                     (REWRITE_TAC [GSYM CX_DIV; GSYM CX_SUB; RE_CX]))\n                  (MATCH_MP_TAC\n                     (REAL_ARITH (parse_term \"&0 <= y ==> x - y <= x\"))))\n               (REWRITE_TAC [real_div; REAL_MUL_LID; REAL_LE_INV_EQ]))\n            (UNDISCH_TAC (parse_term \"&1 <= x\"))) REAL_ARITH_TAC)) in\nASM_SIMP_TAC [lemma1]", part, part2, part3, given, fold, hyp3;
                thus exp (x * log (&(n - 1) + &1)) / x <= exp (x * log (&n)) * &1 / x
                proof
                  exp (x * log (&(n - 1 + 1))) / x <= exp (x * log (&n)) * &1 / x [sufficient9] by (ASM_SIMP_TAC [ARITH_RULE `1 <= n ==> n - 1 + 1 = n`] THEN REWRITE_TAC [REAL_LE_REFL; real_div; REAL_MUL_LID]), part, part2, part3, given, fold, hyp3;
                qed by REWRITE_TAC [REAL_OF_NUM_ADD], sufficient9;
              end;
            qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient8;
          end;
          sum (1..n - 1) (\n. exp ((x - &1) * log (&n))) +
          exp ((x - &1) * log (&n)) <=
          exp (x * log (&n)) * (&1 / &n + &1 / x) [sufficient6] by MATCH_MP_TAC
            (REAL_ARITH
               `b <= x * a /\ c <= x * d ==> c + b <= x * (a + d)`), sufficient7;
        qed by ASM_SIMP_TAC [SUM_CLAUSES_RIGHT; LE_1], part, part2, part3, given, fold, hyp3, sufficient6;
      end;
      sum (1..n) (\n. exp ((x - &1) * log (&n))) <=
      exp (x * log (&n)) * (&1 / &n + &1 / x) [result] by DISJ_CASES_TAC (ARITH_RULE `x <= &1 \/ &1 <= x`), part, part2, part3, given, fold, first, second;
    qed by SUBS, definition, result;
  end;
qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient;
|miz}));;

let BOUND_LEMMA_4 = Miz3_inline.prove
 (`!a n m. (!m. 1 <= m ==> norm(a(m)) <= &1) /\
           1 <= n /\ &1 <= Re w /\ &0 < Re z
           ==> norm(vsum(n+1..m) (\n. a(n) / Cx(&n) cpow (w + z)))
                    <= &1 / (Re z * exp(Re z * log(&n)))`,
  ("@binding:100/pnt.ml:1542:4:BOUND_LEMMA_4:0", {miz|parameter w z be real^2;
!a n m.
    (!m. 1 <= m ==> real_le (vector_norm (a m)) (real_of_num 1)) /\
    1 <= n /\
    real_le (real_of_num 1) (Re w) /\
    real_lt (real_of_num 0) (Re z)
    ==> real_le
        (vector_norm
        (vsum (n + 1..m)
        (\n.
             complex_div (a n) (Cx (real_of_num n) cpow vector_add w z))))
        (real_div (real_of_num 1)
        (real_mul (Re z) (exp (real_mul (Re z) (log (real_of_num n)))))) [1]
proof
  !m n a.
      real_lt (real_of_num 0) (Re z)
      ==> real_le (real_of_num 1) (Re w)
      ==> 1 <= n
      ==> (!m. 1 <= m ==> real_le (vector_norm (a m)) (real_of_num 1))
      ==> real_le
          (vector_norm
          (vsum (n + 1..m)
          (\n.
               complex_div (a n)
               (Cx (real_of_num n) cpow vector_add w z))))
          (real_div (real_of_num 1)
          (real_mul (Re z)
          (exp (real_mul (Re z) (log (real_of_num n)))))) [2]
  proof
    let m n be num;
    let a be num->real^2;
    assume real_lt (real_of_num 0) (Re z) [3];
    assume real_le (real_of_num 1) (Re w) [4];
    assume 1 <= n [5];
    assume !m. 1 <= m ==> real_le (vector_norm (a m)) (real_of_num 1) [6];
    !r.
    n + 1 <= r /\ r <= m
    ==> real_le
    (vector_norm
    (complex_div (a r) (Cx (real_of_num r) cpow vector_add w z)))
    (real_div (real_of_num 1)
    (exp
    (real_mul (real_add (Re z) (real_of_num 1)) (log (real_of_num r))))) [7]
    proof
      let r be num;
      r <= m
      ==> n + 1 <= r
      ==> real_le
          (vector_norm
          (complex_div (a r) (Cx (real_of_num r) cpow vector_add w z)))
          (real_div (real_of_num 1)
          (exp
          (real_mul (real_add (Re z) (real_of_num 1))
          (log (real_of_num r))))) [8]
      proof
        assume r <= m [9];
        assume n + 1 <= r [10];
        0 < r /\ 1 <= r [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),6,5,4,3,10,9;
        1 <= r
        ==> 0 < r
        ==> real_le
            (vector_norm
            (complex_div (a r)
            (Cx (real_of_num r) cpow vector_add w z)))
            (real_div (real_of_num 1)
            (exp
            (real_mul (real_add (Re z) (real_of_num 1))
            (log (real_of_num r))))) [12]
        proof
          assume 1 <= r [13];
          assume 0 < r [14];
          real_le (real_of_num 1) (Re w)
          ==> real_le (real_add (Re z) (real_of_num 1))
              (real_add (Re w) (Re z)) [15]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),6,5,3,10,9,14,13;
          real_le (real_add (Re z) (real_of_num 1))
          (real_add (Re w) (Re z)) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "&1 <= Re w")),6,5,4,3,10,9,14,13,15;
          real_le (real_neg (Re (vector_add w z)))
          (real_neg (real_add (Re z) (real_of_num 1))) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RE_ADD; REAL_LE_NEG2]),6,5,4,3,10,9,14,13,16;
          real_le (real_neg (Re (vector_add w z)))
          (real_neg (real_add (Re z) (real_of_num 1))) /\
          real_le (real_of_num 0) (log (real_of_num r)) [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [LOG_POS; REAL_OF_NUM_LE; RE_NEG; COMPLEX_NEG_SUB]),6,5,4,3,10,9,14,13,17;
          real_le
          (real_mul (real_neg (Re (vector_add w z)))
          (log (real_of_num r)))
          (real_mul (real_neg (real_add (Re z) (real_of_num 1)))
          (log (real_of_num r))) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_RMUL),6,5,4,3,10,9,14,13,18;
          real_le
          (real_neg
          (real_mul (Re (vector_add w z)) (log (real_of_num r))))
          (real_neg
          (real_mul (real_add (Re z) (real_of_num 1))
          (log (real_of_num r)))) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_MUL_LNEG]),6,5,4,3,10,9,14,13,19;
          real_le (real_of_num 0) (vector_norm (a r)) /\
          real_le (vector_norm (a r)) (real_of_num 1) /\
          real_le (real_of_num 0)
          (exp
          (real_neg
          (real_mul (Re (vector_add w z)) (log (real_of_num r))))) /\
          real_le
          (exp
          (real_neg
          (real_mul (Re (vector_add w z)) (log (real_of_num r)))))
          (exp
          (real_neg
          (real_mul (real_add (Re z) (real_of_num 1))
          (log (real_of_num r))))) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [NORM_POS_LE; REAL_EXP_POS_LE; REAL_EXP_MONO_LE]),6,5,4,3,10,9,14,13,20;
          real_le
          (real_mul (vector_norm (a r))
          (exp
          (real_neg
          (real_mul (Re (vector_add w z)) (log (real_of_num r))))))
          (real_mul (real_of_num 1)
          (exp
          (real_neg
          (real_mul (real_add (Re z) (real_of_num 1))
          (log (real_of_num r)))))) [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL2),6,5,4,3,10,9,14,13,21;
          real_le
          (real_div (vector_norm (a r))
          (exp (real_mul (Re (vector_add w z)) (log (real_of_num r)))))
          (real_div (real_of_num 1)
          (exp
          (real_mul (real_add (Re z) (real_of_num 1))
          (log (real_of_num r))))) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_div; GSYM REAL_EXP_NEG]),6,5,4,3,10,9,14,13,22;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [COMPLEX_NORM_DIV; NORM_CPOW_REAL; REAL_CX; RE_CX; REAL_OF_NUM_LT]),6,5,4,3,10,9,14,13,23;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "0 < r /\\ 1 <= r") STRIP_ASSUME_TAC),6,5,4,3,10,9,11,12;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,3,8;
    !x.
    n + 1 <= x /\ x <= m
    ==> real_le
    (vector_norm
    (complex_div (a x) (Cx (real_of_num x) cpow vector_add w z)))
    (real_div (real_of_num 1)
    (exp
    (real_mul (real_add (Re z) (real_of_num 1)) (log (real_of_num x))))) [24]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "r:num")),6,5,4,3,7;
    FINITE (n + 1..m) /\
    (!x.
    x IN n + 1..m
    ==> real_le
    (vector_norm
    ((\n. complex_div (a n) (Cx (real_of_num n) cpow vector_add w z)) x))
    ((\n.
         real_div (real_of_num 1)
         (exp
         (real_mul (real_add (Re z) (real_of_num 1))
         (log (real_of_num n)))))
    x)) [25]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [FINITE_NUMSEG; IN_NUMSEG])),6,5,4,3,24;
    real_le
    (vector_norm
    (vsum (n + 1..m)
    (\n. complex_div (a n) (Cx (real_of_num n) cpow vector_add w z))))
    (sum (n + 1..m)
    (\n.
    real_div (real_of_num 1)
    (exp (real_mul (real_add (Re z) (real_of_num 1)) (log (real_of_num n)))))) [26]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC VSUM_NORM_LE),6,5,4,3,25;
    !x.
    Re z = x
    ==> real_lt (real_of_num 0) x
    ==> real_le
    (sum (n + 1..m)
    (\n.
       real_div (real_of_num 1)
       (exp
       (real_mul (real_add x (real_of_num 1)) (log (real_of_num n))))))
    (real_div (real_of_num 1)
    (real_mul x (exp (real_mul x (log (real_of_num n)))))) [27]
    proof
      let x be real;
      assume Re z = x [28];
      assume real_lt (real_of_num 0) x [29];
      n + 1 <= m
      ==> real_le
          (sum (n + 1..m)
          (\n.
               real_div (real_of_num 1)
               (exp
               (real_mul (real_add x (real_of_num 1))
               (log (real_of_num n))))))
          (real_div (real_of_num 1)
          (real_mul x (exp (real_mul x (log (real_of_num n)))))) [30]
      proof
        assume n + 1 <= m [31];
        !u.
            u IN closed_segment [Cx (real_of_num n),Cx (real_of_num m)]
            ==> ((\n.
                      complex_div
                      (vector_neg (n cpow vector_neg (Cx x)))
                      (Cx x)) has_complex_derivative
                 u cpow
                 vector_neg (vector_add (Cx x) (Cx (real_of_num 1))))
                (at u) [32]
        proof
          let u be real^2;
          u IN closed_segment [Cx (real_of_num n),Cx (real_of_num m)]
          ==> ((\n.
                    complex_div (vector_neg (n cpow vector_neg (Cx x)))
                    (Cx x)) has_complex_derivative
               u cpow
               vector_neg (vector_add (Cx x) (Cx (real_of_num 1))))
              (at u) [33]
          proof
            assume (u IN
                   closed_segment
                   [Cx (real_of_num n),Cx (real_of_num m)]) [34];
            ?y. u = Cx y [35]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_SEGMENT; REAL_CX; REAL]),6,5,4,29,28,31,34;
            !y.
                Cx y IN
                closed_segment [Cx (real_of_num n),Cx (real_of_num m)]
                ==> Im (Cx y) = (real_of_num 0)
                ==> real_lt (real_of_num 0) (Re (Cx y)) [36]
            proof
              let y be real;
              assume (Cx y IN
                     closed_segment
                     [Cx (real_of_num n),Cx (real_of_num m)]) [37];
              real_le (real_of_num 1) (real_of_num n)
              ==> real_le (real_add (real_of_num n) (real_of_num 1))
                  (real_of_num m)
              ==> real_le (real_of_num n) y /\
                  real_le y (real_of_num m) \/
                  real_le (real_of_num m) y /\
                  real_le y (real_of_num n)
              ==> Im (Cx y) = (real_of_num 0)
              ==> real_lt (real_of_num 0) y [38]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REAL_ARITH_TAC),6,4,29,28;
              real_le (real_of_num 1) (real_of_num n)
              ==> real_le (real_of_num (n + 1)) (real_of_num m)
              ==> real_le (real_of_num n) y /\
                  real_le y (real_of_num m) \/
                  real_le (real_of_num m) y /\
                  real_le y (real_of_num n)
              ==> Im (Cx y) = (real_of_num 0)
              ==> real_lt (real_of_num 0) y [39]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_ADD]),6,4,29,28,38;
              real_le (real_of_num n) y /\ real_le y (real_of_num m) \/
              real_le (real_of_num m) y /\ real_le y (real_of_num n)
              ==> Im (Cx y) = (real_of_num 0)
              ==> real_lt (real_of_num 0) y [40]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [GSYM REAL_OF_NUM_LE])))),6,5,4,29,28,31,39;
              real_le (real_of_num n) y /\ real_le y (real_of_num m) \/
              real_le (real_of_num m) y /\ real_le y (real_of_num n)
              ==> Im (Cx y) = (real_of_num 0)
              ==> real_lt (real_of_num 0) (Re (Cx y)) [41]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [RE_CX]),6,5,4,29,28,31,40;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [IN_SEGMENT_CX]))),6,5,4,29,28,31,37,41;
            Im u = (real_of_num 0) ==> real_lt (real_of_num 0) (Re u) [42]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?y. u = Cx y") (CHOOSE_THEN SUBST_ALL_TAC)),6,5,4,29,28,31,34,35,36;
            real_lt (real_of_num 0) x ==> ~(x = (real_of_num 0)) [43]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),6,5,4,28,31,34;
            ~(x = (real_of_num 0)) [44]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "&0 < x")),6,5,4,29,28,31,34,43;
            ~(Cx x = Cx (real_of_num 0)) [45]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CX_INJ]),6,5,4,29,28,31,34,44;
            ~(Cx x = Cx (real_of_num 0))
            ==> complex_div
                (vector_neg
                (complex_mul (Cx (real_of_num 1))
                (complex_mul (vector_neg (Cx x))
                (u cpow
                 vector_neg (vector_add (Cx x) (Cx (real_of_num 1)))))))
                (Cx x) =
                u cpow
                vector_neg (vector_add (Cx x) (Cx (real_of_num 1))) [46]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (CONV_TAC COMPLEX_FIELD),6,5,4,29,28,31,34;
            complex_div
            (vector_neg
            (complex_mul (Cx (real_of_num 1))
            (complex_mul (vector_neg (Cx x))
            (u cpow
             vector_neg (vector_add (Cx x) (Cx (real_of_num 1)))))))
            (Cx x) =
            u cpow vector_neg (vector_add (Cx x) (Cx (real_of_num 1))) [47]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(Cx x = Cx(&0))") MP_TAC),6,5,4,29,28,31,34,45,46;
            complex_div
            (vector_neg
            (complex_mul (Cx (real_of_num 1))
            (complex_mul (vector_neg (Cx x))
            (u cpow
             vector_sub (vector_neg (Cx x)) (Cx (real_of_num 1))))))
            (Cx x) =
            u cpow vector_neg (vector_add (Cx x) (Cx (real_of_num 1))) [48]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COMPLEX_RING (parse_term "--x - Cx(&1) = --(x + Cx(&1))")]),6,5,4,29,28,31,34,47;
            (Im u = (real_of_num 0) ==> real_lt (real_of_num 0) (Re u)) /\
            complex_div
            (vector_neg
            (complex_mul (Cx (real_of_num 1))
            (complex_mul (vector_neg (Cx x))
            (u cpow
             vector_sub (vector_neg (Cx x)) (Cx (real_of_num 1))))))
            (Cx x) =
            u cpow vector_neg (vector_add (Cx x) (Cx (real_of_num 1))) [49]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,29,28,31,34,42,48;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (COMPLEX_DIFF_TAC),6,5,4,29,28,31,34,49;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,29,28,31,33;
        !x'.
            x' IN
            closed_segment [Cx (real_of_num n),Cx (real_of_num m)]
            ==> ((\n.
                      complex_div
                      (vector_neg (n cpow vector_neg (Cx x)))
                      (Cx x)) has_complex_derivative
                 x' cpow
                 vector_neg (vector_add (Cx x) (Cx (real_of_num 1))))
                (at x') [50]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "u:complex")),6,5,4,29,28,31,32;
        !b a.
            real_le (real_of_num n) a /\
            real_le a b /\
            real_le b (real_of_num m)
            ==> real_le
                (Re
                (Cx b cpow
                 vector_neg (vector_add (Cx x) (Cx (real_of_num 1)))))
                (Re
                (Cx a cpow
                 vector_neg (vector_add (Cx x) (Cx (real_of_num 1))))) [51]
        proof
          let b a be real;
          real_le b (real_of_num m)
          ==> real_le a b
          ==> real_le (real_of_num n) a
          ==> real_le
              (Re
              (Cx b cpow
               vector_neg (vector_add (Cx x) (Cx (real_of_num 1)))))
              (Re
              (Cx a cpow
               vector_neg (vector_add (Cx x) (Cx (real_of_num 1))))) [52]
          proof
            assume real_le b (real_of_num m) [53];
            assume real_le a b [54];
            assume real_le (real_of_num n) a [55];
            real_le (real_of_num 1) (real_of_num n)
            ==> real_le (real_of_num (n + 1)) (real_of_num m)
            ==> real_lt (real_of_num 0) a /\ real_lt (real_of_num 0) b [56]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,4,29,28,55,54,53;
            real_lt (real_of_num 0) a /\ real_lt (real_of_num 0) b [57]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [GSYM REAL_OF_NUM_LE])))),6,5,4,29,28,31,55,54,53,56;
            real_lt (real_of_num 0) b
            ==> real_lt (real_of_num 0) a
            ==> real_le
                (Re
                (Cx b cpow
                 vector_neg (vector_add (Cx x) (Cx (real_of_num 1)))))
                (Re
                (Cx a cpow
                 vector_neg (vector_add (Cx x) (Cx (real_of_num 1))))) [58]
            proof
              assume real_lt (real_of_num 0) b [59];
              assume real_lt (real_of_num 0) a [60];
              real_le (real_of_num 0) (real_add x (real_of_num 1)) [61]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,4,29,28,31,55,54,53,60,59;
              real_lt (real_of_num 0) a /\ real_le a b [62]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),6,5,4,29,28,31,55,54,53,60,59;
              real_le (log a) (log b) [63]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LOG_MONO_LE_IMP),6,5,4,29,28,31,55,54,53,60,59,62;
              real_le (real_of_num 0) (real_add x (real_of_num 1)) /\
              real_le (log a) (log b) [64]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,29,28,31,55,54,53,60,59,61,63;
              real_le (real_mul (real_add x (real_of_num 1)) (log a))
              (real_mul (real_add x (real_of_num 1)) (log b)) [65]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_LMUL),6,5,4,29,28,31,55,54,53,60,59,64;
              real_le
              (real_mul (real_neg (real_add x (real_of_num 1)))
              (log b))
              (real_mul (real_neg (real_add x (real_of_num 1)))
              (log a)) [66]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "x * a <= x * b ==> --x * b <= --x * a"))),6,5,4,29,28,31,55,54,53,60,59,65;
              real_le
              (exp
              (real_mul (real_neg (real_add x (real_of_num 1)))
              (log b)))
              (exp
              (real_mul (real_neg (real_add x (real_of_num 1)))
              (log a))) [67]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_EXP_MONO_LE]),6,5,4,29,28,31,55,54,53,60,59,66;
              real_le
              (Re
              (Cx b cpow Cx (real_neg (real_add x (real_of_num 1)))))
              (Re
              (Cx a cpow Cx (real_neg (real_add x (real_of_num 1))))) [68]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CPOW_REAL_REAL; REAL_CX; RE_CX]),6,5,4,29,28,31,55,54,53,60,59,67;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM CX_ADD; GSYM CX_NEG]),6,5,4,29,28,31,55,54,53,60,59,68;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "&0 < a /\\ &0 < b") STRIP_ASSUME_TAC),6,5,4,29,28,31,55,54,53,57,58;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,29,28,31,52;
        !x' y.
            real_le (real_of_num n) x' /\
            real_le x' y /\
            real_le y (real_of_num m)
            ==> real_le
                (Re
                (Cx y cpow
                 vector_neg (vector_add (Cx x) (Cx (real_of_num 1)))))
                (Re
                (Cx x' cpow
                 vector_neg (vector_add (Cx x) (Cx (real_of_num 1))))) [69]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "a:real"; parse_term "b:real"]),6,5,4,29,28,31,51;
        (!x'.
             x' IN
             closed_segment [Cx (real_of_num n),Cx (real_of_num m)]
             ==> ((\n.
                       complex_div
                       (vector_neg (n cpow vector_neg (Cx x)))
                       (Cx x)) has_complex_derivative
                  x' cpow
                  vector_neg (vector_add (Cx x) (Cx (real_of_num 1))))
                 (at x')) /\
        (!x' y.
             real_le (real_of_num n) x' /\
             real_le x' y /\
             real_le y (real_of_num m)
             ==> real_le
                 (Re
                 (Cx y cpow
                  vector_neg (vector_add (Cx x) (Cx (real_of_num 1)))))
                 (Re
                 (Cx x' cpow
                  vector_neg (vector_add (Cx x) (Cx (real_of_num 1)))))) [70]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,29,28,31,50,69;
        !k.
            n + 1 <= k /\ k <= m
            ==> (\k.
                     Re
                     (Cx (real_of_num k) cpow
                      vector_neg
                      (vector_add (Cx x) (Cx (real_of_num 1)))))
                k =
                (\n.
                     real_div (real_of_num 1)
                     (exp
                     (real_mul (real_add x (real_of_num 1))
                     (log (real_of_num n)))))
                k [71]
        proof
          let k be num;
          k <= m
          ==> n + 1 <= k
          ==> (\k.
                   Re
                   (Cx (real_of_num k) cpow
                    vector_neg (vector_add (Cx x) (Cx (real_of_num 1)))))
              k =
              (\n.
                   real_div (real_of_num 1)
                   (exp
                   (real_mul (real_add x (real_of_num 1))
                   (log (real_of_num n)))))
              k [72]
          proof
            assume k <= m [73];
            assume n + 1 <= k [74];
            0 < k [75]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),6,5,4,29,28,31,74,73;
            real_lt (real_of_num 0) (real_of_num k) [76]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_LT]),6,5,4,29,28,31,74,73,75;
            real_lt (real_of_num 0) (real_of_num k)
            ==> Re
                (Cx (real_of_num k) cpow
                 Cx (real_neg (real_add x (real_of_num 1)))) =
                real_div (real_of_num 1)
                (exp
                (real_mul (real_add x (real_of_num 1))
                (log (real_of_num k)))) [77]
            proof
              assume real_lt (real_of_num 0) (real_of_num k) [78];
              exp
              (real_mul (real_neg (real_add x (real_of_num 1)))
              (log (real_of_num k))) =
              exp
              (real_neg
              (real_mul (real_add x (real_of_num 1))
              (log (real_of_num k)))) [79]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [REAL_MUL_LNEG; REAL_LE_REFL]),6,5,4,29,28,31,74,73,78;
              exp
              (real_mul (real_neg (real_add x (real_of_num 1)))
              (log (real_of_num k))) =
              real_div (real_of_num 1)
              (exp
              (real_mul (real_add x (real_of_num 1))
              (log (real_of_num k)))) [80]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_div; REAL_MUL_LID; GSYM REAL_EXP_NEG]),6,5,4,29,28,31,74,73,78,79;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CPOW_REAL_REAL; RE_CX; REAL_CX]),6,5,4,29,28,31,74,73,78,80;
            Re
            (Cx (real_of_num k) cpow
             Cx (real_neg (real_add x (real_of_num 1)))) =
            real_div (real_of_num 1)
            (exp
            (real_mul (real_add x (real_of_num 1))
            (log (real_of_num k)))) [81]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "&0 < &k") ASSUME_TAC),6,5,4,29,28,31,74,73,76,77;
          qed
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM CX_ADD; GSYM CX_NEG])),6,5,4,29,28,31,74,73,81;
        qed
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC)),6,5,4,29,28,31,72;
        !i.
            n + 1 <= i /\ i <= m
            ==> (\k.
                     Re
                     (Cx (real_of_num k) cpow
                      vector_neg
                      (vector_add (Cx x) (Cx (real_of_num 1)))))
                i =
                (\n.
                     real_div (real_of_num 1)
                     (exp
                     (real_mul (real_add x (real_of_num 1))
                     (log (real_of_num n)))))
                i [82]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "k:num"))),6,5,4,29,28,31,71;
        sum (n + 1..m)
        (\k.
             Re
             (Cx (real_of_num k) cpow
              vector_neg (vector_add (Cx x) (Cx (real_of_num 1))))) =
        sum (n + 1..m)
        (\n.
             real_div (real_of_num 1)
             (exp
             (real_mul (real_add x (real_of_num 1))
             (log (real_of_num n))))) [83]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUM_EQ_NUMSEG),6,5,4,29,28,31,82;
        0 < m
        ==> real_le
            (Re
            (vector_sub
             (complex_div
              (vector_neg (complex_inv (Cx (real_of_num m) cpow Cx x)))
             (Cx x))
            (complex_div
             (vector_neg (complex_inv (Cx (real_of_num n) cpow Cx x)))
            (Cx x))))
            (real_div (real_of_num 1)
            (real_mul x (exp (real_mul x (log (real_of_num n)))))) [84]
        proof
          assume 0 < m [85];
          0 < n
          ==> real_le
              (Re
              (vector_sub
               (complex_div
                (vector_neg
                (complex_inv (Cx (real_of_num m) cpow Cx x)))
               (Cx x))
              (complex_div
               (vector_neg
               (complex_inv (Cx (real_of_num n) cpow Cx x)))
              (Cx x))))
              (real_div (real_of_num 1)
              (real_mul x (exp (real_mul x (log (real_of_num n)))))) [86]
          proof
            assume 0 < n [87];
            real_inv
            (real_mul (exp (real_mul x (log (real_of_num n)))) x) =
            real_inv
            (real_mul x (exp (real_mul x (log (real_of_num n))))) [88]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [REAL_MUL_AC]),6,5,4,29,28,31,85,87;
            real_le (real_of_num 0)
            (real_inv
            (real_mul (exp (real_mul x (log (real_of_num m)))) x)) [89]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [REAL_LE_INV_EQ; REAL_LE_MUL; REAL_LT_IMP_LE; REAL_EXP_POS_LE]),6,5,4,29,28,31,85,87;
            real_inv
            (real_mul (exp (real_mul x (log (real_of_num n)))) x) =
            real_inv
            (real_mul x (exp (real_mul x (log (real_of_num n))))) /\
            real_le (real_of_num 0)
            (real_inv
            (real_mul (exp (real_mul x (log (real_of_num m)))) x)) [90]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,29,28,31,85,87,88,89;
            real_le
            (real_sub
             (real_inv
             (real_mul (exp (real_mul x (log (real_of_num n)))) x))
            (real_inv
            (real_mul (exp (real_mul x (log (real_of_num m)))) x)))
            (real_inv
            (real_mul x (exp (real_mul x (log (real_of_num n)))))) [91]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "x = z /\\ &0 <= y ==> x - y <= z"))),6,5,4,29,28,31,85,87,90;
            real_le
            (real_sub
             (real_mul
              (real_inv (exp (real_mul x (log (real_of_num n)))))
             (real_inv x))
            (real_mul
             (real_inv (exp (real_mul x (log (real_of_num m)))))
            (real_inv x)))
            (real_inv
            (real_mul x (exp (real_mul x (log (real_of_num n)))))) [92]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_INV_MUL]),6,5,4,29,28,31,85,87,91;
            real_le
            (real_sub
             (real_div
              (real_neg
              (real_inv (exp (real_mul x (log (real_of_num m))))))
             x)
            (real_div
             (real_neg
             (real_inv (exp (real_mul x (log (real_of_num n))))))
            x))
            (real_div (real_of_num 1)
            (real_mul x (exp (real_mul x (log (real_of_num n)))))) [93]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_div; REAL_MUL_LNEG; REAL_SUB_NEG2; REAL_MUL_LID]),6,5,4,29,28,31,85,87,92;
            real_le
            (Re
            (vector_sub
             (complex_div
              (vector_neg
              (complex_inv
              (Cx (exp (real_mul x (log (real_of_num m)))))))
             (Cx x))
            (complex_div
             (vector_neg
             (complex_inv
             (Cx (exp (real_mul x (log (real_of_num n)))))))
            (Cx x))))
            (real_div (real_of_num 1)
            (real_mul x (exp (real_mul x (log (real_of_num n)))))) [94]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM CX_INV; GSYM CX_SUB; RE_CX; GSYM CX_DIV; GSYM CX_NEG]),6,5,4,29,28,31,85,87,93;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CPOW_REAL_REAL; RE_CX; REAL_CX; REAL_OF_NUM_LT]),6,5,4,29,28,31,85,87,94;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ASSUME_TAC (MATCH_MP (ARITH_RULE (parse_term "1 <= n ==> 0 < n"))))),6,5,4,29,28,31,85,86;
        real_le
        (Re
        (vector_sub
         (complex_div
          (vector_neg (complex_inv (Cx (real_of_num m) cpow Cx x)))
         (Cx x))
        (complex_div
         (vector_neg (complex_inv (Cx (real_of_num n) cpow Cx x)))
        (Cx x))))
        (real_div (real_of_num 1)
        (real_mul x (exp (real_mul x (log (real_of_num n)))))) [95]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ASSUME_TAC (MATCH_MP (ARITH_RULE (parse_term "n + 1 <= m ==> 0 < m"))))),6,5,4,29,28,31,84;
        real_le
        (Re
        (vector_sub
         (complex_div
          (vector_neg (Cx (real_of_num m) cpow vector_neg (Cx x)))
         (Cx x))
        (complex_div
         (vector_neg (Cx (real_of_num n) cpow vector_neg (Cx x)))
        (Cx x))))
        (real_div (real_of_num 1)
        (real_mul x (exp (real_mul x (log (real_of_num n)))))) [96]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CPOW_NEG]),6,5,4,29,28,31,95;
        sum (n + 1..m)
        (\k.
             Re
             (Cx (real_of_num k) cpow
              vector_neg (vector_add (Cx x) (Cx (real_of_num 1))))) =
        sum (n + 1..m)
        (\n.
             real_div (real_of_num 1)
             (exp
             (real_mul (real_add x (real_of_num 1))
             (log (real_of_num n))))) /\
        real_le
        (Re
        (vector_sub
         (complex_div
          (vector_neg (Cx (real_of_num m) cpow vector_neg (Cx x)))
         (Cx x))
        (complex_div
         (vector_neg (Cx (real_of_num n) cpow vector_neg (Cx x)))
        (Cx x))))
        (real_div (real_of_num 1)
        (real_mul x (exp (real_mul x (log (real_of_num n)))))) [97]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,29,28,31,83,96;
        real_le
        (sum (n + 1..m)
        (\k.
             Re
             (Cx (real_of_num k) cpow
              vector_neg (vector_add (Cx x) (Cx (real_of_num 1))))))
        (Re
        (vector_sub
         (complex_div
          (vector_neg (Cx (real_of_num m) cpow vector_neg (Cx x)))
         (Cx x))
        (complex_div
         (vector_neg (Cx (real_of_num n) cpow vector_neg (Cx x)))
        (Cx x))))
        ==> real_le
            (sum (n + 1..m)
            (\n.
                 real_div (real_of_num 1)
                 (exp
                 (real_mul (real_add x (real_of_num 1))
                 (log (real_of_num n))))))
            (real_div (real_of_num 1)
            (real_mul x (exp (real_mul x (log (real_of_num n)))))) [98]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "x = y /\\ u <= v ==> x <= u ==> y <= v"))),6,5,4,29,28,31,97;
        ((!x'.
              x' IN
              closed_segment [Cx (real_of_num n),Cx (real_of_num m)]
              ==> ((\n.
                        complex_div
                        (vector_neg (n cpow vector_neg (Cx x)))
                        (Cx x)) has_complex_derivative
                   x' cpow
                   vector_neg (vector_add (Cx x) (Cx (real_of_num 1))))
                  (at x')) /\
         (!x' y.
              real_le (real_of_num n) x' /\
              real_le x' y /\
              real_le y (real_of_num m)
              ==> real_le
                  (Re
                  (Cx y cpow
                   vector_neg (vector_add (Cx x) (Cx (real_of_num 1)))))
                  (Re
                  (Cx x' cpow
                   vector_neg (vector_add (Cx x) (Cx (real_of_num 1))))))
         ==> real_le
             (sum (n + 1..m)
             (\k.
                  Re
                  (Cx (real_of_num k) cpow
                   vector_neg (vector_add (Cx x) (Cx (real_of_num 1))))))
             (Re
             (vector_sub
              (complex_div
               (vector_neg (Cx (real_of_num m) cpow vector_neg (Cx x)))
              (Cx x))
             (complex_div
              (vector_neg (Cx (real_of_num n) cpow vector_neg (Cx x)))
             (Cx x)))))
        ==> real_le
            (sum (n + 1..m)
            (\n.
                 real_div (real_of_num 1)
                 (exp
                 (real_mul (real_add x (real_of_num 1))
                 (log (real_of_num n))))))
            (real_div (real_of_num 1)
            (real_mul x (exp (real_mul x (log (real_of_num n)))))) [99]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),6,5,4,29,28,31,70,98;
        (n + 1 <= m /\
         (!x'.
              x' IN
              closed_segment
              [Cx (real_sub (real_of_num (n + 1)) (real_of_num 1)),
               Cx (real_of_num m)]
              ==> ((\n.
                        complex_div
                        (vector_neg (n cpow vector_neg (Cx x)))
                        (Cx x)) has_complex_derivative
                   (\n.
                        n cpow
                        vector_neg
                        (vector_add (Cx x) (Cx (real_of_num 1))))
                   x')
                  (at x')) /\
         (!x' y.
              real_le (real_sub (real_of_num (n + 1)) (real_of_num 1))
              x' /\
              real_le x' y /\
              real_le y (real_of_num m)
              ==> real_le
                  (Re
                  ((\n.
                        n cpow
                        vector_neg
                        (vector_add (Cx x) (Cx (real_of_num 1))))
                  (Cx y)))
                  (Re
                  ((\n.
                        n cpow
                        vector_neg
                        (vector_add (Cx x) (Cx (real_of_num 1))))
                  (Cx x'))))
         ==> real_le
             (sum (n + 1..m)
             (\k.
                  Re
                  ((\n.
                        n cpow
                        vector_neg
                        (vector_add (Cx x) (Cx (real_of_num 1))))
                  (Cx (real_of_num k)))))
             (Re
             (vector_sub
              ((\n.
                    complex_div (vector_neg (n cpow vector_neg (Cx x)))
                    (Cx x))
              (Cx (real_of_num m)))
             ((\n.
                   complex_div (vector_neg (n cpow vector_neg (Cx x)))
                   (Cx x))
             (Cx (real_sub (real_of_num (n + 1)) (real_of_num 1)))))))
        ==> real_le
            (sum (n + 1..m)
            (\n.
                 real_div (real_of_num 1)
                 (exp
                 (real_mul (real_add x (real_of_num 1))
                 (log (real_of_num n))))))
            (real_div (real_of_num 1)
            (real_mul x (exp (real_mul x (log (real_of_num n)))))) [100]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [GSYM REAL_OF_NUM_ADD; REAL_ARITH (parse_term "(x + &1) - &1 = x")])),6,5,4,29,28,31,99;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "\\n. n cpow (--(Cx(x) + Cx(&1)))";
     parse_term "\\n. --(n cpow (--(Cx(x)))) / Cx(x)";
     parse_term "n + 1";
     parse_term "m:num"] SUM_INTEGRAL_UBOUND_DECREASING)),6,5,4,29,28,31,100;
      ~(n + 1 <= m)
      ==> real_le
          (sum (n + 1..m)
          (\n.
               real_div (real_of_num 1)
               (exp
               (real_mul (real_add x (real_of_num 1))
               (log (real_of_num n))))))
          (real_div (real_of_num 1)
          (real_mul x (exp (real_mul x (log (real_of_num n)))))) [101]
      proof
        assume ~(n + 1 <= m) [102];
        real_le (real_of_num 0)
        (real_div (real_of_num 1)
        (real_mul x (exp (real_mul x (log (real_of_num n)))))) [103] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [real_div;
  REAL_MUL_LID;
  REAL_LE_INV_EQ;
  REAL_LE_MUL;
  REAL_EXP_POS_LE;
  REAL_LT_IMP_LE]),6,5,4,29,28,102;
        n + 1..m = {}
        ==> real_le (real_of_num 0)
            (real_div (real_of_num 1)
            (real_mul x (exp (real_mul x (log (real_of_num n)))))) [104]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),6,5,4,29,28,102,103;
        m < n + 1
        ==> real_le
            (sum (n + 1..m)
            (\n.
                 real_div (real_of_num 1)
                 (exp
                 (real_mul (real_add x (real_of_num 1))
                 (log (real_of_num n))))))
            (real_div (real_of_num 1)
            (real_mul x (exp (real_mul x (log (real_of_num n)))))) [105]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [GSYM NUMSEG_EMPTY; SUM_CLAUSES]),6,5,4,29,28,102,104;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [NOT_LE]))),6,5,4,29,28,102,105;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "n + 1 <= m")),6,5,4,29,28,30,101;
    real_le
    (sum (n + 1..m)
    (\n.
    real_div (real_of_num 1)
    (exp (real_mul (real_add (Re z) (real_of_num 1)) (log (real_of_num n))))))
    (real_div (real_of_num 1)
    (real_mul (Re z) (exp (real_mul (Re z) (log (real_of_num n)))))) [106]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "x = Re z")),6,5,4,3,27;
    real_le
    (vector_norm
    (vsum (n + 1..m)
    (\n. complex_div (a n) (Cx (real_of_num n) cpow vector_add w z))))
    (sum (n + 1..m)
    (\n.
    real_div (real_of_num 1)
    (exp (real_mul (real_add (Re z) (real_of_num 1)) (log (real_of_num n)))))) /\
    real_le
    (sum (n + 1..m)
    (\n.
    real_div (real_of_num 1)
    (exp (real_mul (real_add (Re z) (real_of_num 1)) (log (real_of_num n))))))
    (real_div (real_of_num 1)
    (real_mul (Re z) (exp (real_mul (Re z) (log (real_of_num n)))))) [107]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,26,106;
    ?y.
    real_le
    (vector_norm
    (vsum (n + 1..m)
    (\n. complex_div (a n) (Cx (real_of_num n) cpow vector_add w z))))
    y /\
    real_le y
    (real_div (real_of_num 1)
    (real_mul (Re z) (exp (real_mul (Re z) (log (real_of_num n)))))) [108]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "sum(n+1..m) (\\n. &1 / exp((Re(z) + &1) * log(&n)))")),6,5,4,3,107;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),6,5,4,3,108;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Our overall bound does go to zero as N increases.                         *)
(* ------------------------------------------------------------------------- *)

let OVERALL_BOUND_LEMMA = Miz3_inline.prove
 (`!d M R. &0 < d
           ==> !e. &0 < e
                   ==> ?N. !n. N <= n
                               ==> abs(&2 * pi / &n +
                                       &6 * M * R / (d * exp (d * log (&n))) +
                                       &4 * M / (R * log (&n)) pow 2) < e`,
  ("@binding:100/pnt.ml:1636:4:OVERALL_BOUND_LEMMA:0", {miz|!d M R. (&0 < d
==> (forall e.
         &0 < e
         ==> (exists N.
                  forall n.
                      N <= n
                      ==> abs
                          (&2 * pi / &n +
                           &6 * M * R / (d * exp (d * log (&n))) +
                           &4 * M / (R * log (&n)) pow 2) <
                          e)))
proof
  forall d M R.
      &0 < d
      ==> ((\n.
                &2 * pi / &n +
                &6 * M * R / (d * exp (d * log (&n))) +
                &4 * M / (R * log (&n)) pow 2) --->
           &0)
          sequentially [sufficient2]
  proof
    let d M R be real;
    assume &0 < d [hyp];
    ((\n. &2 * pi * inv (&n)) ---> &0) sequentially [branch]
    proof
      ((\n. inv (&n)) ---> &0) sequentially [sufficient5] by REWRITE_TAC [REALLIM_1_OVER_N];
      ((\n. (&2 * pi) * inv (&n)) ---> &0) sequentially [sufficient4] by MATCH_MP_TAC REALLIM_NULL_LMUL, sufficient5;
    qed by REWRITE_TAC [REAL_MUL_ASSOC; GSYM REAL_POW_INV], sufficient4;
    ((\n. &6 * M * R * inv d * inv (exp (d * log (&n)))) ---> &0)
    sequentially [branch2]
    proof
      exists N.
          forall n.
              N <= n
              ==> Cx (&1) / Cx (&n) cpow Cx d = Cx (inv (exp (d * log (&n)))) [sufficient12]
      proof
        take 1;
      qed by SIMP_TAC
        [CPOW_REAL_REAL;
        RE_CX;
        REAL_CX;
        REAL_OF_NUM_LT;
        CX_INV;
        LE_1;
        complex_div;
        COMPLEX_MUL_LID];
      eventually
      (\x.
           (\n. Cx (&1) / Cx (&n) cpow Cx d) x =
           (\x. Cx (inv (exp (d * log (&x))))) x)
      sequentially [sufficient11] by REWRITE_TAC [EVENTUALLY_SEQUENTIALLY], sufficient12;
      ((\n. Cx (&1) / Cx (&n) cpow Cx d) --> Cx (&0)) sequentially
      ==> ((\x. Cx (inv (exp (d * log (&x))))) --> Cx (&0)) sequentially [sufficient10] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] LIM_TRANSFORM_EVENTUALLY), sufficient11;
      ((\n. Cx (&1) / Cx (&n) cpow Cx d) --> Cx (&0)) sequentially
      ==> ((\n. inv (exp (d * log (&n)))) ---> &0) sequentially [sufficient9] by REWRITE_TAC [REALLIM_COMPLEX; o_DEF], sufficient10;
      (&0 < Re (Cx d)
       ==> ((\n. Cx (&1) / Cx (&n) cpow Cx d) --> Cx (&0)) sequentially)
      ==> ((\n. inv (exp (d * log (&n)))) ---> &0) sequentially [sufficient8] by ASM_REWRITE_TAC [RE_CX], hyp, sufficient9;
      ((\n. inv (exp (d * log (&n)))) ---> &0) sequentially [sufficient7] by MP_TAC (SPEC `Cx d` LIM_1_OVER_POWER), hyp, sufficient8;
      ((\n. (((&6 * M) * R) * inv d) * inv (exp (d * log (&n)))) ---> &0)
      sequentially [sufficient6] by MATCH_MP_TAC REALLIM_NULL_LMUL, sufficient7;
    qed by REWRITE_TAC [REAL_MUL_ASSOC; GSYM REAL_POW_INV], sufficient6;
    ((\n. &4 * M * inv ((R * log (&n)) pow 2)) ---> &0) sequentially [branch3]
    proof
      ((\n. inv (log (&n))) ---> &0) sequentially [sufficient17] by REWRITE_TAC [REALLIM_1_OVER_LOG];
      ((\n. inv R * inv (log (&n))) ---> &0) sequentially [sufficient16] by MATCH_MP_TAC REALLIM_NULL_LMUL, sufficient17;
      ((\n. inv (R * log (&n))) ---> &0) sequentially /\ ~(2 = 0) [sufficient15] by REWRITE_TAC [REAL_INV_MUL; ARITH], sufficient16;
      ((\n. inv (R * log (&n)) pow 2) ---> &0) sequentially [sufficient14] by MATCH_MP_TAC REALLIM_NULL_POW, sufficient15;
      ((\n. (&4 * M) * inv (R * log (&n)) pow 2) ---> &0) sequentially [sufficient13] by MATCH_MP_TAC REALLIM_NULL_LMUL, sufficient14;
    qed by REWRITE_TAC [REAL_MUL_ASSOC; GSYM REAL_POW_INV], sufficient13;
    ((\n.
          &2 * pi * inv (&n) +
          &6 * M * R * inv d * inv (exp (d * log (&n))) +
          &4 * M * inv ((R * log (&n)) pow 2)) --->
     &0)
    sequentially [sufficient3] by REPEAT (then_ (MATCH_MP_TAC REALLIM_NULL_ADD) CONJ_TAC), hyp, branch, branch2, branch3;
  qed by REWRITE_TAC [real_div; REAL_INV_MUL], sufficient3;
  forall d M R.
      &0 < d
      ==> (forall e.
               &0 < e
               ==> (exists N.
                        forall n.
                            N <= n
                            ==> abs
                                ((&2 * pi / &n +
                                  &6 * M * R / (d * exp (d * log (&n))) +
                                  &4 * M / (R * log (&n)) pow 2) -
                                 &0) <
                                e)) [sufficient] by REWRITE_TAC [GSYM REALLIM_SEQUENTIALLY], sufficient2;
qed by ONCE_REWRITE_TAC [REAL_ARITH `abs x = abs(x - &0)`], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Newman/Ingham analytic lemma (as in Newman's book).                       *)
(* ------------------------------------------------------------------------- *)

let NEWMAN_INGHAM_THEOREM = prove
 (`!f a. (!n. 1 <= n ==> norm(a(n)) <= &1) /\
         f analytic_on {z | Re(z) >= &1} /\
         (!z. Re(z) > &1 ==> ((\n. a(n) / Cx(&n) cpow z) sums (f z)) (from 1))
         ==> !z. Re(z) >= &1
                 ==> ((\n. a(n) / Cx(&n) cpow z) sums (f z)) (from 1)`,
  REWRITE_TAC[real_ge; analytic_on; IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP (REAL_ARITH
   `&1 <= w ==> w > &1 \/ w = &1`)) THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[sums; LIM_SEQUENTIALLY] THEN
  X_GEN_TAC `e:real` THEN STRIP_TAC THEN
  ABBREV_TAC `R = max (&3 / e) (&1)` THEN
  SUBGOAL_THEN `&0 < R` ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `?d. &0 < d /\ d <= R /\
        (\z. f(w + z)) holomorphic_on {z | Re(z) >= --d /\ abs(Im z) <= R}`
  (X_CHOOSE_THEN `d:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "2"))))
  THENL
   [SUBGOAL_THEN
     `?d. &0 < d /\
          (\z. f(w + z)) holomorphic_on {z | Re(z) >= --d /\ abs(Im z) <= R}`
     (X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC)
    THENL
     [ALL_TAC;
      EXISTS_TAC `min d R` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
      CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
      EXISTS_TAC `{z | Re(z) >= --d /\ abs(Im z) <= R}` THEN
      ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REAL_ARITH_TAC] THEN
    ABBREV_TAC `g = \z. (f:complex->complex) (w + z)` THEN
    SUBGOAL_THEN
     `!z. &0 <= Re z ==> ?e. &0 < e /\ g holomorphic_on ball (z,e)`
    MP_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      UNDISCH_TAC
       `!z. &1 <= Re z ==> (?e. &0 < e /\ f holomorphic_on ball (z,e))` THEN
      DISCH_THEN(MP_TAC o SPEC `w + z:complex`) THEN
      ASM_SIMP_TAC[RE_ADD;REAL_ARITH `&0 <= z ==> &1 <= &1 + z`] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:real` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "g" THEN
      ONCE_REWRITE_TAC[GSYM o_DEF] THEN MATCH_MP_TAC HOLOMORPHIC_ON_COMPOSE THEN
      SIMP_TAC[HOLOMORPHIC_ON_ADD; HOLOMORPHIC_ON_ID; HOLOMORPHIC_ON_CONST] THEN
      UNDISCH_TAC `f holomorphic_on ball(w + z,d)` THEN MATCH_MP_TAC EQ_IMP THEN
      AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_BALL; IN_IMAGE] THEN
      REWRITE_TAC[COMPLEX_RING `x:complex = w + y <=> x - w = y`] THEN
      REWRITE_TAC[UNWIND_THM1] THEN NORM_ARITH_TAC;
      ALL_TAC] THEN
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `bs:complex->real`) THEN
    MP_TAC(ISPECL [`complex(&0,--R)`; `complex(&0,R)`] COMPACT_INTERVAL) THEN
    REWRITE_TAC[COMPACT_EQ_HEINE_BOREL] THEN
    DISCH_THEN(MP_TAC o SPEC
     `IMAGE (\z. {w | abs(Re(z - w)) < bs z / &2 /\ abs(Im(z - w)) < bs z / &2})
            (interval[complex(&0,--R),complex(&0,R)])`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
        REWRITE_TAC[RE_SUB; IM_SUB; REAL_ARITH
         `abs(x - a) < e /\ abs(y - b) < e <=>
          a < x + e /\ a > x - e /\ b < y + e /\ b > y - e`] THEN
        SIMP_TAC[SET_RULE `{x | P x /\ Q x} = {x | P x} INTER {x | Q x}`] THEN
        REPEAT(MATCH_MP_TAC OPEN_INTER THEN STRIP_TAC) THEN
        REWRITE_TAC[OPEN_HALFSPACE_IM_GT; OPEN_HALFSPACE_IM_LT;
                    OPEN_HALFSPACE_RE_GT; OPEN_HALFSPACE_RE_LT];
        ALL_TAC] THEN
      MATCH_MP_TAC(SET_RULE
       `(!x. x IN s ==> x IN g x) ==> s SUBSET (UNIONS (IMAGE g s))`) THEN
      REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_NORM_0; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[RE_CX; IM_CX; REAL_ABS_NUM] THEN
      REWRITE_TAC[IN_INTERVAL; DIMINDEX_2; FORALL_2] THEN
      REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; RE; IM] THEN
      ASM_MESON_TAC[REAL_HALF];
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[TAUT `a /\ b /\ c <=> c /\ b /\ a`] THEN
    REWRITE_TAC[FINITE_SUBSET_IMAGE; RIGHT_AND_EXISTS_THM] THEN
    ONCE_REWRITE_TAC[TAUT `a /\ b /\ c /\ d <=> d /\ a /\ b /\ c`] THEN
    ONCE_REWRITE_TAC[SWAP_EXISTS_THM] THEN REWRITE_TAC[UNWIND_THM2] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:complex->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `inf (IMAGE (bs:complex->real) t) / &2` THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP (SET_RULE
     `s SUBSET UNIONS (IMAGE g t) ==> ~(s = {}) ==> ~(t = {})`)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `complex(&0,&0)` THEN
      REWRITE_TAC[IN_INTERVAL; DIMINDEX_2; FORALL_2] THEN
      REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; RE; IM] THEN
      UNDISCH_TAC `&0 < R` THEN REAL_ARITH_TAC;
      DISCH_TAC] THEN
    REWRITE_TAC[REAL_HALF] THEN
    ASM_SIMP_TAC[REAL_LT_INF_FINITE; FINITE_IMAGE; IMAGE_EQ_EMPTY] THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (SET_RULE
       `t SUBSET s ==> (!x. x IN s ==> P x) ==> (!x. x IN t ==> P x)`)) THEN
      REWRITE_TAC[IN_INTERVAL; FORALL_2; GSYM RE_DEF; DIMINDEX_2] THEN
      REWRITE_TAC[RE] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[HOLOMORPHIC_ON_DIFFERENTIABLE] THEN X_GEN_TAC `z:complex` THEN
    REWRITE_TAC[IN_ELIM_THM; real_ge] THEN STRIP_TAC THEN
    MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_AT_WITHIN THEN
    ASM_CASES_TAC `&0 <= Re z` THENL
     [ASM_MESON_TAC[HOLOMORPHIC_ON_OPEN; complex_differentiable; OPEN_BALL;
                    CENTRE_IN_BALL];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `complex(&0,Im z)` o MATCH_MP (SET_RULE
     `i SUBSET UNIONS s ==> !x. x IN i ==> x IN UNIONS s`)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_INTERVAL; DIMINDEX_2; FORALL_2] THEN
      REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; RE; IM] THEN
      UNDISCH_TAC `abs(Im z) <= R` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:complex` MP_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    SUBGOAL_THEN `Re v = &0` ASSUME_TAC THENL
     [UNDISCH_TAC `(v:complex) IN t` THEN
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (SET_RULE
       `t SUBSET s ==> (x IN s ==> P x) ==> (x IN t ==> P x)`)) THEN
      REWRITE_TAC[IN_INTERVAL; FORALL_2; GSYM RE_DEF; DIMINDEX_2] THEN
      REWRITE_TAC[RE] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; RE_SUB; IM_SUB; RE; IM] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    UNDISCH_TAC
     `!z. &0 <= Re z ==> &0 < bs z /\ g holomorphic_on ball (z,bs z)` THEN
    DISCH_THEN(MP_TAC o SPEC `v:complex`) THEN ASM_SIMP_TAC[REAL_LE_REFL] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_BALL; GSYM complex_differentiable] THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[IN_BALL] THEN
    REWRITE_TAC[dist; complex_norm] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < e /\ x < abs e ==> x < e`) THEN
    ASM_REWRITE_TAC[GSYM POW_2_SQRT_ABS] THEN
    MATCH_MP_TAC SQRT_MONO_LT THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 < b * b /\ x <= (b / &2) pow 2 /\ y <= (b / &2) pow 2
      ==> x + y < b pow 2`) THEN
    ASM_SIMP_TAC[REAL_LT_MUL; GSYM REAL_LE_SQUARE_ABS] THEN
    ASM_SIMP_TAC[IM_SUB; REAL_ARITH `&0 < b ==> abs(b / &2) = b / &2`] THEN
    ASM_SIMP_TAC[RE_SUB; REAL_LT_IMP_LE] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP (REAL_ARITH
     `--(x / &2) <= z ==> &2 * --z <= x`)) THEN
    ASM_SIMP_TAC[REAL_LE_INF_FINITE; FINITE_IMAGE; IMAGE_EQ_EMPTY] THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `v:complex`) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(&0 <= Re z)` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?M. &0 < M /\
        !z. Re z >= --d /\ abs (Im z) <= R /\ Re(z) <= R
            ==> norm(f(w + z):complex) <= M`
  (X_CHOOSE_THEN `M:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "2a"))) THENL
   [MP_TAC(ISPEC `IMAGE (\z. f (w + z):complex)
                        {z | Re z >= --d /\ abs (Im z) <= R /\ Re(z) <= R}`
                 COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP HOLOMORPHIC_ON_IMP_CONTINUOUS_ON) THEN
      MATCH_MP_TAC(REWRITE_RULE[TAUT `a /\ b ==> c <=> b ==> a ==> c`]
                        CONTINUOUS_ON_SUBSET) THEN
      SET_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[COMPACT_EQ_BOUNDED_CLOSED] THEN CONJ_TAC THENL
     [MATCH_MP_TAC BOUNDED_SUBSET THEN
      EXISTS_TAC `cball(Cx(&0),&2 * R + d)` THEN
      REWRITE_TAC[BOUNDED_CBALL; SUBSET; IN_CBALL; dist] THEN
      REWRITE_TAC[COMPLEX_SUB_LZERO; NORM_NEG; IN_ELIM_THM] THEN
      MP_TAC COMPLEX_NORM_LE_RE_IM THEN MATCH_MP_TAC MONO_FORALL THEN
      UNDISCH_TAC `&0 < d` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_BOUNDS_LE; REAL_ARITH `x <= Im z <=> Im z >= x`] THEN
    REWRITE_TAC[SET_RULE `{x | P x /\ Q x} = {x | P x} INTER {x | Q x}`] THEN
    REPEAT(MATCH_MP_TAC CLOSED_INTER THEN CONJ_TAC) THEN
    REWRITE_TAC[CLOSED_HALFSPACE_RE_LE; CLOSED_HALFSPACE_IM_LE;
                CLOSED_HALFSPACE_RE_GE; CLOSED_HALFSPACE_IM_GE];
    ALL_TAC] THEN
  MP_TAC(SPECL [`d:real`; `M:real`; `R:real`] OVERALL_BOUND_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `&2 / &3 * e * pi`) THEN
  ASM_SIMP_TAC[REAL_LT_MUL; PI_POS; REAL_ARITH `&0 < &2 / &3`] THEN
  DISCH_THEN(X_CHOOSE_THEN `N0:num` (LABEL_TAC "X")) THEN
  EXISTS_TAC `N0 + 2` THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  REMOVE_THEN "X" (MP_TAC o SPEC `N:num`) THEN
  ASM_SIMP_TAC[ARITH_RULE `N0 + 2 <= N ==> N0 <= N`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `~(N = 0) /\ 1 < N` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[FROM_INTER_NUMSEG] THEN
  ABBREV_TAC `S_N(w) = vsum(1..N) (\n. a(n) / Cx(&n) cpow w)` THEN
  REWRITE_TAC[dist] THEN ONCE_REWRITE_TAC[NORM_SUB] THEN
  ABBREV_TAC `r_N(w) = (f:complex->complex)(w) - S_N(w)` THEN
  ABBREV_TAC `A = partcirclepath(Cx(&0),R,--(pi / &2),pi / &2)` THEN
  SUBGOAL_THEN
   `valid_path A /\
    pathstart A = complex(&0,--R) /\
    pathfinish A = complex(&0,R) /\
    &0 < Re(winding_number(A,Cx(&0)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "A" THEN REWRITE_TAC[VALID_PATH_PARTCIRCLEPATH] THEN
    REWRITE_TAC[PATHSTART_PARTCIRCLEPATH; PATHFINISH_PARTCIRCLEPATH] THEN
    REWRITE_TAC[CEXP_EULER; SIN_NEG; COS_NEG; SIN_PI2; COS_PI2;
                GSYM CX_SIN; GSYM CX_COS] THEN
    REWRITE_TAC[COMPLEX_ADD_LID; COMPLEX_MUL_RID] THEN
    REWRITE_TAC[COMPLEX_EQ; RE_MUL_CX; RE_II; IM_II; IM_MUL_CX; RE; IM] THEN
    REPEAT(CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC]) THEN
    MATCH_MP_TAC WINDING_NUMBER_PARTCIRCLEPATH_POS_LT THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_0; COMPLEX_SUB_REFL] THEN
    MP_TAC PI_POS THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `path_image A SUBSET {z | Re(z) >= &0 /\ norm(z) = R}`
  ASSUME_TAC THENL
   [EXPAND_TAC "A" THEN
    ASM_SIMP_TAC[PATH_IMAGE_PARTCIRCLEPATH; REAL_LT_IMP_LE; PI_POS;
                 REAL_ARITH `--p < p <=> &0 < p`; REAL_HALF] THEN
    REWRITE_TAC[SUBSET; COMPLEX_ADD_LID; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RE_MUL_CX; RE_CEXP] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; NORM_CEXP; COMPLEX_NORM_CX; RE_MUL_II] THEN
    REWRITE_TAC[IM_CX; REAL_NEG_0; REAL_EXP_0; REAL_MUL_RID] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < r ==> abs r = r`; real_ge] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    REWRITE_TAC[IM_MUL_II; RE_CX] THEN ASM_SIMP_TAC[COS_POS_PI_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(Cx(&0) IN path_image A)` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (SET_RULE
     `s SUBSET t ==> ~(x IN t) ==> ~(x IN s)`)) THEN
    REWRITE_TAC[IN_ELIM_THM; COMPLEX_NORM_0] THEN
    UNDISCH_TAC `&0 < R` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `B = linepath(complex(&0,R),complex(--d,R)) ++
                  linepath(complex(--d,R),complex(--d,--R)) ++
                  linepath(complex(--d,--R),complex(&0,--R))` THEN
  SUBGOAL_THEN
   `valid_path B /\
    ~(Cx(&0) IN path_image B) /\
    &0 < Re(winding_number(B,Cx(&0)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN
    REPEAT(MATCH_MP_TAC WINDING_NUMBER_JOIN_POS_COMBINED THEN
           REWRITE_TAC[PATHSTART_JOIN; PATHFINISH_JOIN;
                       PATHSTART_LINEPATH; PATHFINISH_LINEPATH] THEN
           CONJ_TAC) THEN
    (REWRITE_TAC[VALID_PATH_LINEPATH] THEN CONJ_TAC THENL
      [ALL_TAC;
       MATCH_MP_TAC WINDING_NUMBER_LINEPATH_POS_LT THEN
       REWRITE_TAC[complex_mul; RE; IM; RE_SUB; RE_CNJ; IM_SUB; IM_CNJ;
                   RE_CX; IM_CX] THEN
       CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
       ASM_SIMP_TAC[REAL_LT_MUL; REAL_OF_NUM_LT; ARITH]]) THEN
    REWRITE_TAC[PATH_IMAGE_LINEPATH; segment; IN_ELIM_THM] THEN
    REWRITE_TAC[COMPLEX_EQ; RE_CMUL; RE_ADD; RE_CX; RE;
                            IM_CMUL; IM_ADD; IM_CX; IM] THEN
    REWRITE_TAC[REAL_ARITH `&0 = (&1 - u) * x + u * x <=> x = &0`] THEN
    ASM_SIMP_TAC[REAL_NEG_EQ_0; REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `pathstart B = complex(&0,R) /\
    pathfinish B = complex(&0,--R)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN
    SIMP_TAC[PATHSTART_JOIN; PATHFINISH_JOIN;
             PATHSTART_LINEPATH; PATHFINISH_LINEPATH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `path_image B SUBSET {z | --d <= Re z /\ Re(z) <= &0 /\ abs(Im z) <= R}`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `convex {z | --d <= Re z /\ Re z <= &0 /\ abs (Im z) <= R}`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM REAL_BOUNDS_LE;
        SET_RULE `{x | P x /\ Q x} = {x | P x} INTER {x | Q x}`] THEN
      REPEAT(MATCH_MP_TAC CONVEX_INTER THEN CONJ_TAC) THEN
      REWRITE_TAC[REWRITE_RULE[real_ge] CONVEX_HALFSPACE_RE_GE;
                  REWRITE_RULE[real_ge] CONVEX_HALFSPACE_IM_GE;
                  CONVEX_HALFSPACE_RE_LE; CONVEX_HALFSPACE_IM_LE];
      ALL_TAC] THEN
    EXPAND_TAC "B" THEN
    REPEAT(MATCH_MP_TAC(SET_RULE
            `path_image(p1 ++ p2) SUBSET path_image p1 UNION path_image p2 /\
             path_image p1 SUBSET s /\ path_image p2 SUBSET s
             ==> path_image(p1 ++ p2) SUBSET s`) THEN
           REWRITE_TAC[PATH_IMAGE_JOIN_SUBSET] THEN CONJ_TAC) THEN
    REWRITE_TAC[PATH_IMAGE_LINEPATH; SEGMENT_CONVEX_HULL] THEN
    MATCH_MP_TAC HULL_MINIMAL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RE; IM] THEN
    MAP_EVERY UNDISCH_TAC [`&0 < d`; `&0 < R`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `valid_path(A ++ B) /\
    pathstart(A ++ B) = complex(&0,--R) /\
    pathfinish(A ++ B) = complex(&0,--R) /\
    ~(Cx(&0) IN path_image(A ++ B))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALID_PATH_JOIN; PATHSTART_JOIN; PATHFINISH_JOIN;
                 PATH_IMAGE_JOIN; IN_UNION; VALID_PATH_IMP_PATH];
    ALL_TAC] THEN
  SUBGOAL_THEN `winding_number(A++B,Cx(&0)) = Cx(&1)` ASSUME_TAC THENL
   [MATCH_MP_TAC WINDING_NUMBER_EQ_1 THEN
    ASM_SIMP_TAC[VALID_PATH_IMP_PATH; PATH_IMAGE_JOIN; IN_UNION;
                 WINDING_NUMBER_JOIN; REAL_LT_ADD; RE_ADD] THEN
    MATCH_MP_TAC(REAL_ARITH `x < &1 /\ y < &1 ==> x + y < &2`) THEN
    CONJ_TAC THEN MATCH_MP_TAC WINDING_NUMBER_LT_1 THENL
     [EXISTS_TAC `--Cx(&1)`; EXISTS_TAC `Cx(&1)`] THEN
    ASM_SIMP_TAC[] THEN (CONJ_TAC THENL [CONV_TAC COMPLEX_FIELD; ALL_TAC]) THEN
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (SET_RULE
     `s SUBSET t ==> ~(x IN t) ==> ~(x IN s)`)) THEN
    REWRITE_TAC[COMPLEX_ADD_LID; COMPLEX_SUB_RZERO; IN_ELIM_THM] THEN
    REWRITE_TAC[COMPLEX_MUL_RNEG; GSYM CX_MUL; RE_CX; IM_CX; RE_NEG] THEN
    REWRITE_TAC[NORM_NEG; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
    UNDISCH_TAC `&0 < t` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\z. f(w + z) * Cx(&N) cpow z * (Cx(&1) / z + z / Cx(R) pow 2))
    has_path_integral (Cx(&2) * Cx pi * ii * f(w))) (A ++ B)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`\z. f(w + z) * Cx(&N) cpow z * (Cx(&1) + z pow 2 / Cx(R) pow 2)`;
      `{z | Re(z) >= --d /\ abs(Im z) <= R}`;
      `A ++ B:real^1->complex`;
      `Cx(&0)`]
        CAUCHY_INTEGRAL_FORMULA_CONVEX_SIMPLE) THEN
    ASM_REWRITE_TAC[COMPLEX_SUB_RZERO; COMPLEX_MUL_LID; CPOW_N] THEN
    ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; complex_div] THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID; complex_pow] THEN
    REWRITE_TAC[COMPLEX_RING `Cx(&1) + Cx(&0) pow 2 * z = Cx(&1)`] THEN
    REWRITE_TAC[COMPLEX_MUL_RID] THEN ANTS_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] HAS_PATH_INTEGRAL_EQ) THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      ASM_CASES_TAC `z = Cx(&0)` THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `~(z = Cx(&0))` THEN REWRITE_TAC[] THEN
      ABBREV_TAC `wever = inv(Cx R pow 2)` THEN CONV_TAC COMPLEX_FIELD] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REAL_ARITH `abs(x) <= a <=> x >= --a /\ x <= a`] THEN
      REWRITE_TAC[SET_RULE `{x | P x /\ Q x} = {x | P x} INTER {x | Q x}`] THEN
      MATCH_MP_TAC CONVEX_INTER THEN REWRITE_TAC[CONVEX_HALFSPACE_RE_GE] THEN
      MATCH_MP_TAC CONVEX_INTER THEN
      REWRITE_TAC[CONVEX_HALFSPACE_IM_GE; CONVEX_HALFSPACE_IM_LE];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[] THEN
      ONCE_REWRITE_TAC[COMPLEX_ADD_SYM] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
      SIMP_TAC[HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_POW; HOLOMORPHIC_ON_ID;
               HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_ADD] THEN
      REWRITE_TAC[holomorphic_on] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      EXISTS_TAC `clog(Cx(&N)) * Cx(&N) cpow z` THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_AT_WITHIN THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_CPOW_RIGHT THEN
      ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IN_INTERIOR] THEN EXISTS_TAC `min d R:real` THEN
      ASM_REWRITE_TAC[REAL_HALF; REAL_LT_MIN] THEN
      REWRITE_TAC[SUBSET; IN_BALL; dist; COMPLEX_SUB_LZERO; NORM_NEG] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN GEN_TAC THEN
      MATCH_MP_TAC(REAL_ARITH
       `abs(n1) <= n /\ abs(n2) <= n
        ==>  n < min d R ==> n1 >= --d /\ abs n2 <= R`) THEN
      REWRITE_TAC[COMPLEX_NORM_GE_RE_IM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[PATH_IMAGE_JOIN; VALID_PATH_IMP_PATH; UNION_SUBSET] THEN
    CONJ_TAC THEN  MATCH_MP_TAC(SET_RULE
     `~(x IN s) /\ s SUBSET t ==> s SUBSET (t DELETE x)`) THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
     (REWRITE_RULE[IMP_CONJ] SUBSET_TRANS)) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    MP_TAC COMPLEX_NORM_GE_RE_IM THEN MATCH_MP_TAC MONO_FORALL THEN
    UNDISCH_TAC `&0 < d` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP HAS_PATH_INTEGRAL_INTEGRABLE) THEN
  ASM_SIMP_TAC[PATH_INTEGRABLE_JOIN; IMP_CONJ] THEN
  REWRITE_TAC[path_integrable_on] THEN
  DISCH_THEN(X_CHOOSE_THEN `integral_fA:complex` (LABEL_TAC "fA")) THEN
  DISCH_THEN(X_CHOOSE_THEN `integral_fB:complex` (LABEL_TAC "fB")) THEN
  SUBGOAL_THEN `integral_fA + integral_fB = Cx(&2) * Cx pi * ii * f(w:complex)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_PATH_INTEGRAL_UNIQUE THEN MAP_EVERY EXISTS_TAC
     [`\z. f(w + z) * Cx(&N) cpow z * (Cx(&1) / z + z / Cx R pow 2)`;
      `A ++ B:real^1->complex`] THEN
    ASM_SIMP_TAC[HAS_PATH_INTEGRAL_JOIN];
    ALL_TAC] THEN
  ABBREV_TAC `A' = (--) o (A:real^1->complex)` THEN
  SUBGOAL_THEN
   `valid_path A' /\
    pathstart A' = complex(&0,R) /\
    pathfinish A' = complex(&0,--R) /\
    ~(Cx(&0) IN path_image A') /\
    &0 < Re(winding_number(A',Cx(&0)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "A'" THEN
    ASM_SIMP_TAC[VALID_PATH_NEGATEPATH; PATHSTART_NEGATEPATH;
                 PATHFINISH_NEGATEPATH; WINDING_NUMBER_NEGATEPATH;
                 PATH_IMAGE_NEGATEPATH] THEN
    REWRITE_TAC[IN_IMAGE; COMPLEX_RING `Cx(&0) = --x <=> x = Cx(&0)`] THEN
    ASM_REWRITE_TAC[UNWIND_THM2] THEN
    SIMP_TAC[COMPLEX_EQ; RE_NEG; IM_NEG; RE; IM; REAL_NEG_0; REAL_NEG_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `valid_path(A ++ A') /\
    pathstart(A ++ A') = complex(&0,--R) /\
    pathfinish(A ++ A') = complex(&0,--R) /\
    ~(Cx(&0) IN path_image(A ++ A')) /\
    path_image(A ++ A') = path_image A UNION path_image A'`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[VALID_PATH_JOIN; PATHSTART_JOIN; PATHFINISH_JOIN; IN_UNION;
                 PATH_IMAGE_JOIN; VALID_PATH_IMP_PATH];
    ALL_TAC] THEN
  SUBGOAL_THEN `path_image A' SUBSET {z | Re z <= &0 /\ norm z = R}`
  ASSUME_TAC THENL
   [EXPAND_TAC "A'" THEN REWRITE_TAC[path_image; IMAGE_o; SUBSET] THEN
    ONCE_REWRITE_TAC[FORALL_IN_IMAGE] THEN REWRITE_TAC[GSYM path_image] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (SET_RULE
     `s SUBSET t ==> (!x. x IN t ==> P x) ==> (!x. x IN s ==> P x)`)) THEN
    REWRITE_TAC[IN_ELIM_THM; RE_NEG; NORM_NEG] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `winding_number(A++A',Cx(&0)) = Cx(&1)` ASSUME_TAC THENL
   [MATCH_MP_TAC WINDING_NUMBER_EQ_1 THEN
    ASM_SIMP_TAC[VALID_PATH_IMP_PATH; IN_UNION;
                 VALID_PATH_JOIN; PATHSTART_JOIN; PATHFINISH_JOIN;
                 WINDING_NUMBER_JOIN; REAL_LT_ADD; RE_ADD] THEN
    MATCH_MP_TAC(REAL_ARITH `x < &1 /\ y < &1 ==> x + y < &2`) THEN
    CONJ_TAC THEN MATCH_MP_TAC WINDING_NUMBER_LT_1 THENL
     [EXISTS_TAC `--Cx(&1)`; EXISTS_TAC `Cx(&1)`] THEN
    ASM_SIMP_TAC[] THEN (CONJ_TAC THENL [CONV_TAC COMPLEX_FIELD; ALL_TAC]) THEN
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (SET_RULE
     `s SUBSET t ==> ~(x IN t) ==> ~(x IN s)`)) THEN
    REWRITE_TAC[COMPLEX_ADD_LID; COMPLEX_SUB_RZERO; IN_ELIM_THM] THEN
    REWRITE_TAC[COMPLEX_MUL_RNEG; GSYM CX_MUL; RE_CX; IM_CX; RE_NEG] THEN
    REWRITE_TAC[NORM_NEG; COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
    UNDISCH_TAC `&0 < t` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. S_N (w + z) * Cx (&N) cpow z * (Cx (&1) + z pow 2 * inv (Cx R pow 2)))
    holomorphic_on (:complex)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM(ASSUME
       `!w. vsum (1..N) (\n. a n / Cx (&n) cpow w) = S_N w`)] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN
      REWRITE_TAC[IN_NUMSEG; FINITE_NUMSEG] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_DIV;
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL] THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_CPOW_RIGHT; HOLOMORPHIC_ON_ID; CPOW_EQ_0;
          HOLOMORPHIC_ON_CONST; REAL_OF_NUM_EQ; HOLOMORPHIC_ON_MUL;
          ARITH_RULE `~(n = 0) <=> 1 <= n`;
          HOLOMORPHIC_ON_ADD; HOLOMORPHIC_ON_POW; CX_INJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\z. S_N(w + z) * Cx(&N) cpow z * (Cx(&1) / z + z / Cx(R) pow 2))
    has_path_integral (Cx(&2) * Cx pi * ii * S_N(w))) (A ++ A')`
  MP_TAC THENL
   [MP_TAC(ISPECL
     [`\z. S_N(w + z) * Cx(&N) cpow z * (Cx(&1) + z pow 2 / Cx(R) pow 2)`;
      `cball(Cx(&0),R)`;
      `A ++ A':real^1->complex`;
      `Cx(&0)`]
      CAUCHY_INTEGRAL_FORMULA_CONVEX_SIMPLE) THEN
    ASM_REWRITE_TAC[CONVEX_CBALL; INTERIOR_CBALL; CENTRE_IN_BALL] THEN
    ASM_REWRITE_TAC[COMPLEX_SUB_RZERO; COMPLEX_MUL_LID; CPOW_N] THEN
    ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; complex_div] THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID; complex_pow] THEN
    REWRITE_TAC[COMPLEX_RING `Cx(&1) + Cx(&0) pow 2 * z = Cx(&1)`] THEN
    REWRITE_TAC[COMPLEX_MUL_RID] THEN ANTS_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] HAS_PATH_INTEGRAL_EQ) THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      ASM_CASES_TAC `z = Cx(&0)` THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `~(z = Cx(&0))` THEN REWRITE_TAC[] THEN
      ABBREV_TAC `wever = inv(Cx R pow 2)` THEN CONV_TAC COMPLEX_FIELD] THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[HOLOMORPHIC_ON_SUBSET; SUBSET_UNIV]; ALL_TAC] THEN
    ASM_REWRITE_TAC[UNION_SUBSET] THEN CONJ_TAC THEN  MATCH_MP_TAC(SET_RULE
     `~(x IN s) /\ s SUBSET t ==> s SUBSET (t DELETE x)`) THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
     (REWRITE_RULE[IMP_CONJ] SUBSET_TRANS)) THEN
    SIMP_TAC[SUBSET; IN_ELIM_THM; IN_CBALL; dist; COMPLEX_SUB_LZERO;
             NORM_NEG] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_PATH_INTEGRAL_INTEGRABLE) THEN
  ASM_SIMP_TAC[PATH_INTEGRABLE_JOIN; IMP_CONJ] THEN
  REWRITE_TAC[path_integrable_on] THEN
  DISCH_THEN(X_CHOOSE_THEN `integral_sA:complex` (LABEL_TAC "sA")) THEN
  DISCH_THEN(X_CHOOSE_THEN `integral_sA':complex` (LABEL_TAC "sA'")) THEN
  SUBGOAL_THEN
   `integral_sA + integral_sA' = Cx(&2) * Cx pi * ii * S_N(w:complex)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_PATH_INTEGRAL_UNIQUE THEN MAP_EVERY EXISTS_TAC
     [`\z. S_N(w + z) * Cx(&N) cpow z * (Cx(&1) / z + z / Cx R pow 2)`;
      `A ++ A':real^1->complex`] THEN
    ASM_SIMP_TAC[HAS_PATH_INTEGRAL_JOIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\z. S_N(w - z) * Cx (&N) cpow (--z) * (Cx (&1) / z + z / Cx R pow 2))
     has_path_integral integral_sA') A`
  (LABEL_TAC "s'A") THENL
   [SUBGOAL_THEN `(A:real^1->complex) = (--) o (--) o A` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_DEF; COMPLEX_NEG_NEG]; ALL_TAC] THEN
    MATCH_MP_TAC HAS_PATH_INTEGRAL_NEGATEPATH THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC (RATOR_CONV o LAND_CONV o ABS_CONV)
     [GSYM COMPLEX_NEG_NEG] THEN
    MATCH_MP_TAC HAS_PATH_INTEGRAL_NEG THEN
    REMOVE_THEN "sA'" MP_TAC THEN MATCH_MP_TAC EQ_IMP THEN
    AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; COMPLEX_SUB_RNEG; COMPLEX_NEG_NEG] THEN
    REWRITE_TAC[complex_div; COMPLEX_INV_NEG; COMPLEX_MUL_LID] THEN
    REWRITE_TAC[GSYM COMPLEX_NEG_ADD; COMPLEX_MUL_LNEG; COMPLEX_MUL_RNEG] THEN
    REWRITE_TAC[COMPLEX_NEG_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. r_N(w + z) * Cx(&N) cpow z * (Cx(&1) / z + z / Cx(R) pow 2))
    path_integrable_on A`
  MP_TAC THENL
   [REWRITE_TAC[GSYM(ASSUME `!w. (f:complex->complex) w - S_N w = r_N w`)] THEN
    REWRITE_TAC[COMPLEX_SUB_RDISTRIB] THEN
    MATCH_MP_TAC PATH_INTEGRABLE_SUB THEN
    REWRITE_TAC[path_integrable_on] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[path_integrable_on; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `integral_rA:complex` THEN DISCH_THEN(LABEL_TAC "rA") THEN
  SUBGOAL_THEN `integral_fA - integral_sA:complex = integral_rA`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_PATH_INTEGRAL_UNIQUE THEN MAP_EVERY EXISTS_TAC
     [`\z. r_N(w + z) * Cx(&N) cpow z * (Cx(&1) / z + z / Cx R pow 2)`;
      `A:real^1->complex`] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM(ASSUME `!w. (f:complex->complex) w - S_N w = r_N w`)] THEN
    REWRITE_TAC[COMPLEX_SUB_RDISTRIB] THEN
    MATCH_MP_TAC HAS_PATH_INTEGRAL_SUB THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `r_N(w:complex) = ((integral_rA - integral_sA') + integral_fB) /
                      (Cx(&2) * Cx(pi) * ii)`
  SUBST1_TAC THENL
   [SIMP_TAC[COMPLEX_FIELD `~(z = Cx(&0)) ==> (x = y / z <=> z * x = y)`;
             CX_2PII_NZ] THEN
    REWRITE_TAC[GSYM(ASSUME `!w. (f:complex->complex) w - S_N w = r_N w`)] THEN
    REWRITE_TAC[COMPLEX_SUB_LDISTRIB; GSYM COMPLEX_MUL_ASSOC] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    SIMPLE_COMPLEX_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_MUL; COMPLEX_NORM_CX;
              COMPLEX_NORM_II; REAL_MUL_RID; REAL_ABS_PI; REAL_ABS_NUM] THEN
  SIMP_TAC[REAL_LT_LDIV_EQ; PI_POS; REAL_ARITH `&0 < &2 * p <=> &0 < p`] THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC `&4 * pi / R + &2 * pi / &N +
              &6 * M * R / (d * exp(d * log(&N))) +
              &4 * M / (R * log(&N)) pow 2` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC(REAL_ARITH
     `&4 * pi / R <= &4 * pi * (e / &3) /\
      y < &2 / &3 * e * pi
      ==> &4 * pi / R + y < e * &2 * pi`) THEN
    ASM_SIMP_TAC[REAL_ARITH `abs x < e ==> x < e`] THEN
    SIMP_TAC[real_div; REAL_LE_LMUL_EQ; REAL_OF_NUM_LT; ARITH; PI_POS] THEN
    REWRITE_TAC[GSYM real_div] THEN
    ONCE_REWRITE_TAC[GSYM REAL_INV_DIV] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_OF_NUM_LT; ARITH] THEN
    EXPAND_TAC "R" THEN REAL_ARITH_TAC] THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm(x) <= &2 * a /\ norm(y) <= &2 * a + b /\ norm(z) <= c
    ==> norm(x - y + z) <= &4 * a + b + c`) THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\z. r_N(w + z) * Cx(&N) cpow z * (Cx(&1) / z + z / Cx R pow 2)`;
      `integral_rA:complex`; `Cx(&0)`; `R:real`; `--(pi / &2)`; `pi / &2`;
      `&2 / R pow 2`;
      `{complex(&0,R),complex(&0,--R)}`]
     HAS_PATH_INTEGRAL_BOUND_PARTCIRCLEPATH_STRONG) THEN
    ASM_REWRITE_TAC[FINITE_INSERT; FINITE_RULES] THEN
    ASM_SIMP_TAC[REAL_POW_LT; REAL_LE_DIV; REAL_POS; REAL_LT_IMP_LE] THEN
    REWRITE_TAC[REAL_ARITH `p / &2 - --(p / &2) = p`; PI_POS_LE;
                REAL_ARITH `--(p / &2) <= (p / &2) <=> &0 <= p`] THEN
    ASM_SIMP_TAC[REAL_FIELD `~(r = &0) ==> &2 / r pow 2 * r * x = &2 * x / r`;
                 REAL_LT_IMP_NZ] THEN
    DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `z:complex` THEN
    REWRITE_TAC[IN_DIFF; IN_INSERT; NOT_IN_EMPTY; DE_MORGAN_THM] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `norm(z) = R /\ &0 < Re z` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `path_image A SUBSET {z | Re z >= &0 /\ norm z = R}` THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; real_ge] THEN
      DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_SIMP_TAC[REAL_LT_LE] THEN
      REWRITE_TAC[NORM_EQ_SQUARE; DOT_SQUARE_NORM; COMPLEX_SQNORM] THEN
      ASM_CASES_TAC `Re z = &0` THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
      REWRITE_TAC[REAL_RING
       `&0 pow 2 + x pow 2 = y pow 2 <=> x = y \/ x = --y`] THEN
      REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN
      UNDISCH_TAC `~(z = complex(&0,--R))` THEN
      UNDISCH_TAC `~(z = complex(&0,R))` THEN
      ASM_REWRITE_TAC[COMPLEX_EQ; RE; IM] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&1 / (Re z * exp(Re z * log(&N))) *
                exp(Re z * log(&N)) * (&2 * abs(Re z) / R pow 2)` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      ASM_SIMP_TAC[REAL_ARITH `&0 < z ==> abs z = z`] THEN
      ASM_SIMP_TAC[REAL_EXP_NZ; REAL_LE_REFL; REAL_FIELD
       `&0 < z /\ ~(e = &0)
        ==> &1 / (z * e) * e * &2 * z / R pow 2 = &2 / R pow 2`]] THEN
    ONCE_REWRITE_TAC[COMPLEX_NORM_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[NORM_POS_LE] THEN CONJ_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[COMPLEX_NORM_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[NORM_POS_LE; REAL_LE_REFL; NORM_CPOW_REAL; BOUND_LEMMA_1;
                   REAL_CX; RE_CX; REAL_OF_NUM_LT; LT_NZ]] THEN
    MATCH_MP_TAC(ISPEC `sequentially` LIM_NORM_UBOUND) THEN
    EXISTS_TAC
     `\n. vsum(1..n) (\n. a n / Cx (&n) cpow (w + z)) - S_N(w + z)` THEN
    REWRITE_TAC[EVENTUALLY_SEQUENTIALLY; TRIVIAL_LIMIT_SEQUENTIALLY] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM(ASSUME
       `!w. (f:complex->complex) w - S_N w = r_N w`)] THEN
      MATCH_MP_TAC LIM_SUB THEN REWRITE_TAC[LIM_CONST] THEN
      MP_TAC(SPEC `w + z:complex` (ASSUME
      `!z. Re z > &1 ==> ((\n. a n / Cx(&n) cpow z) sums f z) (from 1)`)) THEN
      SIMP_TAC[RE_ADD; REAL_ARITH `&0 < z ==> &1 + z > &1`;
               ASSUME `Re w = &1`; ASSUME `&0 < Re z`] THEN
      REWRITE_TAC[sums; FROM_INTER_NUMSEG];
      ALL_TAC] THEN
    EXISTS_TAC `N + 1` THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM(ASSUME
     `!w. vsum (1..N) (\n. a n / Cx (&n) cpow w) = S_N w`)] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `norm(vsum(N+1..n) (\n. a n / Cx(&n) cpow (w + z)))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC BOUND_LEMMA_4 THEN ASM_SIMP_TAC[REAL_LE_REFL] THEN
      ASM_REWRITE_TAC[ARITH_RULE `1 <= N <=> ~(N = 0)`]] THEN
    MATCH_MP_TAC(NORM_ARITH `y + z = x ==> norm(x - y) <= norm(z)`) THEN
    MP_TAC(SPECL [`1`; `N:num`; `n:num`] NUMSEG_COMBINE_R) THEN
    ANTS_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`~(N = 0)`; `N + 1 <= n`] THEN ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC VSUM_UNION THEN
    REWRITE_TAC[FINITE_NUMSEG; DISJOINT_NUMSEG] THEN ARITH_TAC;

    MP_TAC(ISPECL
     [`\z. S_N(w - z) * Cx(&N) cpow (--z) * (Cx(&1) / z + z / Cx R pow 2)`;
      `integral_sA':complex`; `Cx(&0)`; `R:real`; `--(pi / &2)`; `pi / &2`;
      `&2 / R pow 2 + &2 / (&N * R)`;
      `{complex(&0,R),complex(&0,--R)}`]
     HAS_PATH_INTEGRAL_BOUND_PARTCIRCLEPATH_STRONG) THEN
    ASM_SIMP_TAC[REAL_OF_NUM_EQ; REAL_FIELD
     `&0 < R /\ ~(N = &0)
      ==> (&2 / R pow 2 + &2 / (N * R)) * R * (p / &2 - --(p / &2)) =
          &2 * p / R + &2 * p / N`] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[FINITE_INSERT; FINITE_RULES] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_ADD THEN
      ASM_SIMP_TAC[REAL_POW_LE; REAL_LE_DIV; REAL_LE_MUL; REAL_POS;
                   REAL_LT_IMP_LE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[PI_POS; REAL_ARITH `&0 < x ==> --(x / &2) <= x / &2`] THEN
    X_GEN_TAC `z:complex` THEN
    REWRITE_TAC[IN_DIFF; IN_INSERT; NOT_IN_EMPTY; DE_MORGAN_THM] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `norm(z) = R /\ &0 < Re z` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `path_image A SUBSET {z | Re z >= &0 /\ norm z = R}` THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; real_ge] THEN
      DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_SIMP_TAC[REAL_LT_LE] THEN
      REWRITE_TAC[NORM_EQ_SQUARE; DOT_SQUARE_NORM; COMPLEX_SQNORM] THEN
      ASM_CASES_TAC `Re z = &0` THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
      REWRITE_TAC[REAL_RING
       `&0 pow 2 + x pow 2 = y pow 2 <=> x = y \/ x = --y`] THEN
      REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN
      UNDISCH_TAC `~(z = complex(&0,--R))` THEN
      UNDISCH_TAC `~(z = complex(&0,R))` THEN
      ASM_REWRITE_TAC[COMPLEX_EQ; RE; IM] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(exp (Re z * log (&N)) * (&1 / &N + &1 / Re z)) *
                inv(exp(Re z * log(&N))) * (&2 * abs(Re z) / R pow 2)` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      ASM_SIMP_TAC[REAL_ARITH `&0 < z ==> abs z = z`] THEN
      ASM_SIMP_TAC[REAL_EXP_NZ; REAL_FIELD
       `~(e = &0) ==> (e * x) * inv(e) * y = x * y`] THEN
      ASM_SIMP_TAC[REAL_FIELD
       `&0 < x ==> (n + &1 / x) * &2 * x / y = &2 / y + &2 * x * n / y`] THEN
      REWRITE_TAC[REAL_LE_LADD] THEN
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LT_MUL; REAL_OF_NUM_LT; LT_NZ;
       REAL_FIELD `&0 < n /\ &0 < r
                   ==> (&2 * z * &1 / n / r pow 2) * n * r = &2 * z / r`] THEN
      MATCH_MP_TAC(REAL_ARITH `x <= &1 ==> &2 * x <= &2`) THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
      MP_TAC(SPEC `z:complex` COMPLEX_NORM_GE_RE_IM) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC] THEN
    ONCE_REWRITE_TAC[COMPLEX_NORM_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[NORM_POS_LE] THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM(ASSUME
       `!w. vsum (1..N) (\n. a n / Cx (&n) cpow w) = S_N w`)] THEN
      MATCH_MP_TAC BOUND_LEMMA_3 THEN
      ASM_REWRITE_TAC[REAL_LE_REFL; ARITH_RULE `1 <= N <=> ~(N = 0)`];
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[NORM_POS_LE; REAL_LE_REFL; NORM_CPOW_REAL; BOUND_LEMMA_1;
                 REAL_CX; RE_CX; REAL_OF_NUM_LT; LT_NZ] THEN
    REWRITE_TAC[RE_NEG; REAL_MUL_LNEG; REAL_EXP_NEG; REAL_LE_REFL];

    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. f(w + z) * Cx(&N) cpow z * (Cx(&1) / z + z / Cx R pow 2))
    path_integrable_on B`
  MP_TAC THENL
   [ASM_MESON_TAC[path_integrable_on]; ALL_TAC] THEN
  EXPAND_TAC "B" THEN
  SIMP_TAC[PATH_INTEGRABLE_JOIN; VALID_PATH_JOIN; PATHSTART_JOIN;
           PATHFINISH_JOIN; VALID_PATH_LINEPATH; PATHSTART_LINEPATH;
           PATHFINISH_LINEPATH] THEN
  REWRITE_TAC[path_integrable_on; IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `integral_fC:complex` THEN DISCH_TAC THEN
  X_GEN_TAC `integral_fD:complex` THEN DISCH_TAC THEN
  X_GEN_TAC `integral_fC':complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `integral_fB:complex = integral_fC + integral_fD + integral_fC'`
  SUBST1_TAC THENL
   [MATCH_MP_TAC HAS_PATH_INTEGRAL_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`\z. f(w + z) * Cx(&N) cpow z * (Cx(&1) / z + z / Cx R pow 2)`;
      `B:real^1->complex`] THEN
    ASM_SIMP_TAC[] THEN EXPAND_TAC "B" THEN
    REPEAT(MATCH_MP_TAC HAS_PATH_INTEGRAL_JOIN THEN
           ASM_SIMP_TAC[VALID_PATH_JOIN; PATHSTART_JOIN; PATHFINISH_LINEPATH;
             PATHFINISH_JOIN; VALID_PATH_LINEPATH; PATHSTART_LINEPATH]);
    ALL_TAC] THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm(y) <= a /\ norm(x) <= &2 * b /\ norm(z) <= &2 * b
    ==> norm(x + y + z) <= a + &4 * b`) THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL
     [`\z. f(w + z) * Cx(&N) cpow z * (Cx(&1) / z + z / Cx R pow 2)`;
      `integral_fD:complex`;
      `complex (--d,R)`; `complex (--d,--R)`;
      `M * inv(exp(d * log(&N))) * &3 / d`]
     HAS_PATH_INTEGRAL_BOUND_LINEPATH) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ALL_TAC;
      SUBGOAL_THEN `complex (--d,--R) - complex (--d,R) =
                    Cx(&2) * ii * Cx(--R)`
      SUBST1_TAC THENL
       [REWRITE_TAC[COMPLEX_EQ; RE_SUB; IM_SUB; RE_MUL_CX; IM_MUL_CX;
                    RE_CX; IM_CX; RE_MUL_II; IM_MUL_II; RE; IM] THEN
        REAL_ARITH_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `a = b ==> x <= a ==> x <= b`) THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; COMPLEX_NORM_II] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 < R ==> abs(--R) = R`; REAL_ABS_NUM] THEN
      CONV_TAC REAL_FIELD] THEN
    CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_INV_EQ; REAL_EXP_POS_LE;
                   REAL_LE_DIV; REAL_POS];
      ALL_TAC] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `Re z = --d` ASSUME_TAC THENL
     [UNDISCH_TAC `z IN segment[complex(--d,R),complex(--d,--R)]` THEN
      REWRITE_TAC[segment; IN_ELIM_THM] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[RE_CMUL; RE_ADD; RE] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `segment[complex(--d,R),complex(--d,--R)] SUBSET
                       {z | abs(Im z) <= R}`
    MP_TAC THENL
     [REWRITE_TAC[SEGMENT_CONVEX_HULL] THEN MATCH_MP_TAC HULL_MINIMAL THEN
      REWRITE_TAC[REAL_ARITH `abs(x) <= r <=> x >= --r /\ x <= r`] THEN
      SIMP_TAC[SET_RULE `{x | P x /\ Q x} = {x | P x} INTER {x | Q x}`;
          CONVEX_INTER; CONVEX_HALFSPACE_IM_LE; CONVEX_HALFSPACE_IM_GE] THEN
      REWRITE_TAC[SET_RULE `{a,b} SUBSET s <=> a IN s /\ b IN s`] THEN
      REWRITE_TAC[IN_ELIM_THM; IN_INTER; IM] THEN
      UNDISCH_TAC `&0 < R` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC[COMPLEX_NORM_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[NORM_POS_LE] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[real_ge; REAL_LE_REFL] THEN
      MAP_EVERY UNDISCH_TAC [`&0 < R`; `&0 < d`] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[COMPLEX_NORM_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[NORM_POS_LE] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[CPOW_REAL_REAL; NORM_CPOW_REAL; REAL_CX; RE_CX;
                   REAL_OF_NUM_LT; LT_NZ] THEN
      REWRITE_TAC[REAL_MUL_LNEG; REAL_EXP_NEG; REAL_LE_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(z = Cx(&0))` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `Re z = --d` THEN
      ASM_REWRITE_TAC[RE_CX] THEN UNDISCH_TAC `&0 < d` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[CX_INJ; REAL_LT_IMP_NZ; COMPLEX_FIELD
     `~(z = Cx(&0)) /\ ~(R = Cx(&0))
      ==> Cx(&1) / z + z / R pow 2 =
          (Cx(&1) + (z / R) pow 2) * inv(z)`] THEN
    ONCE_REWRITE_TAC[COMPLEX_NORM_MUL] THEN REWRITE_TAC[real_div] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(NORM_ARITH
       `norm(i) = &1 /\ norm(z) <= &2 ==> norm(i + z) <= &3`) THEN
      REWRITE_TAC[COMPLEX_NORM_CX; COMPLEX_NORM_POW; REAL_ABS_NUM] THEN
      REWRITE_TAC[COMPLEX_NORM_DIV; REAL_POW_DIV] THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ; COMPLEX_NORM_NZ; REAL_POW_LT;
                   CX_INJ; REAL_LT_IMP_NZ] THEN
      REWRITE_TAC[COMPLEX_NORM_CX; REAL_POW2_ABS] THEN
      ASM_REWRITE_TAC[COMPLEX_SQNORM] THEN
      MATCH_MP_TAC(REAL_ARITH
       `d pow 2 <= R pow 2 /\ i pow 2 <= R pow 2
        ==> --d pow 2 + i pow 2 <= &2 * R pow 2`) THEN
      ONCE_REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS] THEN
      MAP_EVERY UNDISCH_TAC
       [`&0 < d`; `&0 < R`; `d <= R`; `abs(Im z) <= R`] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_NORM_INV] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `abs(Re z)` THEN REWRITE_TAC[COMPLEX_NORM_GE_RE_IM] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\z. --(inv(clog(Cx(&N)) pow 2)) * (Cx(&1) + z * clog(Cx(&N))) *
         Cx(&N) cpow (--z)`;
    `\z. z * Cx(&N) cpow (--z)`;
    `linepath(Cx(&0),Cx(d))`;
    `(:complex)`] PATH_INTEGRAL_PRIMITIVE) THEN
  REWRITE_TAC[VALID_PATH_LINEPATH; SUBSET_UNIV; IN_UNIV] THEN ANTS_TAC THENL
   [X_GEN_TAC `z:complex` THEN COMPLEX_DIFF_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_ADD_LID; COMPLEX_MUL_LNEG] THEN
    ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ] THEN
    SUBGOAL_THEN `~(clog(Cx(&N)) = Cx(&0))` MP_TAC THENL
     [ALL_TAC; CONV_TAC COMPLEX_FIELD] THEN
    ASM_SIMP_TAC[GSYM CX_LOG; REAL_OF_NUM_LT; LT_NZ; CX_INJ] THEN
    MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC LOG_POS_LT THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LT];
    ALL_TAC] THEN
  REWRITE_TAC[PATHSTART_LINEPATH; PATHFINISH_LINEPATH] THEN
  REWRITE_TAC[COMPLEX_NEG_0; COMPLEX_MUL_LID; COMPLEX_MUL_LZERO;
              COMPLEX_ADD_RID] THEN
  REWRITE_TAC[COMPLEX_RING
   `--x * y - --x * z:complex = x * (z - y)`] THEN
  ASM_REWRITE_TAC[CPOW_N; CX_INJ; REAL_OF_NUM_EQ; complex_pow] THEN
  ASM_SIMP_TAC[CPOW_NEG; CPOW_REAL_REAL; REAL_CX; RE_CX; REAL_OF_NUM_LT;
               LT_NZ; GSYM CX_LOG; GSYM CX_MUL; GSYM CX_INV;
               GSYM CX_ADD; GSYM CX_SUB; GSYM CX_POW] THEN
  REWRITE_TAC[REAL_ARITH `&1 - (&1 + d) = --d`] THEN
  ABBREV_TAC
   `integral_bound =
    inv(log(&N) pow 2) *
    (&1 - (&1 + d * log(&N)) * inv(exp(d * log (&N))))` THEN
  SUBGOAL_THEN
   `&0 <= integral_bound /\ integral_bound <= inv(log(&N) pow 2)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "integral_bound" THEN
    ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM REAL_MUL_LID] THEN
    ASM_SIMP_TAC[GSYM real_div; REAL_LE_DIV2_EQ; REAL_LE_RDIV_EQ;
                 REAL_POW_LT; LOG_POS_LT; REAL_OF_NUM_LT] THEN
    REWRITE_TAC[REAL_ARITH `&0 * x <= &1 - y /\ &1 - y <= &1 <=>
                            &0 <= y /\ y <= &1`] THEN
    SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ; REAL_EXP_POS_LT] THEN
    REWRITE_TAC[REAL_MUL_LID; REAL_MUL_LZERO] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_POS];
      REWRITE_TAC[REAL_EXP_LE_X]] THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE; LOG_POS_LT; REAL_OF_NUM_LT];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_PATH_INTEGRAL_COMPLEX_LMUL) THEN
  DISCH_THEN(MP_TAC o SPEC `Cx(&2) * Cx(M) / Cx(R) pow 2`) THEN
  DISCH_THEN(fun th -> CONJ_TAC THEN MP_TAC th) THENL
   [UNDISCH_TAC
     `((\z. f(w + z) * Cx(&N) cpow z * (Cx(&1) / z + z / Cx R pow 2))
       has_path_integral integral_fC)
       (linepath (complex (&0,R),complex (--d,R)))`;
    UNDISCH_TAC
     `((\z. f(w + z) * Cx(&N) cpow z * (Cx(&1) / z + z / Cx R pow 2))
       has_path_integral integral_fC')
      (linepath (complex(--d,--R),complex(&0,--R)))`] THEN
  REWRITE_TAC[HAS_PATH_INTEGRAL; VECTOR_DERIVATIVE_LINEPATH_AT] THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o C CONJ (ARITH_RULE `~(-- &1 = &0)`)) THEN
    DISCH_THEN(MP_TAC o SPEC `vec 1:real^1` o
      MATCH_MP HAS_INTEGRAL_AFFINITY) THEN
    REWRITE_TAC[IMAGE_AFFINITY_INTERVAL] THEN
    REWRITE_TAC[INTERVAL_EQ_EMPTY_1; DROP_VEC] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[VECTOR_MUL_LID; VECTOR_MUL_LNEG; VECTOR_NEG_0;
                VECTOR_ADD_LID; VECTOR_NEG_NEG; REAL_POW_ONE; REAL_INV_1] THEN
    REWRITE_TAC[VECTOR_ARITH `--x + y:real^1 = y - x`; VECTOR_SUB_REFL]] THEN
  (SUBGOAL_THEN
    `(!x. linepath(complex (&0,R),complex (--d,R)) x =
          ii * Cx(R) - Cx(d * drop x)) /\
     (!x. linepath(Cx (&0),Cx d) x = Cx(d * drop x)) /\
     (complex(--d,R) - complex(&0,R) = --Cx(d)) /\
     (!x. linepath(complex (--d,--R),complex(&0,--R)) (vec 1 - x) =
          --ii * Cx(R) - Cx(d * drop x)) /\
     (complex(&0,--R) - complex(--d,--R) = Cx(d))`
    (fun th -> REWRITE_TAC[th])
   THENL
    [REWRITE_TAC[linepath; COMPLEX_EQ; IM_CMUL; RE_CMUL; IM; RE; RE_SUB;
                 IM_SUB; IM_ADD; RE_ADD; RE_MUL_II; IM_MUL_II; RE_MUL_CX;
                 RE_II; IM_II; IM_MUL_CX; IM_CX; RE_CX; RE_NEG; IM_NEG;
                 DROP_SUB; DROP_VEC] THEN
     REAL_ARITH_TAC;
     ALL_TAC] THEN
   REWRITE_TAC[IMP_IMP] THEN DISCH_THEN(MP_TAC o MATCH_MP
    (ONCE_REWRITE_RULE[TAUT `a /\ b /\ c /\ d /\ e ==> f <=>
                             c /\ d ==> a /\ b /\ e ==> f`]
       HAS_INTEGRAL_NORM_BOUND_INTEGRAL_COMPONENT)) THEN
   DISCH_THEN(MP_TAC o SPEC `1`) THEN REWRITE_TAC[GSYM RE_DEF] THEN
   ANTS_TAC THENL
    [ALL_TAC;
     MATCH_MP_TAC(REAL_ARITH `a <= b ==> x <= a ==> x <= b`) THEN
     REWRITE_TAC[GSYM CX_POW; GSYM CX_MUL; GSYM CX_DIV; RE_CX] THEN
     REWRITE_TAC[real_div; GSYM REAL_POW_INV; REAL_POW_MUL; REAL_INV_MUL] THEN
     MATCH_MP_TAC(REAL_ARITH
      `&0 <= (M * R) * (b - i) ==> (&2 * M * R) * i <= &2 * M * R * b`) THEN
     MATCH_MP_TAC REAL_LE_MUL THEN
     ASM_SIMP_TAC[REAL_SUB_LE; REAL_LE_MUL; REAL_POW_LE; REAL_LE_INV_EQ;
                  REAL_LT_IMP_LE] THEN
     ASM_REWRITE_TAC[REAL_POW_INV]] THEN
   REWRITE_TAC[DIMINDEX_2; ARITH] THEN
   REWRITE_TAC[IN_INTERVAL_1; GSYM FORALL_DROP; DROP_VEC] THEN
   X_GEN_TAC `x:real` THEN STRIP_TAC THEN
   REWRITE_TAC[COMPLEX_NORM_MUL] THEN
   ASM_SIMP_TAC[NORM_CPOW_REAL; REAL_CX; RE_CX; REAL_OF_NUM_LT;
                CPOW_REAL_REAL; LT_NZ] THEN
   REWRITE_TAC[RE_MUL_II; RE_NEG; RE_II; RE_MUL_CX; RE_SUB; RE_CX; IM_CX] THEN
   REWRITE_TAC[REAL_MUL_LZERO; REAL_NEG_0; COMPLEX_SUB_RZERO;
               REAL_ARITH `&0 - d * x = --(d * x)`] THEN
   GEN_REWRITE_TAC (RAND_CONV o TOP_DEPTH_CONV)
    [GSYM CX_MUL; GSYM CX_INV; GSYM CX_POW; GSYM CX_DIV; RE_CX] THEN
   REWRITE_TAC[NORM_NEG; COMPLEX_NORM_CX] THEN
   ASM_SIMP_TAC[REAL_ARITH `&0 < d ==> abs d = d`; REAL_LE_RMUL_EQ;
                REAL_MUL_ASSOC] THEN
   GEN_REWRITE_TAC LAND_CONV
    [REAL_ARITH `(a * b) * c:real = (a * c) * b`] THEN
   REWRITE_TAC[GSYM REAL_EXP_NEG; REAL_MUL_LNEG] THEN
   ASM_SIMP_TAC[REAL_LE_RMUL_EQ; REAL_EXP_POS_LT] THEN
   REWRITE_TAC[real_div; GSYM REAL_MUL_ASSOC] THEN
   ONCE_REWRITE_TAC[REAL_ARITH
    `&2 * M * r * d * x = M * (&2 * (d * x) * r)`] THEN
   MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE; GSYM real_div] THEN
   CONJ_TAC THENL
    [FIRST_X_ASSUM MATCH_MP_TAC THEN
     REWRITE_TAC[RE_MUL_II; IM_MUL_II; RE_SUB; IM_SUB; RE_CX; IM_CX;
                 COMPLEX_MUL_LNEG; RE_NEG; IM_NEG] THEN
     SUBGOAL_THEN `&0 <= d * x /\ d * x <= d * &1` MP_TAC THENL
      [ALL_TAC;
       MAP_EVERY UNDISCH_TAC [`&0 < d`; `d <= R`] THEN REAL_ARITH_TAC] THEN
     ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE; REAL_LE_LMUL_EQ];
     ALL_TAC] THEN
   MATCH_MP_TAC BOUND_LEMMA_2 THEN
   ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_MUL] THEN
   REWRITE_TAC[RE_MUL_II; IM_MUL_II; RE_SUB; IM_SUB; RE_CX; IM_CX;
               COMPLEX_MUL_LNEG; RE_NEG; IM_NEG] THEN
   UNDISCH_TAC `&0 < R` THEN REAL_ARITH_TAC));;

(* ------------------------------------------------------------------------- *)
(* The application is to any bounded a_n, not |a_n| <= 1, so...              *)
(* ------------------------------------------------------------------------- *)

let NEWMAN_INGHAM_THEOREM_BOUND = prove
 (`!f a b. &0 < b /\
           (!n. 1 <= n ==> norm(a(n)) <= b) /\
           f analytic_on {z | Re(z) >= &1} /\
           (!z. Re(z) > &1 ==> ((\n. a(n) / Cx(&n) cpow z) sums (f z)) (from 1))
           ==> !z. Re(z) >= &1
                   ==> ((\n. a(n) / Cx(&n) cpow z) sums (f z)) (from 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\z:complex. inv(Cx(b)) * f z`;
                 `\n:num. inv(Cx(b)) * a n`]
                NEWMAN_INGHAM_THEOREM) THEN
  ASM_SIMP_TAC[ANALYTIC_ON_MUL; ANALYTIC_ON_CONST] THEN
  REWRITE_TAC[complex_div; GSYM COMPLEX_MUL_ASSOC] THEN
  REWRITE_TAC[GSYM complex_div] THEN ASM_SIMP_TAC[SERIES_COMPLEX_LMUL] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_INV] THEN
  REWRITE_TAC[GSYM(ONCE_REWRITE_RULE[REAL_MUL_SYM] real_div)] THEN
  ASM_SIMP_TAC[COMPLEX_NORM_CX; REAL_ARITH `&0 < b ==> abs b = b`;
               REAL_LE_LDIV_EQ; REAL_MUL_LID] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:complex` THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `Cx b` o MATCH_MP SERIES_COMPLEX_LMUL) THEN
  ASM_SIMP_TAC[complex_div; COMPLEX_MUL_ASSOC; COMPLEX_MUL_RINV;
               CX_INJ; REAL_LT_IMP_NZ; COMPLEX_MUL_LID]);;

let NEWMAN_INGHAM_THEOREM_STRONG = Miz3_inline.prove
 (`!f a b. (!n. 1 <= n ==> norm(a(n)) <= b) /\
           f analytic_on {z | Re(z) >= &1} /\
           (!z. Re(z) > &1 ==> ((\n. a(n) / Cx(&n) cpow z) sums (f z)) (from 1))
           ==> !z. Re(z) >= &1
                   ==> ((\n. a(n) / Cx(&n) cpow z) sums (f z)) (from 1)`,
  ("@binding:100/pnt.ml:2659:4:NEWMAN_INGHAM_THEOREM_STRONG:0", {miz|!f a b. (((((==>) :bool->bool->bool)
  ((((/\) :bool->bool->bool)
    (((!) :(num->bool)->bool)
     (\(n :num).
      ((((==>) :bool->bool->bool)
        ((((<=) :num->num->bool)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (n :num)))
       (((real_le :real->real->bool)
         ((vector_norm :real^2->real) ((a :num->real^2) (n :num))))
        (b :real))))))
   ((((/\) :bool->bool->bool)
     ((((analytic_on) :(real^2->real^2)->(real^2->bool)->bool)
       (f :real^2->real^2))
      ((GSPEC :(real^2->bool)->real^2->bool)
       (\(v :real^2).
        (((?) :(real^2->bool)->bool)
         (\(z :real^2).
          ((((SETSPEC :real^2->bool->real^2->bool) (v :real^2))
            (((real_ge :real->real->bool)
              ((Re :real^2->real) (z :real^2)))
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           (z :real^2))))))))
    (((!) :(real^2->bool)->bool)
     (\(z :real^2).
      ((((==>) :bool->bool->bool)
        (((real_gt :real->real->bool) ((Re :real^2->real) (z :real^2)))
         ((real_of_num :num->real)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
       (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
          (\(n :num).
           (((complex_div :real^2->real^2->real^2)
             ((a :num->real^2) (n :num)))
            ((((cpow) :real^2->real^2->real^2)
              ((Cx :real->real^2) ((real_of_num :num->real) (n :num))))
             (z :real^2))))) ((f :real^2->real^2) (z :real^2)))
        ((from :num->num->bool)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))))
 (((!) :(real^2->bool)->bool)
  (\(z :real^2).
   ((((==>) :bool->bool->bool)
     (((real_ge :real->real->bool) ((Re :real^2->real) (z :real^2)))
      ((real_of_num :num->real)
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
    (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
       (\(n :num).
        (((complex_div :real^2->real^2->real^2)
          ((a :num->real^2) (n :num)))
         ((((cpow) :real^2->real^2->real^2)
           ((Cx :real->real^2) ((real_of_num :num->real) (n :num))))
          (z :real^2))))) ((f :real^2->real^2) (z :real^2)))
     ((from :num->num->bool)
      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))
proof
  let f be real^2->real^2;
  let a be num->real^2;
  let b be real;
  assume ((((/\) :bool->bool->bool)
    (((!) :(num->bool)->bool)
     (\(n :num).
      ((((==>) :bool->bool->bool)
        ((((<=) :num->num->bool)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (n :num)))
       (((real_le :real->real->bool)
         ((vector_norm :real^2->real) ((a :num->real^2) (n :num))))
        (b :real))))))
   ((((/\) :bool->bool->bool)
     ((((analytic_on) :(real^2->real^2)->(real^2->bool)->bool)
       (f :real^2->real^2))
      ((GSPEC :(real^2->bool)->real^2->bool)
       (\(v :real^2).
        (((?) :(real^2->bool)->bool)
         (\(z :real^2).
          ((((SETSPEC :real^2->bool->real^2->bool) (v :real^2))
            (((real_ge :real->real->bool)
              ((Re :real^2->real) (z :real^2)))
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           (z :real^2))))))))
    (((!) :(real^2->bool)->bool)
     (\(z :real^2).
      ((((==>) :bool->bool->bool)
        (((real_gt :real->real->bool) ((Re :real^2->real) (z :real^2)))
         ((real_of_num :num->real)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
       (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
          (\(n :num).
           (((complex_div :real^2->real^2->real^2)
             ((a :num->real^2) (n :num)))
            ((((cpow) :real^2->real^2->real^2)
              ((Cx :real->real^2) ((real_of_num :num->real) (n :num))))
             (z :real^2))))) ((f :real^2->real^2) (z :real^2)))
        ((from :num->num->bool)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))) [hyp];
  (((?) :(real->bool)->bool)
   (\(b :real).
    ((((/\) :bool->bool->bool)
      (((real_lt :real->real->bool)
        ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))
       (b :real)))
     ((((/\) :bool->bool->bool)
       (((!) :(num->bool)->bool)
        (\(n :num).
         ((((==>) :bool->bool->bool)
           ((((<=) :num->num->bool)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
            (n :num)))
          (((real_le :real->real->bool)
            ((vector_norm :real^2->real) ((a :num->real^2) (n :num))))
           (b :real))))))
      ((((/\) :bool->bool->bool)
        ((((analytic_on) :(real^2->real^2)->(real^2->bool)->bool)
          (f :real^2->real^2))
         ((GSPEC :(real^2->bool)->real^2->bool)
          (\(v :real^2).
           (((?) :(real^2->bool)->bool)
            (\(z :real^2).
             ((((SETSPEC :real^2->bool->real^2->bool) (v :real^2))
               (((real_ge :real->real->bool)
                 ((Re :real^2->real) (z :real^2)))
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              (z :real^2))))))))
       (((!) :(real^2->bool)->bool)
        (\(z :real^2).
         ((((==>) :bool->bool->bool)
           (((real_gt :real->real->bool)
             ((Re :real^2->real) (z :real^2)))
            ((real_of_num :num->real)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
          (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
             (\(n :num).
              (((complex_div :real^2->real^2->real^2)
                ((a :num->real^2) (n :num)))
               ((((cpow) :real^2->real^2->real^2)
                 ((Cx :real->real^2) ((real_of_num :num->real) (n :num))))
                (z :real^2))))) ((f :real^2->real^2) (z :real^2)))
           ((from :num->num->bool)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))))) [sufficient]
  proof
    take abs b + &1;
    &0 < abs b + &1 /\ (forall n. 1 <= n ==> norm (a n) <= abs b + &1) [sufficient2]
    proof
      thus &0 < abs b + &1 by REAL_ARITH_TAC, hyp;
      thus forall n. 1 <= n ==> norm (a n) <= abs b + &1 by ASM_MESON_TAC [REAL_ARITH `x <= b ==> x <= abs b + &1`], hyp;
    end;
  qed by ASM_REWRITE_TAC [], hyp, sufficient2;
qed by MATCH_MP_TAC NEWMAN_INGHAM_THEOREM_BOUND, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Newman's analytic function "f", re-using our "nearzeta" stuff.            *)
(* ------------------------------------------------------------------------- *)

let GENZETA_BOUND_LEMMA = Miz3_inline.prove
 (`!n s m. ~(n = 0) /\ &1 < Re s /\ n + 1 <= m
           ==> sum(n..m) (\x. norm(Cx(&1) / Cx(&x) cpow s))
                <= (&1 / &n + &1 / (Re s - &1)) * exp((&1 - Re s) * log(&n))`,
  ("@binding:100/pnt.ml:2675:4:GENZETA_BOUND_LEMMA:0", {miz|forall n s m.
    ~(n = 0) /\ &1 < Re s /\ n + 1 <= m
    ==> sum (n..m) (\x. norm (Cx (&1) / Cx (&x) cpow s)) <=
        (&1 / &n + &1 / (Re s - &1)) * exp ((&1 - Re s) * log (&n))
proof
  let n be num;
  let s be real^2;
  let m be num;
  assume ~(n = 0) /\ &1 < Re s /\ n + 1 <= m [hyp];
  ~(n = 0) [part] by MESON_TAC, hyp;
  &1 < Re s [part2] by MESON_TAC, hyp;
  n + 1 <= m [part3] by MESON_TAC, hyp;
  (forall x.
       x IN segment [Cx (&n),Cx (&m)]
       ==> ((\z.
                 Cx (&1) /
                 ((Cx (&1) - Cx (Re s)) * z cpow (Cx (Re s) - Cx (&1)))) has_complex_derivative
            Cx (&1) / x cpow Cx (Re s))
           (at x)) /\
  (forall x y.
       &n <= x /\ x <= y /\ y <= &m
       ==> Re (Cx (&1) / Cx y cpow Cx (Re s)) <=
           Re (Cx (&1) / Cx x cpow Cx (Re s))) [first]
  proof
    thus forall x.
        x IN segment [Cx (&n),Cx (&m)]
        ==> ((\z.
                  Cx (&1) /
                  ((Cx (&1) - Cx (Re s)) * z cpow (Cx (Re s) - Cx (&1)))) has_complex_derivative
             Cx (&1) / x cpow Cx (Re s))
            (at x)
    proof
      now [sufficient12]
        let z be real^2;
        thus z IN segment [Cx (&n),Cx (&m)]
        ==> ((\z.
                  Cx (&1) /
                  ((Cx (&1) - Cx (Re s)) * z cpow (Cx (Re s) - Cx (&1)))) has_complex_derivative
             Cx (&1) / z cpow Cx (Re s))
            (at z)
        proof
          assume (z IN segment [Cx (&n),Cx (&m)]) [hyp6];
          now [first3]
            assume Im z = &0 [hyp7];
            assume &n <= Re z [hyp8];
            assume Re z <= &m [hyp9];
            thus ((Im z = &0 ==> &0 < Re z) /\
             ~((Cx (&1) - Cx (Re s)) * z cpow (Cx (Re s) - Cx (&1)) = Cx (&0))) /\
            (Cx (&0) * (Cx (&1) - Cx (Re s)) * z cpow (Cx (Re s) - Cx (&1)) -
             Cx (&1) *
             (Cx (&1) - Cx (Re s)) *
             Cx (&1) *
             (Cx (Re s) - Cx (&1)) *
             z cpow (Cx (Re s) - Cx (&1) - Cx (&1))) /
            ((Cx (&1) - Cx (Re s)) * z cpow (Cx (Re s) - Cx (&1))) pow 2 =
            Cx (&1) / z cpow Cx (Re s)
            proof
              &0 < Re z [fact]
              proof
                0 < n ==> &0 < Re z [sufficient20] by (REWRITE_TAC [GSYM REAL_OF_NUM_LT] THEN ASM_REAL_ARITH_TAC), part2, part3, hyp6, hyp7, hyp8, hyp9;
              qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [GSYM LT_NZ])), part, part2, part3, hyp6, hyp7, hyp8, hyp9, sufficient20;
              ~(z = Cx (&0)) [fact2] by ASM_MESON_TAC [RE_CX; REAL_LT_REFL], part, part2, part3, hyp6, hyp7, hyp8, hyp9, fact;
              (~(Cx (&1) - Cx (Re s) = Cx (&0) \/
                 z cpow Cx (Re s) = Cx (&0) \/
                 inv z = Cx (&0))
               ==> (Cx (&0) * (Cx (&1) - Cx (Re s)) * z cpow Cx (Re s) * inv z -
                    Cx (&1) *
                    (Cx (&1) - Cx (Re s)) *
                    Cx (&1) *
                    (Cx (Re s) - Cx (&1)) *
                    (z cpow Cx (Re s) * inv z) *
                    inv z) *
                   inv (((Cx (&1) - Cx (Re s)) * z cpow Cx (Re s) * inv z) pow 2) =
                   Cx (&1) * inv (z cpow Cx (Re s))) /\
              ~(Cx (&1) - Cx (Re s) = Cx (&0) \/
                z cpow Cx (Re s) = Cx (&0) \/
                inv z = Cx (&0)) [sufficient17]
              proof
                thus ~(Cx (&1) - Cx (Re s) = Cx (&0) \/
                  z cpow Cx (Re s) = Cx (&0) \/
                  inv z = Cx (&0))
                ==> (Cx (&0) * (Cx (&1) - Cx (Re s)) * z cpow Cx (Re s) * inv z -
                     Cx (&1) *
                     (Cx (&1) - Cx (Re s)) *
                     Cx (&1) *
                     (Cx (Re s) - Cx (&1)) *
                     (z cpow Cx (Re s) * inv z) *
                     inv z) *
                    inv (((Cx (&1) - Cx (Re s)) * z cpow Cx (Re s) * inv z) pow 2) =
                    Cx (&1) * inv (z cpow Cx (Re s))
                proof
                  ~(z = Cx (&0))
                  ==> ~(Cx (&1) - Cx (Re s) = Cx (&0) \/
                        z cpow Cx (Re s) = Cx (&0) \/
                        inv z = Cx (&0))
                  ==> (Cx (&0) * (Cx (&1) - Cx (Re s)) * z cpow Cx (Re s) * inv z -
                       Cx (&1) *
                       (Cx (&1) - Cx (Re s)) *
                       Cx (&1) *
                       (Cx (Re s) - Cx (&1)) *
                       (z cpow Cx (Re s) * inv z) *
                       inv z) *
                      inv (((Cx (&1) - Cx (Re s)) * z cpow Cx (Re s) * inv z) pow 2) =
                      Cx (&1) * inv (z cpow Cx (Re s)) [sufficient19] by CONV_TAC COMPLEX_FIELD, part, part2, part3, hyp6, hyp7, hyp8, hyp9, fact;
                qed by MATCH_MP_TAC, sufficient19, fact2;
                thus ~(Cx (&1) - Cx (Re s) = Cx (&0) \/
                  z cpow Cx (Re s) = Cx (&0) \/
                  inv z = Cx (&0))
                proof
                  ~(Cx (&1) = Cx (Re s)) [sufficient18] by (REWRITE_TAC [CX_INJ] THEN ASM_REAL_ARITH_TAC), part, part2, part3, hyp6, hyp7, hyp8, hyp9, fact, fact2;
                qed by ASM_REWRITE_TAC [COMPLEX_INV_EQ_0; CPOW_EQ_0; COMPLEX_SUB_0], part, part2, part3, hyp6, hyp7, hyp8, hyp9, fact, fact2, sufficient18;
              end;
              ~(Cx (&1) - Cx (Re s) = Cx (&0) \/
                z cpow Cx (Re s) = Cx (&0) \/
                inv z = Cx (&0)) /\
              (Cx (&0) * (Cx (&1) - Cx (Re s)) * z cpow Cx (Re s) * inv z -
               Cx (&1) *
               (Cx (&1) - Cx (Re s)) *
               Cx (&1) *
               (Cx (Re s) - Cx (&1)) *
               (z cpow Cx (Re s) * inv z) *
               inv z) *
              inv (((Cx (&1) - Cx (Re s)) * z cpow Cx (Re s) * inv z) pow 2) =
              Cx (&1) * inv (z cpow Cx (Re s)) [sufficient16] by MATCH_MP_TAC (TAUT `(a ==> b) /\ a ==> a /\ b`), sufficient17;
              ~((Cx (&1) - Cx (Re s)) * z cpow Cx (Re s) / z = Cx (&0)) /\
              (Cx (&0) * (Cx (&1) - Cx (Re s)) * z cpow Cx (Re s) / z -
               Cx (&1) *
               (Cx (&1) - Cx (Re s)) *
               Cx (&1) *
               (Cx (Re s) - Cx (&1)) *
               z cpow Cx (Re s) / z / z) /
              ((Cx (&1) - Cx (Re s)) * z cpow Cx (Re s) / z) pow 2 =
              Cx (&1) / z cpow Cx (Re s) [sufficient15] by REWRITE_TAC [COMPLEX_ENTIRE; complex_div], sufficient16;
            qed by ASM_REWRITE_TAC [CPOW_N; CPOW_SUB; COMPLEX_POW_1], part, part2, part3, hyp6, hyp7, hyp8, hyp9, fact, fact2, sufficient15;
          end;
          now [second2]
            assume Im z = &0 [hyp10];
            assume &m <= Re z [hyp11];
            assume Re z <= &n [hyp12];
            thus ((Im z = &0 ==> &0 < Re z) /\
             ~((Cx (&1) - Cx (Re s)) * z cpow (Cx (Re s) - Cx (&1)) = Cx (&0))) /\
            (Cx (&0) * (Cx (&1) - Cx (Re s)) * z cpow (Cx (Re s) - Cx (&1)) -
             Cx (&1) *
             (Cx (&1) - Cx (Re s)) *
             Cx (&1) *
             (Cx (Re s) - Cx (&1)) *
             z cpow (Cx (Re s) - Cx (&1) - Cx (&1))) /
            ((Cx (&1) - Cx (Re s)) * z cpow (Cx (Re s) - Cx (&1))) pow 2 =
            Cx (&1) / z cpow Cx (Re s)
            proof
              &(n + 1) <= &m
              ==> ((Im z = &0 ==> &0 < Re z) /\
                   ~((Cx (&1) - Cx (Re s)) * z cpow (Cx (Re s) - Cx (&1)) = Cx (&0))) /\
                  (Cx (&0) * (Cx (&1) - Cx (Re s)) * z cpow (Cx (Re s) - Cx (&1)) -
                   Cx (&1) *
                   (Cx (&1) - Cx (Re s)) *
                   Cx (&1) *
                   (Cx (Re s) - Cx (&1)) *
                   z cpow (Cx (Re s) - Cx (&1) - Cx (&1))) /
                  ((Cx (&1) - Cx (Re s)) * z cpow (Cx (Re s) - Cx (&1))) pow 2 =
                  Cx (&1) / z cpow Cx (Re s) [sufficient21] by (REWRITE_TAC [GSYM REAL_OF_NUM_ADD] THEN ASM_REAL_ARITH_TAC), part, part2, hyp6, hyp10, hyp11, hyp12;
            qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [GSYM REAL_OF_NUM_LE])), part, part2, part3, hyp6, hyp10, hyp11, hyp12, sufficient21;
          end;
          Im z = &0 /\ (&n <= Re z /\ Re z <= &m \/ &m <= Re z /\ Re z <= &n)
          ==> ((Im z = &0 ==> &0 < Re z) /\
               ~((Cx (&1) - Cx (Re s)) * z cpow (Cx (Re s) - Cx (&1)) = Cx (&0))) /\
              (Cx (&0) * (Cx (&1) - Cx (Re s)) * z cpow (Cx (Re s) - Cx (&1)) -
               Cx (&1) *
               (Cx (&1) - Cx (Re s)) *
               Cx (&1) *
               (Cx (Re s) - Cx (&1)) *
               z cpow (Cx (Re s) - Cx (&1) - Cx (&1))) /
              ((Cx (&1) - Cx (Re s)) * z cpow (Cx (Re s) - Cx (&1))) pow 2 =
              Cx (&1) / z cpow Cx (Re s) [sufficient14] by STRIP_TAC, part, part2, part3, hyp6, first3, second2;
          ((Im z = &0 ==> &0 < Re z) /\
           ~((Cx (&1) - Cx (Re s)) * z cpow (Cx (Re s) - Cx (&1)) = Cx (&0))) /\
          (Cx (&0) * (Cx (&1) - Cx (Re s)) * z cpow (Cx (Re s) - Cx (&1)) -
           Cx (&1) *
           (Cx (&1) - Cx (Re s)) *
           Cx (&1) *
           (Cx (Re s) - Cx (&1)) *
           z cpow (Cx (Re s) - Cx (&1) - Cx (&1))) /
          ((Cx (&1) - Cx (Re s)) * z cpow (Cx (Re s) - Cx (&1))) pow 2 =
          Cx (&1) / z cpow Cx (Re s) [sufficient13] by FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [IN_SEGMENT_CX_GEN])), part, part2, part3, hyp6, sufficient14;
        qed by COMPLEX_DIFF_TAC, part, part2, part3, hyp6, sufficient13;
      end;
    qed by X_GEN_TAC `z:complex`, part, part2, part3, sufficient12;
    thus forall x y.
        &n <= x /\ x <= y /\ y <= &m
        ==> Re (Cx (&1) / Cx y cpow Cx (Re s)) <=
            Re (Cx (&1) / Cx x cpow Cx (Re s))
    proof
      let x y be real;
      assume &n <= x /\ x <= y /\ y <= &m [hyp2];
      &n <= x [part4] by MESON_TAC, hyp2;
      x <= y [part5] by MESON_TAC, hyp2;
      y <= &m [part6] by MESON_TAC, hyp2;
      &0 < x /\ &0 < y [first2]
      proof
        now [sufficient5]
          assume &0 < &n [hyp3];
          thus &0 < x /\ &0 < y by ASM_REAL_ARITH_TAC, hyp3, part2, part3, part4, part5, part6;
        end;
      qed by RULE_ASSUM_TAC (REWRITE_RULE [GSYM REAL_OF_NUM_LT; GSYM LT_NZ]), part, part2, part3, part4, part5, part6, sufficient5;
      now [second]
        assume &0 < x [hyp4];
        assume &0 < y [hyp5];
        thus Re (Cx (&1) / Cx y cpow Cx (Re s)) <=
        Re (Cx (&1) / Cx x cpow Cx (Re s))
        proof
          &0 <= Re s /\ &0 <= log y - log x [sufficient9]
          proof
            thus &0 <= Re s by ASM_REAL_ARITH_TAC, part, part2, part3, part4, part5, part6, hyp4, hyp5;
            thus &0 <= log y - log x
            proof
              &0 < x /\ x <= y [sufficient11] by ASM_REAL_ARITH_TAC, part, part2, part3, part4, part5, part6, hyp4, hyp5;
              log x <= log y [sufficient10] by MATCH_MP_TAC LOG_MONO_LE_IMP, sufficient11;
            qed by REWRITE_TAC [REAL_SUB_LE], sufficient10;
          end;
          &0 <= Re s * (log y - log x) [sufficient8] by MATCH_MP_TAC REAL_LE_MUL, sufficient9;
          --(Re s * log y) <= --(Re s * log x) [sufficient7] by MATCH_MP_TAC
            (REAL_ARITH `&0 <= s * (y - x) ==> --(s * y) <= --(s * x)`), sufficient8;
          &1 / exp (Re s * log y) <= &1 / exp (Re s * log x) [sufficient6] by SIMP_TAC [real_div; REAL_MUL_LID; GSYM REAL_EXP_NEG; REAL_EXP_MONO_LE], part, part2, part3, part4, part5, part6, hyp4, hyp5, sufficient7;
        qed by ASM_SIMP_TAC [CPOW_REAL_REAL; RE_CX; REAL_CX; GSYM CX_DIV], part, part2, part3, part4, part5, part6, hyp4, hyp5, sufficient6;
      end;
    qed by SUBGOAL_THEN `&0 < x /\ &0 < y` STRIP_ASSUME_TAC, part, part2, part3, part4, part5, part6, first2, second;
  end;
  sum (n + 1..m) (\k. Re (Cx (&1) / Cx (&k) cpow Cx (Re s))) <=
  Re
  (Cx (&1) / ((Cx (&1) - Cx (Re s)) * Cx (&m) cpow (Cx (Re s) - Cx (&1))) -
   Cx (&1) / ((Cx (&1) - Cx (Re s)) * Cx (&n) cpow (Cx (Re s) - Cx (&1))))
  ==> sum (n + 1..m) (\x. norm (Cx (&1) / Cx (&x) cpow s)) <=
      (&1 / &n + &1 / (Re s - &1)) * exp ((&1 - Re s) * log (&n)) -
      norm (Cx (&1) / Cx (&n) cpow s) [second3]
  proof
    sum (n + 1..m) (\k. Re (Cx (&1) / Cx (&k) cpow Cx (Re s))) =
    sum (n + 1..m) (\x. norm (Cx (&1) / Cx (&x) cpow s)) /\
    Re
    (Cx (&1) / ((Cx (&1) - Cx (Re s)) * Cx (&m) cpow (Cx (Re s) - Cx (&1))) -
     Cx (&1) / ((Cx (&1) - Cx (Re s)) * Cx (&n) cpow (Cx (Re s) - Cx (&1)))) <=
    (&1 / &n + &1 / (Re s - &1)) * exp ((&1 - Re s) * log (&n)) -
    norm (Cx (&1) / Cx (&n) cpow s) [sufficient22]
    proof
      thus sum (n + 1..m) (\k. Re (Cx (&1) / Cx (&k) cpow Cx (Re s))) =
      sum (n + 1..m) (\x. norm (Cx (&1) / Cx (&x) cpow s))
      proof
        now [sufficient37]
          let r be num;
          thus n + 1 <= r /\ r <= m
          ==> (\k. Re (Cx (&1) / Cx (&k) cpow Cx (Re s))) r =
              (\x. norm (Cx (&1) / Cx (&x) cpow s)) r
          proof
            assume n + 1 <= r /\ r <= m [hyp13];
            n + 1 <= r [part7] by MESON_TAC, hyp13;
            r <= m [part8] by MESON_TAC, hyp13;
            0 < r [fact4] by ASM_ARITH_TAC, part7;
            Re (Cx (&1) / Cx (exp (Re s * log (&r)))) =
            norm (Cx (&1)) / exp (Re s * log (&r)) [sufficient38] by REWRITE_TAC [COMPLEX_NORM_CX; GSYM CX_DIV; RE_CX; REAL_ABS_NUM];
          qed by ASM_SIMP_TAC
            [CPOW_REAL_REAL;
            REAL_CX;
            RE_CX;
            REAL_OF_NUM_LT;
            COMPLEX_NORM_DIV;
            NORM_CPOW_REAL], part, part2, part3, part7, part8, fact4, sufficient38;
        end;
        forall i.
            n + 1 <= i /\ i <= m
            ==> (\k. Re (Cx (&1) / Cx (&k) cpow Cx (Re s))) i =
                (\x. norm (Cx (&1) / Cx (&x) cpow s)) i [sufficient36] by X_GEN_TAC `r:num`, part, part2, part3, sufficient37;
      qed by MATCH_MP_TAC SUM_EQ_NUMSEG, sufficient36;
      thus Re
      (Cx (&1) / ((Cx (&1) - Cx (Re s)) * Cx (&m) cpow (Cx (Re s) - Cx (&1))) -
       Cx (&1) / ((Cx (&1) - Cx (Re s)) * Cx (&n) cpow (Cx (Re s) - Cx (&1)))) <=
      (&1 / &n + &1 / (Re s - &1)) * exp ((&1 - Re s) * log (&n)) -
      norm (Cx (&1) / Cx (&n) cpow s)
      proof
        0 < m [fact3] by (FIRST_ASSUM
          ((o) ASSUME_TAC (MATCH_MP (ARITH_RULE `n + 1 <= m ==> 0 < m`))) THEN FIRST_ASSUM ACCEPT_TAC), part, part2, part3;
        exp (--Re s * log (&n)) <= inv (exp (Re s * log (&n))) [sufficient35] by REWRITE_TAC [REAL_MUL_LNEG; REAL_EXP_NEG; REAL_LE_REFL];
        exp (--Re s * log (&n)) <=
        inv (&n) * exp (log (&n)) / exp (Re s * log (&n)) [sufficient34] by ASM_SIMP_TAC
          [EXP_LOG;
          REAL_OF_NUM_LT;
          LT_NZ;
          REAL_EXP_POS_LT;
          REAL_FIELD `&0 < x /\ &0 < z ==> inv(x) * x / z = inv(z)`], part, part2, part3, fact3, sufficient35;
        exp (--Re s * log (&n)) <= inv (&n) * exp ((&1 - Re s) * log (&n)) [sufficient33] by REWRITE_TAC [REAL_SUB_RDISTRIB; REAL_EXP_SUB; REAL_MUL_LID], sufficient34;
        inv (Re s - &1) * exp ((&1 - Re s) * log (&n)) <=
        (inv (&n) + inv (Re s - &1)) * exp ((&1 - Re s) * log (&n)) -
        exp (--Re s * log (&n)) [sufficient32] by MATCH_MP_TAC
          (REAL_ARITH `x <= n * e ==> i * e <= (n + i) * e - x`), sufficient33;
        inv (Re s - &1) * exp (--((Re s - &1) * log (&n))) <=
        (inv (&n) + inv (Re s - &1)) * exp ((&1 - Re s) * log (&n)) -
        exp (--(Re s * log (&n))) [sufficient31] by REWRITE_TAC [GSYM REAL_MUL_LNEG; REAL_NEG_SUB], sufficient32;
        inv ((Re s - &1) * exp ((Re s - &1) * log (&n))) <=
        (inv (&n) + inv (Re s - &1)) * exp ((&1 - Re s) * log (&n)) -
        inv (exp (Re s * log (&n))) [sufficient30] by REWRITE_TAC [REAL_INV_MUL; GSYM REAL_EXP_NEG], sufficient31;
        &0 <= inv ((Re s - &1) * exp ((Re s - &1) * log (&m))) /\
        inv ((Re s - &1) * exp ((Re s - &1) * log (&n))) <=
        (inv (&n) + inv (Re s - &1)) * exp ((&1 - Re s) * log (&n)) -
        inv (exp (Re s * log (&n))) [sufficient29] by ASM_SIMP_TAC
          [REAL_LE_INV_EQ; REAL_LE_MUL; REAL_EXP_POS_LE; REAL_SUB_LE; REAL_LT_IMP_LE], part, part2, part3, fact3, sufficient30;
        &0 <= inv (--((&1 - Re s) * exp ((Re s - &1) * log (&m)))) /\
        inv (--((&1 - Re s) * exp ((Re s - &1) * log (&n)))) <=
        (inv (&n) + inv (Re s - &1)) * exp ((&1 - Re s) * log (&n)) -
        inv (exp (Re s * log (&n))) [sufficient28] by REWRITE_TAC [GSYM REAL_MUL_LNEG; REAL_NEG_SUB], sufficient29;
        &0 <= --(&1 / ((&1 - Re s) * exp ((Re s - &1) * log (&m)))) /\
        --(&1 / ((&1 - Re s) * exp ((Re s - &1) * log (&n)))) <=
        (&1 / &n + &1 / (Re s - &1)) * exp ((&1 - Re s) * log (&n)) -
        &1 / exp (Re s * log (&n)) [sufficient27] by REWRITE_TAC [real_div; REAL_MUL_LID; GSYM REAL_INV_NEG], sufficient28;
        &0 <= --(&1 / ((&1 - Re s) * exp ((Re s - &1) * log (&m)))) /\
        --(&1 / ((&1 - Re s) * exp ((Re s - &1) * log (&n)))) <=
        (&1 / &n + &1 / (Re s - &1)) * exp ((&1 - Re s) * log (&n)) -
        norm (Cx (&1)) / exp (Re s * log (&n)) [sufficient26] by REWRITE_TAC [COMPLEX_NORM_DIV; COMPLEX_NORM_CX; REAL_ABS_NUM], sufficient27;
        &0 <=
        --Re (Cx (&1) / (Cx (&1 - Re s) * Cx (exp ((Re s - &1) * log (&m))))) /\
        --Re (Cx (&1) / (Cx (&1 - Re s) * Cx (exp ((Re s - &1) * log (&n))))) <=
        (&1 / &n + &1 / (Re s - &1)) * exp ((&1 - Re s) * log (&n)) -
        norm (Cx (&1)) / exp (Re s * log (&n)) [sufficient25] by REWRITE_TAC [GSYM CX_MUL; GSYM CX_DIV; RE_CX], sufficient26;
        &0 <=
        --Re
          (Cx (&1) /
           ((Cx (&1) - Cx (Re s)) * Cx (&m) cpow (Cx (Re s) - Cx (&1)))) /\
        --Re
          (Cx (&1) /
           ((Cx (&1) - Cx (Re s)) * Cx (&n) cpow (Cx (Re s) - Cx (&1)))) <=
        (&1 / &n + &1 / (Re s - &1)) * exp ((&1 - Re s) * log (&n)) -
        norm (Cx (&1) / Cx (&n) cpow s) [sufficient24] by ASM_SIMP_TAC
          [GSYM CX_SUB;
          CPOW_REAL_REAL;
          REAL_CX;
          RE_CX;
          COMPLEX_NORM_DIV;
          REAL_OF_NUM_LT;
          NORM_CPOW_REAL;
          LT_NZ], part, part2, part3, fact3, sufficient25;
        Re
        (Cx (&1) /
         ((Cx (&1) - Cx (Re s)) * Cx (&m) cpow (Cx (Re s) - Cx (&1)))) -
        Re
        (Cx (&1) /
         ((Cx (&1) - Cx (Re s)) * Cx (&n) cpow (Cx (Re s) - Cx (&1)))) <=
        (&1 / &n + &1 / (Re s - &1)) * exp ((&1 - Re s) * log (&n)) -
        norm (Cx (&1) / Cx (&n) cpow s) [sufficient23] by MATCH_MP_TAC
          (REAL_ARITH `&0 <= --x /\ --y <= e ==> x - y <= e`), sufficient24;
      qed by REWRITE_TAC [RE_SUB], sufficient23;
    end;
  qed by MATCH_MP_TAC
    (REAL_ARITH `x = y /\ a <= b ==> x <= a ==> y <= b`), sufficient22;
  ((forall x.
        x IN segment [Cx (&n),Cx (&m)]
        ==> ((\z.
                  Cx (&1) /
                  ((Cx (&1) - Cx (Re s)) * z cpow (Cx (Re s) - Cx (&1)))) has_complex_derivative
             Cx (&1) / x cpow Cx (Re s))
            (at x)) /\
   (forall x y.
        &n <= x /\ x <= y /\ y <= &m
        ==> Re (Cx (&1) / Cx y cpow Cx (Re s)) <=
            Re (Cx (&1) / Cx x cpow Cx (Re s)))
   ==> sum (n + 1..m) (\k. Re (Cx (&1) / Cx (&k) cpow Cx (Re s))) <=
       Re
       (Cx (&1) /
        ((Cx (&1) - Cx (Re s)) * Cx (&m) cpow (Cx (Re s) - Cx (&1))) -
        Cx (&1) /
        ((Cx (&1) - Cx (Re s)) * Cx (&n) cpow (Cx (Re s) - Cx (&1)))))
  ==> sum (n + 1..m) (\x. norm (Cx (&1) / Cx (&x) cpow s)) <=
      (&1 / &n + &1 / (Re s - &1)) * exp ((&1 - Re s) * log (&n)) -
      norm (Cx (&1) / Cx (&n) cpow s) [sufficient4] by ANTS_TAC, part, part2, part3, first, second3;
  (n + 1 <= m /\
   (forall x.
        x IN segment [Cx (&(n + 1) - &1),Cx (&m)]
        ==> ((\z.
                  Cx (&1) /
                  ((Cx (&1) - Cx (Re s)) * z cpow (Cx (Re s) - Cx (&1)))) has_complex_derivative
             (\z. Cx (&1) / z cpow Cx (Re s)) x)
            (at x)) /\
   (forall x y.
        &(n + 1) - &1 <= x /\ x <= y /\ y <= &m
        ==> Re ((\z. Cx (&1) / z cpow Cx (Re s)) (Cx y)) <=
            Re ((\z. Cx (&1) / z cpow Cx (Re s)) (Cx x)))
   ==> sum (n + 1..m)
       (\k. Re ((\z. Cx (&1) / z cpow Cx (Re s)) (Cx (&k)))) <=
       Re
       ((\z.
             Cx (&1) /
             ((Cx (&1) - Cx (Re s)) * z cpow (Cx (Re s) - Cx (&1))))
        (Cx (&m)) -
        (\z.
             Cx (&1) /
             ((Cx (&1) - Cx (Re s)) * z cpow (Cx (Re s) - Cx (&1))))
        (Cx (&(n + 1) - &1))))
  ==> sum (n + 1..m) (\x. norm (Cx (&1) / Cx (&x) cpow s)) <=
      (&1 / &n + &1 / (Re s - &1)) * exp ((&1 - Re s) * log (&n)) -
      norm (Cx (&1) / Cx (&n) cpow s) [sufficient3] by ASM_REWRITE_TAC
    [GSYM REAL_OF_NUM_ADD; REAL_ARITH `(n + &1) - &1 = n`], part, part2, part3, sufficient4;
  sum (n + 1..m) (\x. norm (Cx (&1) / Cx (&x) cpow s)) <=
  (&1 / &n + &1 / (Re s - &1)) * exp ((&1 - Re s) * log (&n)) -
  norm (Cx (&1) / Cx (&n) cpow s) [sufficient2] by MP_TAC
    (SPECL
       [`\z. Cx(&1) / z cpow (Cx(Re s))`;
       `\z. Cx(&1) / ((Cx(&1) - (Cx(Re s))) * z cpow (Cx(Re s) - Cx(&1)))`;
       `n + 1`;
       `m:num`] SUM_INTEGRAL_UBOUND_DECREASING), part, part2, part3, sufficient3;
  norm (Cx (&1) / Cx (&n) cpow s) +
  sum (n + 1..m) (\x. norm (Cx (&1) / Cx (&x) cpow s)) <=
  (&1 / &n + &1 / (Re s - &1)) * exp ((&1 - Re s) * log (&n)) [sufficient] by MATCH_MP_TAC (REAL_ARITH `y <= a - x ==> x + y <= a`), sufficient2;
qed by SIMP_TAC
  [SUM_CLAUSES_LEFT;
  MATCH_MP (ARITH_RULE `n + 1 <= m ==> n <= m`)
    (ASSUME `n + 1 <= m`)], part, part2, part3, sufficient;
|miz}));;

let GENZETA_BOUND = Miz3_inline.prove
 (`!n s. ~(n = 0) /\ &1 < Re s
         ==> norm(genzeta n s) <=
                (&1 / &n + &1 / (Re s - &1)) * exp((&1 - Re s) * log(&n))`,
  ("@binding:100/pnt.ml:2751:4:GENZETA_BOUND:0", {miz|!n s. (~(n = 0) /\ &1 < Re s
==> norm (genzeta n s) <=
    (&1 / &n + &1 / (Re s - &1)) * exp ((&1 - Re s) * log (&n)))
proof
  let n be num;
  let s be real^2;
  assume ~(n = 0) /\ &1 < Re s [hyp];
  ~(n = 0) [part] by MESON_TAC, hyp;
  &1 < Re s [part2] by MESON_TAC, hyp;
  exists f.
      ~trivial_limit sequentially /\
      (f --> genzeta n s) sequentially /\
      eventually
      (\x.
           norm (f x) <=
           (&1 / &n + &1 / (Re s - &1)) * exp ((&1 - Re s) * log (&n)))
      sequentially [sufficient]
  proof
    take \m. vsum (n..m) (\r. Cx (&1) / Cx (&r) cpow s);
    ((\n'. vsum (n..n') (\m. Cx (&1) / Cx (&m) cpow s)) --> genzeta n s)
    sequentially
    ==> eventually
        (\x.
             norm (vsum (n..x) (\r. Cx (&1) / Cx (&r) cpow s)) <=
             (&1 / &n + &1 / (Re s - &1)) * exp ((&1 - Re s) * log (&n)))
        sequentially [sufficient3]
    proof
      assume ((\n'. vsum (n..n') (\m. Cx (&1) / Cx (&m) cpow s)) --> genzeta n s)
      sequentially [hyp2];
      exists N.
          forall n'.
              N <= n'
              ==> norm (vsum (n..n') (\r. Cx (&1) / Cx (&r) cpow s)) <=
                  (&1 / &n + &1 / (Re s - &1)) * exp ((&1 - Re s) * log (&n)) [sufficient4]
      proof
        take n + 1;
        now [sufficient5]
          let m be num;
          thus n + 1 <= m
          ==> norm (vsum (n..m) (\r. Cx (&1) / Cx (&r) cpow s)) <=
              (&1 / &n + &1 / (Re s - &1)) * exp ((&1 - Re s) * log (&n))
          proof
            assume n + 1 <= m [hyp3];
            sum (n..m) (\x. norm (Cx (&1) / Cx (&x) cpow s)) <=
            (&1 / &n + &1 / (Re s - &1)) * exp ((&1 - Re s) * log (&n)) [sufficient8] by ASM_SIMP_TAC [GENZETA_BOUND_LEMMA], part, part2, hyp3;
            norm (vsum (n..m) (\r. Cx (&1) / Cx (&r) cpow s)) <=
            sum (n..m) (\x. norm (Cx (&1) / Cx (&x) cpow s))
            ==> norm (vsum (n..m) (\r. Cx (&1) / Cx (&r) cpow s)) <=
                (&1 / &n + &1 / (Re s - &1)) * exp ((&1 - Re s) * log (&n)) [sufficient7] by MATCH_MP_TAC (REAL_ARITH `a <= b ==> x <= a ==> x <= b`), sufficient8;
            (FINITE (n..m)
             ==> norm (vsum (n..m) (\r. Cx (&1) / Cx (&r) cpow s)) <=
                 sum (n..m) (\x. norm ((\r. Cx (&1) / Cx (&r) cpow s) x)))
            ==> norm (vsum (n..m) (\r. Cx (&1) / Cx (&r) cpow s)) <=
                (&1 / &n + &1 / (Re s - &1)) * exp ((&1 - Re s) * log (&n)) [sufficient6] by REWRITE_TAC [FINITE_NUMSEG], sufficient7;
          qed by W ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) lhand rand) VSUM_NORM)) lhand) snd), part, part2, hyp2, hyp3, sufficient6;
        end;
      qed by X_GEN_TAC `m:num`, part, part2, hyp2, sufficient5;
    qed by REWRITE_TAC [EVENTUALLY_SEQUENTIALLY], sufficient4;
    ((((==>) :bool->bool->bool)
      (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
         (\(m :num).
          (((complex_div :real^2->real^2->real^2)
            ((Cx :real->real^2)
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((((cpow) :real^2->real^2->real^2)
             ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
            (s :real^2)))))
        (((genzeta :num->real^2->real^2) (n :num)) (s :real^2)))
       ((from :num->num->bool) (n :num))))
     ((((/\) :bool->bool->bool)
       (((~) :bool->bool)
        ((trivial_limit :(num)net->bool) (sequentially :(num)net))))
      ((((/\) :bool->bool->bool)
        (((((-->) :(num->real^2)->real^2->(num)net->bool)
           (\(m :num).
            (((vsum :(num->bool)->(num->real^2)->real^2)
              ((((..) :num->num->num->bool) (n :num)) (m :num)))
             (\(r :num).
              (((complex_div :real^2->real^2->real^2)
                ((Cx :real->real^2)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((((cpow) :real^2->real^2->real^2)
                 ((Cx :real->real^2) ((real_of_num :num->real) (r :num))))
                (s :real^2)))))))
          (((genzeta :num->real^2->real^2) (n :num)) (s :real^2)))
         (sequentially :(num)net)))
       (((eventually :(num->bool)->(num)net->bool)
         (\(x :num).
          (((real_le :real->real->bool)
            ((vector_norm :real^2->real)
             ((\(m :num).
               (((vsum :(num->bool)->(num->real^2)->real^2)
                 ((((..) :num->num->num->bool) (n :num)) (m :num)))
                (\(r :num).
                 (((complex_div :real^2->real^2->real^2)
                   ((Cx :real->real^2)
                    ((real_of_num :num->real)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((((cpow) :real^2->real^2->real^2)
                    ((Cx :real->real^2)
                     ((real_of_num :num->real) (r :num)))) (s :real^2))))))
              (x :num))))
           (((real_mul :real->real->real)
             (((real_add :real->real->real)
               (((real_div :real->real->real)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                ((real_of_num :num->real) (n :num))))
              (((real_div :real->real->real)
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
               (((real_sub :real->real->real)
                 ((Re :real^2->real) (s :real^2)))
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
            ((exp :real->real)
             (((real_mul :real->real->real)
               (((real_sub :real->real->real)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                ((Re :real^2->real) (s :real^2))))
              ((log :real->real) ((real_of_num :num->real) (n :num)))))))))
        (sequentially :(num)net))))) [sufficient2] by SIMP_TAC [sums; FROM_INTER_NUMSEG; TRIVIAL_LIMIT_SEQUENTIALLY], part, part2, sufficient3;
  qed by FIRST_ASSUM
    ((o) ((o) MP_TAC (SPEC `n:num`)) (MATCH_MP GENZETA_CONVERGES)), part, part2, sufficient2;
qed by MATCH_MP_TAC (ISPEC `sequentially` LIM_NORM_UBOUND), sufficient;
|miz}));;

let NEARZETA_BOUND_SHARP = Miz3_inline.prove
 (`!n s. ~(n = 0) /\ &0 < Re s
         ==> norm(nearzeta n s) <=
                  norm(s * (s - Cx(&1))) *
                  (&1 / &n + &1 / Re s) / exp(Re s * log(&n))`,
  ("@binding:100/pnt.ml:2767:4:NEARZETA_BOUND_SHARP:0", {miz|!n s. (~(n = 0) /\ &0 < Re s
==> norm (nearzeta n s) <=
    norm (s * (s - Cx (&1))) *
    (&1 / &n + &1 / Re s) / exp (Re s * log (&n)))
proof
  let n be num;
  let s be real^2;
  assume ~(n = 0) /\ &0 < Re s [hyp];
  ~(n = 0) [part] by MESON_TAC, hyp;
  &0 < Re s [part2] by MESON_TAC, hyp;
  exists f.
      ~trivial_limit sequentially /\
      (f --> nearzeta n s) sequentially /\
      eventually
      (\x.
           norm (f x) <=
           norm (s * (s - Cx (&1))) *
           (&1 / &n + &1 / Re s) / exp (Re s * log (&n)))
      sequentially [sufficient]
  proof
    take \m.
        vsum (n..m)
        (\r.
             (s - Cx (&1)) / Cx (&r) cpow s -
             (Cx (&1) / Cx (&r) cpow (s - Cx (&1)) -
              Cx (&1) / Cx (&(r + 1)) cpow (s - Cx (&1))));
    ((\n'.
          vsum (n..n')
          (\m.
               (s - Cx (&1)) / Cx (&m) cpow s -
               (Cx (&1) / Cx (&m) cpow (s - Cx (&1)) -
                Cx (&1) / Cx (&(m + 1)) cpow (s - Cx (&1))))) -->
     nearzeta n s)
    sequentially
    ==> eventually
        (\x.
             norm
             (vsum (n..x)
             (\r.
                  (s - Cx (&1)) / Cx (&r) cpow s -
                  (Cx (&1) / Cx (&r) cpow (s - Cx (&1)) -
                   Cx (&1) / Cx (&(r + 1)) cpow (s - Cx (&1))))) <=
             norm (s * (s - Cx (&1))) *
             (&1 / &n + &1 / Re s) / exp (Re s * log (&n)))
        sequentially [sufficient3]
    proof
      assume ((\n'.
            vsum (n..n')
            (\m.
                 (s - Cx (&1)) / Cx (&m) cpow s -
                 (Cx (&1) / Cx (&m) cpow (s - Cx (&1)) -
                  Cx (&1) / Cx (&(m + 1)) cpow (s - Cx (&1))))) -->
       nearzeta n s)
      sequentially [hyp2];
      exists N.
          forall n'.
              N <= n'
              ==> norm
                  (vsum (n..n')
                  (\r.
                       (s - Cx (&1)) / Cx (&r) cpow s -
                       (Cx (&1) / Cx (&r) cpow (s - Cx (&1)) -
                        Cx (&1) / Cx (&(r + 1)) cpow (s - Cx (&1))))) <=
                  norm (s * (s - Cx (&1))) *
                  (&1 / &n + &1 / Re s) / exp (Re s * log (&n)) [sufficient4]
      proof
        take n + 1;
        now [sufficient5]
          let m be num;
          thus n + 1 <= m
          ==> norm
              (vsum (n..m)
              (\r.
                   (s - Cx (&1)) / Cx (&r) cpow s -
                   (Cx (&1) / Cx (&r) cpow (s - Cx (&1)) -
                    Cx (&1) / Cx (&(r + 1)) cpow (s - Cx (&1))))) <=
              norm (s * (s - Cx (&1))) *
              (&1 / &n + &1 / Re s) / exp (Re s * log (&n))
          proof
            assume n + 1 <= m [hyp3];
            exists y.
                sum (n..m)
                (\x.
                     norm
                     ((s - Cx (&1)) / Cx (&x) cpow s -
                      (Cx (&1) / Cx (&x) cpow (s - Cx (&1)) -
                       Cx (&1) / Cx (&(x + 1)) cpow (s - Cx (&1))))) <=
                y /\
                y <=
                norm (s * (s - Cx (&1))) *
                (&1 / &n + &1 / Re s) / exp (Re s * log (&n)) [sufficient9]
            proof
              take sum (n..m) (\r. norm (s * (s - Cx (&1)) / Cx (&r) cpow (s + Cx (&1))));
              thus sum (n..m)
              (\x.
                   norm
                   ((s - Cx (&1)) / Cx (&x) cpow s -
                    (Cx (&1) / Cx (&x) cpow (s - Cx (&1)) -
                     Cx (&1) / Cx (&(x + 1)) cpow (s - Cx (&1))))) <=
              sum (n..m) (\r. norm (s * (s - Cx (&1)) / Cx (&r) cpow (s + Cx (&1))))
              proof
                forall i.
                    n <= i /\ i <= m
                    ==> (\x.
                             norm
                             ((s - Cx (&1)) / Cx (&x) cpow s -
                              (Cx (&1) / Cx (&x) cpow (s - Cx (&1)) -
                               Cx (&1) / Cx (&(x + 1)) cpow (s - Cx (&1)))))
                        i <=
                        (\r. norm (s * (s - Cx (&1)) / Cx (&r) cpow (s + Cx (&1)))) i [sufficient16]
                proof
                  let i be num;
                  assume n <= i /\ i <= m [hyp4];
                  n <= i [part3] by MESON_TAC, hyp4;
                  i <= m [part4] by MESON_TAC, hyp4;
                  ~(i = 0) /\ &0 <= Re s + &1 [sufficient18]
                  proof
                    thus ~(i = 0) by ASM_ARITH_TAC, part, part2, hyp2, hyp3, part3, part4;
                    thus &0 <= Re s + &1 by ASM_REAL_ARITH_TAC, part, part2, hyp2, hyp3, part3, part4;
                  end;
                  norm
                  ((s - Cx (&1)) / Cx (&i) cpow s -
                   (Cx (&1) / Cx (&i) cpow (s - Cx (&1)) -
                    Cx (&1) / Cx (&(i + 1)) cpow (s - Cx (&1)))) <=
                  norm (s * (s - Cx (&1)) / Cx (&i) cpow (s + Cx (&1))) [sufficient17] by MATCH_MP_TAC NEARZETA_BOUND_LEMMA, sufficient18;
                qed by REWRITE_TAC [], sufficient17;
              qed by MATCH_MP_TAC SUM_LE_NUMSEG, sufficient16;
              thus sum (n..m) (\r. norm (s * (s - Cx (&1)) / Cx (&r) cpow (s + Cx (&1)))) <=
              norm (s * (s - Cx (&1))) *
              (&1 / &n + &1 / Re s) / exp (Re s * log (&n))
              proof
                (&1 / &n + &1 / ((Re s + &1) - &1)) *
                exp ((&1 - (Re s + &1)) * log (&n)) <=
                (&1 / &n + &1 / Re s) / exp (Re s * log (&n)) [sufficient15] by REWRITE_TAC [REAL_ARITH `(x + &1) - &1 = x`; REAL_ARITH `(&1 - (s + &1)) * x = --(s * x)`; real_div; REAL_EXP_NEG; REAL_LE_REFL];
                sum (n..m) (\r. norm (Cx (&1) / Cx (&r) cpow (s + Cx (&1)))) <=
                (&1 / &n + &1 / ((Re s + &1) - &1)) *
                exp ((&1 - (Re s + &1)) * log (&n))
                ==> sum (n..m) (\r. norm (Cx (&1) / Cx (&r) cpow (s + Cx (&1)))) <=
                    (&1 / &n + &1 / Re s) / exp (Re s * log (&n)) [sufficient14] by MATCH_MP_TAC (REAL_ARITH `a <= b ==> x <= a ==> x <= b`), sufficient15;
                (~(n = 0) /\ &1 < Re (s + Cx (&1)) /\ n + 1 <= m
                 ==> sum (n..m) (\r. norm (Cx (&1) / Cx (&r) cpow (s + Cx (&1)))) <=
                     (&1 / &n + &1 / (Re (s + Cx (&1)) - &1)) *
                     exp ((&1 - Re (s + Cx (&1))) * log (&n)))
                ==> sum (n..m) (\r. norm (Cx (&1) / Cx (&r) cpow (s + Cx (&1)))) <=
                    (&1 / &n + &1 / Re s) / exp (Re s * log (&n)) [sufficient13] by ASM_REWRITE_TAC [RE_ADD; REAL_LT_ADDL; RE_CX], part, part2, hyp2, hyp3, sufficient14;
                sum (n..m) (\r. norm (Cx (&1) / Cx (&r) cpow (s + Cx (&1)))) <=
                (&1 / &n + &1 / Re s) / exp (Re s * log (&n)) [sufficient12] by W
                  ((o)
                     ((o) ((o) MP_TAC (PART_MATCH ((o) lhand rand) GENZETA_BOUND_LEMMA))
                        lhand) snd), part, part2, hyp2, hyp3, sufficient13;
                norm s *
                norm (s - Cx (&1)) *
                sum (n..m) (\r. norm (Cx (&1) / Cx (&r) cpow (s + Cx (&1)))) <=
                norm s *
                norm (s - Cx (&1)) *
                (&1 / &n + &1 / Re s) / exp (Re s * log (&n)) [sufficient11] by REPEAT (then_ (MATCH_MP_TAC REAL_LE_LMUL) (REWRITE_TAC [NORM_POS_LE])), part, part2, hyp2, hyp3, sufficient12;
                sum (n..m)
                (\r. norm (s * (s - Cx (&1)) * Cx (&1) / Cx (&r) cpow (s + Cx (&1)))) <=
                norm (s * (s - Cx (&1))) *
                (&1 / &n + &1 / Re s) / exp (Re s * log (&n)) [sufficient10] by REWRITE_TAC [SUM_LMUL; COMPLEX_NORM_MUL; GSYM REAL_MUL_ASSOC], sufficient11;
              qed by ONCE_REWRITE_TAC [SIMPLE_COMPLEX_ARITH `a / b = a * Cx(&1) / b`], sufficient10;
            end;
            sum (n..m)
            (\x.
                 norm
                 ((s - Cx (&1)) / Cx (&x) cpow s -
                  (Cx (&1) / Cx (&x) cpow (s - Cx (&1)) -
                   Cx (&1) / Cx (&(x + 1)) cpow (s - Cx (&1))))) <=
            norm (s * (s - Cx (&1))) *
            (&1 / &n + &1 / Re s) / exp (Re s * log (&n)) [sufficient8] by MATCH_MP_TAC REAL_LE_TRANS, sufficient9;
            norm
            (vsum (n..m)
            (\r.
                 (s - Cx (&1)) / Cx (&r) cpow s -
                 (Cx (&1) / Cx (&r) cpow (s - Cx (&1)) -
                  Cx (&1) / Cx (&(r + 1)) cpow (s - Cx (&1))))) <=
            sum (n..m)
            (\x.
                 norm
                 ((s - Cx (&1)) / Cx (&x) cpow s -
                  (Cx (&1) / Cx (&x) cpow (s - Cx (&1)) -
                   Cx (&1) / Cx (&(x + 1)) cpow (s - Cx (&1)))))
            ==> norm
                (vsum (n..m)
                (\r.
                     (s - Cx (&1)) / Cx (&r) cpow s -
                     (Cx (&1) / Cx (&r) cpow (s - Cx (&1)) -
                      Cx (&1) / Cx (&(r + 1)) cpow (s - Cx (&1))))) <=
                norm (s * (s - Cx (&1))) *
                (&1 / &n + &1 / Re s) / exp (Re s * log (&n)) [sufficient7] by MATCH_MP_TAC (REAL_ARITH `a <= b ==> x <= a ==> x <= b`), sufficient8;
            (FINITE (n..m)
             ==> norm
                 (vsum (n..m)
                 (\r.
                      (s - Cx (&1)) / Cx (&r) cpow s -
                      (Cx (&1) / Cx (&r) cpow (s - Cx (&1)) -
                       Cx (&1) / Cx (&(r + 1)) cpow (s - Cx (&1))))) <=
                 sum (n..m)
                 (\x.
                      norm
                      ((\r.
                            (s - Cx (&1)) / Cx (&r) cpow s -
                            (Cx (&1) / Cx (&r) cpow (s - Cx (&1)) -
                             Cx (&1) / Cx (&(r + 1)) cpow (s - Cx (&1))))
                      x)))
            ==> norm
                (vsum (n..m)
                (\r.
                     (s - Cx (&1)) / Cx (&r) cpow s -
                     (Cx (&1) / Cx (&r) cpow (s - Cx (&1)) -
                      Cx (&1) / Cx (&(r + 1)) cpow (s - Cx (&1))))) <=
                norm (s * (s - Cx (&1))) *
                (&1 / &n + &1 / Re s) / exp (Re s * log (&n)) [sufficient6] by REWRITE_TAC [FINITE_NUMSEG], sufficient7;
          qed by W ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) lhand rand) VSUM_NORM)) lhand) snd), part, part2, hyp2, hyp3, sufficient6;
        end;
      qed by X_GEN_TAC `m:num`, part, part2, hyp2, sufficient5;
    qed by REWRITE_TAC [EVENTUALLY_SEQUENTIALLY], sufficient4;
    ((((==>) :bool->bool->bool)
      (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
         (\(m :num).
          (((vector_sub :real^2->real^2->real^2)
            (((complex_div :real^2->real^2->real^2)
              (((vector_sub :real^2->real^2->real^2) (s :real^2))
               ((Cx :real->real^2)
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
             ((((cpow) :real^2->real^2->real^2)
               ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
              (s :real^2))))
           (((vector_sub :real^2->real^2->real^2)
             (((complex_div :real^2->real^2->real^2)
               ((Cx :real->real^2)
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((((cpow) :real^2->real^2->real^2)
                ((Cx :real->real^2) ((real_of_num :num->real) (m :num))))
               (((vector_sub :real^2->real^2->real^2) (s :real^2))
                ((Cx :real->real^2)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))
            (((complex_div :real^2->real^2->real^2)
              ((Cx :real->real^2)
               ((real_of_num :num->real)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
             ((((cpow) :real^2->real^2->real^2)
               ((Cx :real->real^2)
                ((real_of_num :num->real)
                 ((((+) :num->num->num) (m :num))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
              (((vector_sub :real^2->real^2->real^2) (s :real^2))
               ((Cx :real->real^2)
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
        (((nearzeta :num->real^2->real^2) (n :num)) (s :real^2)))
       ((from :num->num->bool) (n :num))))
     ((((/\) :bool->bool->bool)
       (((~) :bool->bool)
        ((trivial_limit :(num)net->bool) (sequentially :(num)net))))
      ((((/\) :bool->bool->bool)
        (((((-->) :(num->real^2)->real^2->(num)net->bool)
           (\(m :num).
            (((vsum :(num->bool)->(num->real^2)->real^2)
              ((((..) :num->num->num->bool) (n :num)) (m :num)))
             (\(r :num).
              (((vector_sub :real^2->real^2->real^2)
                (((complex_div :real^2->real^2->real^2)
                  (((vector_sub :real^2->real^2->real^2) (s :real^2))
                   ((Cx :real->real^2)
                    ((real_of_num :num->real)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 ((((cpow) :real^2->real^2->real^2)
                   ((Cx :real->real^2) ((real_of_num :num->real) (r :num))))
                  (s :real^2))))
               (((vector_sub :real^2->real^2->real^2)
                 (((complex_div :real^2->real^2->real^2)
                   ((Cx :real->real^2)
                    ((real_of_num :num->real)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((((cpow) :real^2->real^2->real^2)
                    ((Cx :real->real^2)
                     ((real_of_num :num->real) (r :num))))
                   (((vector_sub :real^2->real^2->real^2) (s :real^2))
                    ((Cx :real->real^2)
                     ((real_of_num :num->real)
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                (((complex_div :real^2->real^2->real^2)
                  ((Cx :real->real^2)
                   ((real_of_num :num->real)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((cpow) :real^2->real^2->real^2)
                   ((Cx :real->real^2)
                    ((real_of_num :num->real)
                     ((((+) :num->num->num) (r :num))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                  (((vector_sub :real^2->real^2->real^2) (s :real^2))
                   ((Cx :real->real^2)
                    ((real_of_num :num->real)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))))))
          (((nearzeta :num->real^2->real^2) (n :num)) (s :real^2)))
         (sequentially :(num)net)))
       (((eventually :(num->bool)->(num)net->bool)
         (\(x :num).
          (((real_le :real->real->bool)
            ((vector_norm :real^2->real)
             ((\(m :num).
               (((vsum :(num->bool)->(num->real^2)->real^2)
                 ((((..) :num->num->num->bool) (n :num)) (m :num)))
                (\(r :num).
                 (((vector_sub :real^2->real^2->real^2)
                   (((complex_div :real^2->real^2->real^2)
                     (((vector_sub :real^2->real^2->real^2) (s :real^2))
                      ((Cx :real->real^2)
                       ((real_of_num :num->real)
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                    ((((cpow) :real^2->real^2->real^2)
                      ((Cx :real->real^2)
                       ((real_of_num :num->real) (r :num)))) (s :real^2))))
                  (((vector_sub :real^2->real^2->real^2)
                    (((complex_div :real^2->real^2->real^2)
                      ((Cx :real->real^2)
                       ((real_of_num :num->real)
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                     ((((cpow) :real^2->real^2->real^2)
                       ((Cx :real->real^2)
                        ((real_of_num :num->real) (r :num))))
                      (((vector_sub :real^2->real^2->real^2) (s :real^2))
                       ((Cx :real->real^2)
                        ((real_of_num :num->real)
                         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))
                   (((complex_div :real^2->real^2->real^2)
                     ((Cx :real->real^2)
                      ((real_of_num :num->real)
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                    ((((cpow) :real^2->real^2->real^2)
                      ((Cx :real->real^2)
                       ((real_of_num :num->real)
                        ((((+) :num->num->num) (r :num))
                         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                     (((vector_sub :real^2->real^2->real^2) (s :real^2))
                      ((Cx :real->real^2)
                       ((real_of_num :num->real)
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))))))
              (x :num))))
           (((real_mul :real->real->real)
             ((vector_norm :real^2->real)
              (((complex_mul :real^2->real^2->real^2) (s :real^2))
               (((vector_sub :real^2->real^2->real^2) (s :real^2))
                ((Cx :real->real^2)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))
            (((real_div :real->real->real)
              (((real_add :real->real->real)
                (((real_div :real->real->real)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                 ((real_of_num :num->real) (n :num))))
               (((real_div :real->real->real)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                ((Re :real^2->real) (s :real^2)))))
             ((exp :real->real)
              (((real_mul :real->real->real)
                ((Re :real^2->real) (s :real^2)))
               ((log :real->real) ((real_of_num :num->real) (n :num))))))))))
        (sequentially :(num)net))))) [sufficient2] by SIMP_TAC [sums; FROM_INTER_NUMSEG; TRIVIAL_LIMIT_SEQUENTIALLY], part, part2, sufficient3;
  qed by FIRST_ASSUM
    ((o) ((o) MP_TAC (SPEC `n:num`)) (MATCH_MP NEARZETA_CONVERGES)), part, part2, sufficient2;
qed by MATCH_MP_TAC (ISPEC `sequentially` LIM_NORM_UBOUND), sufficient;
|miz}));;

let NEARZETA_BOUND = Miz3_inline.prove
 (`!n s. ~(n = 0) /\ &0 < Re s
         ==> norm(nearzeta n s)
                  <= ((norm(s) + &1) pow 3 / Re s) / exp (Re s * log (&n))`,
  ("@binding:100/pnt.ml:2804:4:NEARZETA_BOUND:0", {miz|!n s. (~(n = 0) /\ &0 < Re s
==> norm (nearzeta n s) <=
    (norm s + &1) pow 3 / Re s / exp (Re s * log (&n)))
proof
  let n be num;
  let s be real^2;
  assume ~(n = 0) /\ &0 < Re s [hyp];
  norm (nearzeta n s) <=
  norm (s * (s - Cx (&1))) *
  (&1 / &n + &1 / Re s) / exp (Re s * log (&n)) [fact] by MATCH_MP NEARZETA_BOUND_SHARP, hyp;
  norm s <= norm s + &1 /\
  norm (s - Cx (&1)) * (inv (&n) + inv (Re s)) <=
  (norm s + &1) * (norm s + &1) * inv (Re s) [sufficient9]
  proof
    thus norm s <= norm s + &1 by REAL_ARITH_TAC, hyp;
    thus norm (s - Cx (&1)) * (inv (&n) + inv (Re s)) <=
    (norm s + &1) * (norm s + &1) * inv (Re s)
    proof
      norm (s - Cx (&1)) <= norm s + &1 /\
      inv (&n) + inv (Re s) <= (norm s + &1) * inv (Re s) [sufficient11]
      proof
        thus norm (s - Cx (&1)) <= norm s + &1
        proof
          norm (Cx (&1)) = &1 [sufficient16] by REWRITE_TAC [COMPLEX_NORM_CX; REAL_ABS_NUM];
        qed by MATCH_MP_TAC
          (NORM_ARITH `norm(y) = b ==> norm(x - y) <= norm(x) + b`), sufficient16;
        thus inv (&n) + inv (Re s) <= (norm s + &1) * inv (Re s)
        proof
          exists y. inv (&n) <= y /\ y <= norm s * inv (Re s) [sufficient13]
          proof
            take inv (&1);
            &1 * Re s <= norm s [sufficient15] by (MP_TAC (SPEC `s:complex` COMPLEX_NORM_GE_RE_IM) THEN REAL_ARITH_TAC), hyp;
            inv (&1) <= norm s * inv (Re s) [sufficient14] by ASM_SIMP_TAC [REAL_INV_1; GSYM real_div; REAL_LE_RDIV_EQ], hyp, sufficient15;
          qed by ASM_SIMP_TAC
            [REAL_LE_INV2;
            REAL_OF_NUM_LE;
            REAL_OF_NUM_LT;
            ARITH;
            ARITH_RULE `1 <= n <=> ~(n = 0)`], hyp, sufficient14;
          inv (&n) <= norm s * inv (Re s) [sufficient12] by MATCH_MP_TAC REAL_LE_TRANS, sufficient13;
        qed by REWRITE_TAC [REAL_ARITH `a + y <= (x + &1) * y <=> a <= x * y`], sufficient12;
      end;
      &0 <= norm (s - Cx (&1)) /\
      norm (s - Cx (&1)) <= norm s + &1 /\
      &0 <= inv (&n) + inv (Re s) /\
      inv (&n) + inv (Re s) <= (norm s + &1) * inv (Re s) [sufficient10] by ASM_SIMP_TAC
        [REAL_LE_MUL;
        NORM_POS_LE;
        REAL_LE_ADD;
        REAL_LE_INV_EQ;
        REAL_POS;
        REAL_LT_IMP_LE], hyp, sufficient11;
    qed by MATCH_MP_TAC REAL_LE_MUL2, sufficient10;
  end;
  &0 <= norm s /\
  norm s <= norm s + &1 /\
  &0 <= norm (s - Cx (&1)) * (inv (&n) + inv (Re s)) /\
  norm (s - Cx (&1)) * (inv (&n) + inv (Re s)) <=
  (norm s + &1) * (norm s + &1) * inv (Re s) [sufficient8] by ASM_SIMP_TAC
    [REAL_LE_MUL;
    NORM_POS_LE;
    REAL_LE_ADD;
    REAL_LE_INV_EQ;
    REAL_POS;
    REAL_LT_IMP_LE], hyp, sufficient9;
  norm s * norm (s - Cx (&1)) * (inv (&n) + inv (Re s)) <=
  (norm s + &1) * (norm s + &1) * (norm s + &1) * inv (Re s) [sufficient7] by MATCH_MP_TAC REAL_LE_MUL2, sufficient8;
  norm (s * (s - Cx (&1))) * (inv (&n) + inv (Re s)) <=
  ((norm s + &1) * (norm s + &1) * (norm s + &1)) * inv (Re s) [sufficient6] by REWRITE_TAC [COMPLEX_NORM_MUL; GSYM REAL_MUL_ASSOC], sufficient7;
  norm (s * (s - Cx (&1))) * (inv (&n) + inv (Re s)) <=
  (norm s + &1) pow 3 * inv (Re s) [sufficient5] by REWRITE_TAC [REAL_RING `(x pow 3):real = x * x * x`], sufficient6;
  norm (s * (s - Cx (&1))) * (&1 * inv (&n) + &1 * inv (Re s)) <=
  (norm s + &1) pow 3 * inv (Re s) /\
  &0 <= inv (exp (Re s * log (&n))) [sufficient4] by REWRITE_TAC [REAL_LE_INV_EQ; REAL_EXP_POS_LE; REAL_MUL_LID], sufficient5;
  (norm (s * (s - Cx (&1))) * (&1 * inv (&n) + &1 * inv (Re s))) *
  inv (exp (Re s * log (&n))) <=
  ((norm s + &1) pow 3 * inv (Re s)) * inv (exp (Re s * log (&n))) [sufficient3] by MATCH_MP_TAC REAL_LE_RMUL, sufficient4;
  norm (s * (s - Cx (&1))) *
  (&1 / &n + &1 / Re s) / exp (Re s * log (&n)) <=
  (norm s + &1) pow 3 / Re s / exp (Re s * log (&n)) [sufficient2] by REWRITE_TAC [real_div; REAL_MUL_ASSOC], sufficient3;
  norm (nearzeta n s) <=
  norm (s * (s - Cx (&1))) *
  (&1 / &n + &1 / Re s) / exp (Re s * log (&n))
  ==> norm (nearzeta n s) <=
      (norm s + &1) pow 3 / Re s / exp (Re s * log (&n)) [sufficient] by MATCH_MP_TAC (REAL_ARITH `a <= b ==> x <= a ==> x <= b`), sufficient2;
qed by MATCH_MP_TAC, sufficient, fact;
|miz}));;

let NEARNEWMAN_EXISTS = prove
 (`?f. !s. s IN {s | Re(s) > &1 / &2}
           ==> ((\p. clog(Cx(&p)) / Cx(&p) * nearzeta p s -
                     clog(Cx(&p)) / (Cx(&p) cpow s * (Cx(&p) cpow s - Cx(&1))))
                sums (f s)) {p | prime p} /\
               f complex_differentiable (at s)`,
  MATCH_MP_TAC SERIES_DIFFERENTIABLE_COMPARISON_COMPLEX THEN
  REWRITE_TAC[OPEN_HALFSPACE_RE_GT] THEN
  REWRITE_TAC[IN_ELIM_THM; real_gt] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_SUB THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_MUL_AT THEN CONJ_TAC THENL
       [ALL_TAC;
        REWRITE_TAC[ETA_AX] THEN
        MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_NEARZETA THEN
        CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
        FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_NZ) THEN ARITH_TAC];
      ALL_TAC] THEN
    COMPLEX_DIFFERENTIABLE_TAC THEN
    ASM_SIMP_TAC[COMPLEX_ENTIRE; CPOW_EQ_0; CX_INJ; REAL_OF_NUM_EQ;
                 COMPLEX_SUB_0; PRIME_IMP_NZ; PRIME_GE_2; CPOW_NUM_NE_1;
                 REAL_ARITH `&1 / &2 < x ==> &0 < x`];
    ALL_TAC] THEN
  X_GEN_TAC `s:complex` THEN STRIP_TAC THEN
  EXISTS_TAC `min (&1 / &2) ((Re s - &1 / &2) / &2)` THEN
  EXISTS_TAC `\p. Cx(&2 * (norm(s:complex) + &2) pow 3 + &2) *
                  clog(Cx(&p)) /
                  Cx(&p) cpow (Cx(&1 + (Re s - &1 / &2) / &4))` THEN
  EXISTS_TAC `5` THEN CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUMMABLE_COMPLEX_LMUL THEN
    MATCH_MP_TAC SUMMABLE_SUBSET_COMPLEX THEN EXISTS_TAC `from 1` THEN
    SIMP_TAC[IN_FROM; SUBSET; IN_ELIM_THM; GSYM CX_LOG; CPOW_REAL_REAL;
             RE_CX; REAL_CX; REAL_OF_NUM_LT; LE_1; PRIME_IMP_NZ] THEN
    SIMP_TAC[GSYM CX_DIV; REAL_CX; RE_CX; LOG_POS; REAL_OF_NUM_LE;
             REAL_LE_DIV; REAL_EXP_POS_LE] THEN
    REWRITE_TAC[summable] THEN
    EXISTS_TAC
     `--(complex_derivative zeta (Cx(&1 + (Re s - &1 / &2) / &4)))` THEN
    GEN_REWRITE_TAC (RATOR_CONV o LAND_CONV o ABS_CONV)
     [GSYM COMPLEX_NEG_NEG] THEN
    MATCH_MP_TAC SERIES_NEG THEN
    REWRITE_TAC[complex_div; GSYM COMPLEX_MUL_LNEG] THEN
    REWRITE_TAC[GSYM complex_div] THEN
    MATCH_MP_TAC COMPLEX_DERIVATIVE_ZETA_CONVERGES THEN
    REWRITE_TAC[RE_CX] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THEN X_GEN_TAC `p:num` THENL
   [SIMP_TAC[CPOW_REAL_REAL; REAL_CX; RE_CX; GSYM CX_LOG; REAL_OF_NUM_LT;
             LT_NZ; PRIME_IMP_NZ; GSYM CX_DIV; GSYM CX_MUL] THEN
    DISCH_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 <= &2 * x + &2`) THEN
      MATCH_MP_TAC REAL_POW_LE THEN NORM_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
      ASM_SIMP_TAC[LOG_POS; REAL_OF_NUM_LE; ARITH_RULE `2 <= p ==> 1 <= p`;
                   PRIME_GE_2]];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN
  REWRITE_TAC[IN_BALL; REAL_LT_MIN; dist] THEN STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
  MATCH_MP_TAC(REAL_ARITH
   `x <= a * b /\ a * b <= abs a * b ==> x <= abs a * b`) THEN
  SIMP_TAC[REAL_LE_RMUL; NORM_POS_LE; REAL_ABS_LE] THEN
  GEN_REWRITE_TAC RAND_CONV [REAL_ADD_RDISTRIB] THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm(x) <= a /\ norm(y) <= b ==> norm(x - y) <= a + b`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[CPOW_ADD; CX_ADD; CPOW_N; CX_INJ; REAL_OF_NUM_EQ] THEN
    ASM_SIMP_TAC[complex_div; COMPLEX_INV_MUL; COMPLEX_MUL_ASSOC] THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ; GSYM complex_div] THEN
    ONCE_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_DIV] THEN
    REWRITE_TAC[COMPLEX_POW_1; real_div] THEN
    ONCE_REWRITE_TAC[AC REAL_MUL_AC `x * a * b:real = a * x * b`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) NEARZETA_BOUND o lhand o snd) THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b ==> c) ==> (a ==> b) ==> c`) THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[PRIME_IMP_NZ] THEN
      MP_TAC(SPEC `s - z:complex` COMPLEX_NORM_GE_RE_IM) THEN
      REWRITE_TAC[RE_SUB] THEN ASM_REAL_ARITH_TAC;
      DISCH_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> x <= a ==> x <= b`) THEN
    ONCE_REWRITE_TAC[REAL_ARITH `(&2 * x) * y = x * &2 * y`] THEN
    REWRITE_TAC[real_div; GSYM REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[NORM_POS_LE; REAL_POW_LE; REAL_LE_INV_EQ; REAL_LE_MUL;
                 REAL_LT_IMP_LE; REAL_POS; REAL_LE_ADD; GSYM REAL_INV_MUL;
                 REAL_EXP_POS_LE] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_NORM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_INV_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE; REAL_EXP_POS_LE] THEN
    CONJ_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_INV_INV] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN
      MP_TAC(SPEC `s - z:complex` COMPLEX_NORM_GE_RE_IM) THEN
      REWRITE_TAC[RE_SUB] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[NORM_CPOW_REAL; REAL_CX; RE_CX; REAL_OF_NUM_LT; PRIME_IMP_NZ;
                 LT_NZ] THEN
    REWRITE_TAC[GSYM REAL_EXP_NEG; REAL_EXP_MONO_LE] THEN
    REWRITE_TAC[REAL_ARITH `--(a * p) <= --(b * p) <=> b * p <= a * p`] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[LOG_POS; REAL_OF_NUM_LE; ARITH_RULE `2 <= p ==> 1 <= p`;
                 PRIME_GE_2] THEN
    MP_TAC(SPEC `s - z:complex` COMPLEX_NORM_GE_RE_IM) THEN
    REWRITE_TAC[RE_SUB] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `!y:complex. norm(x) <= &2 * norm(y) /\ norm(y) <= a
                ==> norm(x) <= &2 * a`) THEN
  EXISTS_TAC `clog(Cx(&p)) / Cx(&p) cpow (z + z)` THEN CONJ_TAC THENL
   [REWRITE_TAC[CPOW_ADD; complex_div; COMPLEX_MUL_ASSOC; COMPLEX_INV_MUL] THEN
    REWRITE_TAC[GSYM complex_div] THEN
    ONCE_REWRITE_TAC[COMPLEX_NORM_DIV] THEN
    ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
    REWRITE_TAC[real_div; GSYM REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM REAL_INV_INV] THEN
    REWRITE_TAC[GSYM REAL_INV_MUL] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
    REWRITE_TAC[REAL_ARITH `&0 < x * inv(&2) <=> &0 < x`; COMPLEX_NORM_NZ] THEN
    ASM_SIMP_TAC[CPOW_EQ_0; CX_INJ; REAL_OF_NUM_EQ; PRIME_IMP_NZ;
                 COMPLEX_VEC_0] THEN
    MATCH_MP_TAC(NORM_ARITH
     `&2 <= norm(a) /\ norm(b) = &1 ==> norm(a) * inv(&2) <= norm(a - b)`) THEN
    REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
    ASM_SIMP_TAC[NORM_CPOW_REAL; REAL_CX; RE_CX; REAL_OF_NUM_LT;
                 ARITH_RULE `5 <= p ==> 0 < p`] THEN
    SUBST1_TAC(SYM(MATCH_MP EXP_LOG (REAL_ARITH `&0 < &2`))) THEN
    REWRITE_TAC[REAL_EXP_MONO_LE] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&1 / &2 * log(&4)` THEN
    SIMP_TAC[REAL_ARITH `l <= &1 / &2 * x <=> &2 * l <= x`;
             GSYM LOG_POW; REAL_OF_NUM_LT; ARITH] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[REAL_LE_REFL] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[REAL_LE_DIV; REAL_POS; LOG_POS; REAL_OF_NUM_LE; ARITH;
                 LOG_MONO_LE_IMP; REAL_OF_NUM_LT;
                 ARITH_RULE `5 <= p ==> 4 <= p`] THEN
    MP_TAC(SPEC `s - z:complex` COMPLEX_NORM_GE_RE_IM) THEN
    REWRITE_TAC[RE_SUB] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_DIV; real_div] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
  ASM_SIMP_TAC[NORM_CPOW_REAL; REAL_CX; RE_CX; REAL_OF_NUM_LT;
               ARITH_RULE `5 <= p ==> 0 < p`] THEN
  REWRITE_TAC[GSYM REAL_EXP_NEG; REAL_EXP_MONO_LE] THEN
  REWRITE_TAC[REAL_ARITH `--(a * p) <= --(b * p) <=> b * p <= a * p`] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_SIMP_TAC[LOG_POS; REAL_OF_NUM_LE; ARITH_RULE `2 <= p ==> 1 <= p`;
               PRIME_GE_2] THEN
  MP_TAC(SPEC `s - z:complex` COMPLEX_NORM_GE_RE_IM) THEN
  REWRITE_TAC[RE_SUB; RE_ADD] THEN ASM_REAL_ARITH_TAC);;

let nearnewman = new_specification ["nearnewman"] NEARNEWMAN_EXISTS;;

let [CONVERGES_NEARNEWMAN; COMPLEX_DIFFERENTIABLE_NEARNEWMAN] =
  [(Miz3_inline.theorem "@binding:100/pnt.ml:2990:5:CONVERGES_NEARNEWMAN:0" {miz|!s.
    real_lt (real_div (real_of_num 1) (real_of_num 2)) (Re s)
    ==> ((\p.
              vector_sub
              (complex_mul
               (complex_div (clog (Cx (real_of_num p)))
               (Cx (real_of_num p)))
              (nearzeta p s))
              (complex_div (clog (Cx (real_of_num p)))
              (complex_mul (Cx (real_of_num p) cpow s)
              (vector_sub (Cx (real_of_num p) cpow s)
              (Cx (real_of_num 1)))))) sums
         nearnewman s)
        {p | prime p} [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (CONJUNCTS\n     (REWRITE_RULE\n        [FORALL_AND_THM;\n        IN_ELIM_THM;\n        real_gt;\n        TAUT (parse_term \"a ==> b /\\\\ c <=> (a ==> b) /\\\\ (a ==> c)\")]\n        nearnewman)) 0)";
|miz});(Miz3_inline.theorem "@binding:100/pnt.ml:2990:27:COMPLEX_DIFFERENTIABLE_NEARNEWMAN:0" {miz|!s.
    real_lt (real_div (real_of_num 1) (real_of_num 2)) (Re s)
    ==> nearnewman complex_differentiable at s [1] by exec_tactic "ACCEPT_TAC (List.nth\n  (CONJUNCTS\n     (REWRITE_RULE\n        [FORALL_AND_THM;\n        IN_ELIM_THM;\n        real_gt;\n        TAUT (parse_term \"a ==> b /\\\\ c <=> (a ==> b) /\\\\ (a ==> c)\")]\n        nearnewman)) 1)";
|miz})];;

let newman = new_definition
 `newman(s) = (nearnewman(s) - (complex_derivative zeta s / zeta s)) /
              (s - Cx(&1))`;;

(* ------------------------------------------------------------------------- *)
(* Careful correlation of singularities of the various functions.            *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_DERIVATIVE_ZETA = Miz3_inline.prove
 (`!s. &0 < Re s /\ ~(s = Cx(&1))
       ==> complex_derivative zeta s =
                complex_derivative (nearzeta 1) s / (s - Cx(&1)) -
                (nearzeta 1 s + Cx(&1)) / (s - Cx(&1)) pow 2`,
  ("@binding:100/pnt.ml:3003:4:COMPLEX_DERIVATIVE_ZETA:0", {miz|!s.
    real_lt (real_of_num 0) (Re s) /\ ~(s = Cx (real_of_num 1))
    ==> complex_derivative zeta s =
        vector_sub
        (complex_div (complex_derivative (nearzeta 1) s)
        (vector_sub s (Cx (real_of_num 1))))
        (complex_div (vector_add (nearzeta 1 s) (Cx (real_of_num 1)))
        (complex_pow (vector_sub s (Cx (real_of_num 1))) 2)) [1]
proof
  !s.
      ~(s = Cx (real_of_num 1))
      ==> real_lt (real_of_num 0) (Re s)
      ==> complex_derivative zeta s =
          vector_sub
          (complex_div (complex_derivative (nearzeta 1) s)
          (vector_sub s (Cx (real_of_num 1))))
          (complex_div (vector_add (nearzeta 1 s) (Cx (real_of_num 1)))
          (complex_pow (vector_sub s (Cx (real_of_num 1))) 2)) [2]
  proof
    let s be real^2;
    assume ~(s = Cx (real_of_num 1)) [3];
    assume real_lt (real_of_num 0) (Re s) [4];
    !w.
    real_lt (distance (w,s)) (distance (Cx (real_of_num 1),s))
    ==> complex_mul (vector_add (nearzeta 1 w) (Cx (real_of_num 1)))
    (complex_inv (vector_sub w (Cx (real_of_num 1)))) =
    (if w = Cx (real_of_num 1)
     then complex_derivative (nearzeta 1) (Cx (real_of_num 1))
     else complex_mul (vector_add (nearzeta 1 w) (Cx (real_of_num 1)))
        (complex_inv (vector_sub w (Cx (real_of_num 1))))) [5]
    proof
      let w be real^2;
      w = Cx (real_of_num 1)
      ==> real_lt (distance (w,s)) (distance (Cx (real_of_num 1),s))
      ==> complex_mul (vector_add (nearzeta 1 w) (Cx (real_of_num 1)))
          (complex_inv (vector_sub w (Cx (real_of_num 1)))) =
          complex_derivative (nearzeta 1) (Cx (real_of_num 1)) [6]
      proof
        assume w = Cx (real_of_num 1) [7];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [REAL_LT_REFL]),4,3,7;
      ~(w = Cx (real_of_num 1))
      ==> real_lt (distance (w,s)) (distance (Cx (real_of_num 1),s))
      ==> complex_mul (vector_add (nearzeta 1 w) (Cx (real_of_num 1)))
          (complex_inv (vector_sub w (Cx (real_of_num 1)))) =
          complex_mul (vector_add (nearzeta 1 w) (Cx (real_of_num 1)))
          (complex_inv (vector_sub w (Cx (real_of_num 1)))) [8]
      proof
        assume ~(w = Cx (real_of_num 1)) [9];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [REAL_LT_REFL]),4,3,9;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),4,3,6,8;
    !x'.
    real_lt (distance (x',s)) (distance (Cx (real_of_num 1),s))
    ==> complex_mul (vector_add (nearzeta 1 x') (Cx (real_of_num 1)))
    (complex_inv (vector_sub x' (Cx (real_of_num 1)))) =
    (if x' = Cx (real_of_num 1)
     then complex_derivative (nearzeta 1) (Cx (real_of_num 1))
     else complex_mul (vector_add (nearzeta 1 x') (Cx (real_of_num 1)))
        (complex_inv (vector_sub x' (Cx (real_of_num 1))))) [10]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "w:complex")),4,3,5;
    (!x.
    x IN {s | real_gt (Re s) (real_of_num 0)}
    ==> (?f'. (nearzeta 1 has_complex_derivative f') (at x)))
    ==> nearzeta 1 complex_differentiable at s [11]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [IN_ELIM_THM; GSYM complex_differentiable; real_gt]),4,3;
    (1 <= 1 ==> nearzeta 1 holomorphic_on {s | real_gt (Re s) (real_of_num 0)})
    ==> nearzeta 1 complex_differentiable at s [12]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [ARITH; HOLOMORPHIC_ON_OPEN; OPEN_HALFSPACE_RE_GT]),4,3,11;
    nearzeta 1 complex_differentiable at s [13]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (SPEC (parse_term "1") HOLOMORPHIC_NEARZETA)),4,3,12;
    ((\z. nearzeta 1 z) has_complex_derivative complex_derivative (nearzeta 1) s)
    (at s) [14]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE; ETA_AX]),4,3,13;
    ((\z. nearzeta 1 z) has_complex_derivative complex_derivative (nearzeta 1) s)
    (at s) /\
    ((\z. Cx (real_of_num 1)) has_complex_derivative Cx (real_of_num 0)) (at s) [15]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [HAS_COMPLEX_DERIVATIVE_CONST]),4,3,14;
    ((\z. vector_add (nearzeta 1 z) (Cx (real_of_num 1))) has_complex_derivative
    vector_add (complex_derivative (nearzeta 1) s) (Cx (real_of_num 0)))
    (at s) [16]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_ADD),4,3,15;
    ((\z. vector_add (nearzeta 1 z) (Cx (real_of_num 1))) has_complex_derivative
    complex_derivative (nearzeta 1) s)
    (at s) [17]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM COMPLEX_ADD_RID]),4,3,16;
    real_lt (real_of_num 0) (Re s)
    ==> ~(s = Cx (real_of_num 1))
    ==> ~(vector_sub s (Cx (real_of_num 1)) = Cx (real_of_num 0)) /\
    complex_div
    (vector_neg (vector_sub (Cx (real_of_num 1)) (Cx (real_of_num 0))))
    (complex_pow (vector_sub s (Cx (real_of_num 1))) 2) =
    complex_div (vector_neg (Cx (real_of_num 1)))
    (complex_pow (vector_sub s (Cx (real_of_num 1))) 2) [18]
      from CONV_TAC COMPLEX_FIELD;
    ~(vector_sub s (Cx (real_of_num 1)) = Cx (real_of_num 0)) /\
    complex_div
    (vector_neg (vector_sub (Cx (real_of_num 1)) (Cx (real_of_num 0))))
    (complex_pow (vector_sub s (Cx (real_of_num 1))) 2) =
    complex_div (vector_neg (Cx (real_of_num 1)))
    (complex_pow (vector_sub s (Cx (real_of_num 1))) 2) [19]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),4,3,18;
    ((\z. complex_inv (vector_sub z (Cx (real_of_num 1)))) has_complex_derivative
    complex_div (vector_neg (Cx (real_of_num 1)))
    (complex_pow (vector_sub s (Cx (real_of_num 1))) 2))
    (at s) [20]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (COMPLEX_DIFF_TAC),4,3,19;
    ((\z. vector_add (nearzeta 1 z) (Cx (real_of_num 1))) has_complex_derivative
    complex_derivative (nearzeta 1) s)
    (at s) /\
    ((\z. complex_inv (vector_sub z (Cx (real_of_num 1)))) has_complex_derivative
    complex_div (vector_neg (Cx (real_of_num 1)))
    (complex_pow (vector_sub s (Cx (real_of_num 1))) 2))
    (at s) [21] by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,17,20;
    vector_add
    (complex_mul (vector_add (nearzeta 1 s) (Cx (real_of_num 1)))
    (complex_div (vector_neg (Cx (real_of_num 1)))
    (complex_pow (vector_sub s (Cx (real_of_num 1))) 2)))
    (complex_mul (complex_derivative (nearzeta 1) s)
    (complex_inv (vector_sub s (Cx (real_of_num 1))))) =
    vector_sub
    (complex_mul (complex_derivative (nearzeta 1) s)
    (complex_inv (vector_sub s (Cx (real_of_num 1)))))
    (complex_mul (vector_add (nearzeta 1 s) (Cx (real_of_num 1)))
    (complex_inv (complex_pow (vector_sub s (Cx (real_of_num 1))) 2))) [22]
      by MIZ3_HOL_CONTEXT [""; ""] (SIMPLE_COMPLEX_ARITH_TAC),4,3;
    ((\x.
    complex_mul (vector_add (nearzeta 1 x) (Cx (real_of_num 1)))
    (complex_inv (vector_sub x (Cx (real_of_num 1))))) has_complex_derivative
    vector_add
    (complex_mul (vector_add (nearzeta 1 s) (Cx (real_of_num 1)))
    (complex_div (vector_neg (Cx (real_of_num 1)))
    (complex_pow (vector_sub s (Cx (real_of_num 1))) 2)))
    (complex_mul (complex_derivative (nearzeta 1) s)
    (complex_inv (vector_sub s (Cx (real_of_num 1)))))) =
    ((\s.
    complex_mul (vector_add (nearzeta 1 s) (Cx (real_of_num 1)))
    (complex_inv (vector_sub s (Cx (real_of_num 1))))) has_complex_derivative
    vector_sub
    (complex_mul (complex_derivative (nearzeta 1) s)
    (complex_inv (vector_sub s (Cx (real_of_num 1)))))
    (complex_mul (vector_add (nearzeta 1 s) (Cx (real_of_num 1)))
    (complex_inv (complex_pow (vector_sub s (Cx (real_of_num 1))) 2)))) [23]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_TERM_TAC),4,3,22;
    ((\x.
    complex_mul (vector_add (nearzeta 1 x) (Cx (real_of_num 1)))
    (complex_inv (vector_sub x (Cx (real_of_num 1))))) has_complex_derivative
    vector_add
    (complex_mul (vector_add (nearzeta 1 s) (Cx (real_of_num 1)))
    (complex_div (vector_neg (Cx (real_of_num 1)))
    (complex_pow (vector_sub s (Cx (real_of_num 1))) 2)))
    (complex_mul (complex_derivative (nearzeta 1) s)
    (complex_inv (vector_sub s (Cx (real_of_num 1))))))
    (at s) =
    ((\s.
    complex_mul (vector_add (nearzeta 1 s) (Cx (real_of_num 1)))
    (complex_inv (vector_sub s (Cx (real_of_num 1))))) has_complex_derivative
    vector_sub
    (complex_mul (complex_derivative (nearzeta 1) s)
    (complex_inv (vector_sub s (Cx (real_of_num 1)))))
    (complex_mul (vector_add (nearzeta 1 s) (Cx (real_of_num 1)))
    (complex_inv (complex_pow (vector_sub s (Cx (real_of_num 1))) 2))))
    (at s) [24] by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_THM_TAC),4,3,23;
    ((\x.
    complex_mul (vector_add (nearzeta 1 x) (Cx (real_of_num 1)))
    (complex_inv (vector_sub x (Cx (real_of_num 1))))) has_complex_derivative
    vector_add
    (complex_mul (vector_add (nearzeta 1 s) (Cx (real_of_num 1)))
    (complex_div (vector_neg (Cx (real_of_num 1)))
    (complex_pow (vector_sub s (Cx (real_of_num 1))) 2)))
    (complex_mul (complex_derivative (nearzeta 1) s)
    (complex_inv (vector_sub s (Cx (real_of_num 1))))))
    (at s)
    ==> ((\s.
    complex_mul (vector_add (nearzeta 1 s) (Cx (real_of_num 1)))
    (complex_inv (vector_sub s (Cx (real_of_num 1))))) has_complex_derivative
    vector_sub
    (complex_mul (complex_derivative (nearzeta 1) s)
    (complex_inv (vector_sub s (Cx (real_of_num 1)))))
    (complex_mul (vector_add (nearzeta 1 s) (Cx (real_of_num 1)))
    (complex_inv (complex_pow (vector_sub s (Cx (real_of_num 1))) 2))))
    (at s) [25]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC EQ_IMP),4,3,24;
    (((\z. vector_add (nearzeta 1 z) (Cx (real_of_num 1))) has_complex_derivative
    complex_derivative (nearzeta 1) s)
    (at s) /\
    ((\z. complex_inv (vector_sub z (Cx (real_of_num 1)))) has_complex_derivative
    complex_div (vector_neg (Cx (real_of_num 1)))
    (complex_pow (vector_sub s (Cx (real_of_num 1))) 2))
    (at s)
    ==> ((\x.
     complex_mul (vector_add (nearzeta 1 x) (Cx (real_of_num 1)))
     (complex_inv (vector_sub x (Cx (real_of_num 1))))) has_complex_derivative
    vector_add
    (complex_mul (vector_add (nearzeta 1 s) (Cx (real_of_num 1)))
    (complex_div (vector_neg (Cx (real_of_num 1)))
    (complex_pow (vector_sub s (Cx (real_of_num 1))) 2)))
    (complex_mul (complex_derivative (nearzeta 1) s)
    (complex_inv (vector_sub s (Cx (real_of_num 1))))))
    (at s))
    ==> ((\s.
    complex_mul (vector_add (nearzeta 1 s) (Cx (real_of_num 1)))
    (complex_inv (vector_sub s (Cx (real_of_num 1))))) has_complex_derivative
    vector_sub
    (complex_mul (complex_derivative (nearzeta 1) s)
    (complex_inv (vector_sub s (Cx (real_of_num 1)))))
    (complex_mul (vector_add (nearzeta 1 s) (Cx (real_of_num 1)))
    (complex_inv (complex_pow (vector_sub s (Cx (real_of_num 1))) 2))))
    (at s) [26] by MIZ3_HOL_BRANCHES [""; ""] 2 (ANTS_TAC),4,3,21,25;
    (((\z. vector_add (nearzeta 1 z) (Cx (real_of_num 1))) has_complex_derivative
    complex_derivative (nearzeta 1) s)
    (at s) /\
    ((\z. complex_inv (vector_sub z (Cx (real_of_num 1)))) has_complex_derivative
    complex_div (vector_neg (Cx (real_of_num 1)))
    (complex_pow (vector_sub s (Cx (real_of_num 1))) 2))
    (at s)
    ==> ((\x.
     complex_mul
     ((\z. vector_add (nearzeta 1 z) (Cx (real_of_num 1))) x)
     ((\z. complex_inv (vector_sub z (Cx (real_of_num 1)))) x)) has_complex_derivative
    vector_add
    (complex_mul ((\z. vector_add (nearzeta 1 z) (Cx (real_of_num 1))) s)
    (complex_div (vector_neg (Cx (real_of_num 1)))
    (complex_pow (vector_sub s (Cx (real_of_num 1))) 2)))
    (complex_mul (complex_derivative (nearzeta 1) s)
    ((\z. complex_inv (vector_sub z (Cx (real_of_num 1)))) s)))
    (at s))
    ==> ((\s.
    complex_mul (vector_add (nearzeta 1 s) (Cx (real_of_num 1)))
    (complex_inv (vector_sub s (Cx (real_of_num 1))))) has_complex_derivative
    vector_sub
    (complex_mul (complex_derivative (nearzeta 1) s)
    (complex_inv (vector_sub s (Cx (real_of_num 1)))))
    (complex_mul (vector_add (nearzeta 1 s) (Cx (real_of_num 1)))
    (complex_inv (complex_pow (vector_sub s (Cx (real_of_num 1))) 2))))
    (at s) [27]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [])),4,3,26;
    ((\s.
    complex_mul (vector_add (nearzeta 1 s) (Cx (real_of_num 1)))
    (complex_inv (vector_sub s (Cx (real_of_num 1))))) has_complex_derivative
    vector_sub
    (complex_mul (complex_derivative (nearzeta 1) s)
    (complex_inv (vector_sub s (Cx (real_of_num 1)))))
    (complex_mul (vector_add (nearzeta 1 s) (Cx (real_of_num 1)))
    (complex_inv (complex_pow (vector_sub s (Cx (real_of_num 1))) 2))))
    (at s) [28] by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (SPECL
     [parse_term "\\z. nearzeta 1 z + Cx(&1)";
     parse_term "complex_derivative(nearzeta 1) s";
     parse_term "\\z. inv(z - Cx(&1))";
     parse_term "--Cx(&1) / (s - Cx(&1)) pow 2";
     parse_term "s:complex"] HAS_COMPLEX_DERIVATIVE_MUL_AT)),4,3,27;
    (!x'.
    real_lt (distance (x',s)) (distance (Cx (real_of_num 1),s))
    ==> complex_mul (vector_add (nearzeta 1 x') (Cx (real_of_num 1)))
    (complex_inv (vector_sub x' (Cx (real_of_num 1)))) =
    (if x' = Cx (real_of_num 1)
     then complex_derivative (nearzeta 1) (Cx (real_of_num 1))
     else complex_mul (vector_add (nearzeta 1 x') (Cx (real_of_num 1)))
         (complex_inv (vector_sub x' (Cx (real_of_num 1)))))) /\
    ((\s.
    complex_mul (vector_add (nearzeta 1 s) (Cx (real_of_num 1)))
    (complex_inv (vector_sub s (Cx (real_of_num 1))))) has_complex_derivative
    vector_sub
    (complex_mul (complex_derivative (nearzeta 1) s)
    (complex_inv (vector_sub s (Cx (real_of_num 1)))))
    (complex_mul (vector_add (nearzeta 1 s) (Cx (real_of_num 1)))
    (complex_inv (complex_pow (vector_sub s (Cx (real_of_num 1))) 2))))
    (at s) [29] by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,10,28;
    real_lt (real_of_num 0) (distance (Cx (real_of_num 1),s)) /\
    (!x'.
    real_lt (distance (x',s)) (distance (Cx (real_of_num 1),s))
    ==> (\s.
        complex_mul (vector_add (nearzeta 1 s) (Cx (real_of_num 1)))
        (complex_inv (vector_sub s (Cx (real_of_num 1)))))
    x' =
    (\s.
        if s = Cx (real_of_num 1)
        then complex_derivative (nearzeta 1) (Cx (real_of_num 1))
        else complex_mul
             (vector_add (nearzeta 1 s) (Cx (real_of_num 1)))
             (complex_inv (vector_sub s (Cx (real_of_num 1)))))
    x') /\
    ((\s.
    complex_mul (vector_add (nearzeta 1 s) (Cx (real_of_num 1)))
    (complex_inv (vector_sub s (Cx (real_of_num 1))))) has_complex_derivative
    vector_sub
    (complex_mul (complex_derivative (nearzeta 1) s)
    (complex_inv (vector_sub s (Cx (real_of_num 1)))))
    (complex_mul (vector_add (nearzeta 1 s) (Cx (real_of_num 1)))
    (complex_inv (complex_pow (vector_sub s (Cx (real_of_num 1))) 2))))
    (at s) [30]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [DIST_POS_LT])),4,3,29;
    ?d.
    real_lt (real_of_num 0) d /\
    (!x'.
    real_lt (distance (x',s)) d
    ==> (\s.
            complex_mul
            (vector_add (nearzeta 1 s) (Cx (real_of_num 1)))
            (complex_inv (vector_sub s (Cx (real_of_num 1)))))
       x' =
       (\s.
            if s = Cx (real_of_num 1)
            then complex_derivative (nearzeta 1) (Cx (real_of_num 1))
            else complex_mul
                 (vector_add (nearzeta 1 s) (Cx (real_of_num 1)))
                 (complex_inv (vector_sub s (Cx (real_of_num 1)))))
       x') /\
    ((\s.
    complex_mul (vector_add (nearzeta 1 s) (Cx (real_of_num 1)))
    (complex_inv (vector_sub s (Cx (real_of_num 1))))) has_complex_derivative
    vector_sub
    (complex_mul (complex_derivative (nearzeta 1) s)
    (complex_inv (vector_sub s (Cx (real_of_num 1)))))
    (complex_mul (vector_add (nearzeta 1 s) (Cx (real_of_num 1)))
    (complex_inv (complex_pow (vector_sub s (Cx (real_of_num 1))) 2))))
    (at s) [31]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "dist(Cx(&1),s)"))),4,3,30;
    ?f d.
    real_lt (real_of_num 0) d /\
    (!x'.
    real_lt (distance (x',s)) d
    ==> f x' =
       (\s.
            if s = Cx (real_of_num 1)
            then complex_derivative (nearzeta 1) (Cx (real_of_num 1))
            else complex_mul
                 (vector_add (nearzeta 1 s) (Cx (real_of_num 1)))
                 (complex_inv (vector_sub s (Cx (real_of_num 1)))))
       x') /\
    (f has_complex_derivative
    vector_sub
    (complex_mul (complex_derivative (nearzeta 1) s)
    (complex_inv (vector_sub s (Cx (real_of_num 1)))))
    (complex_mul (vector_add (nearzeta 1 s) (Cx (real_of_num 1)))
    (complex_inv (complex_pow (vector_sub s (Cx (real_of_num 1))) 2))))
    (at s) [32]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "\\s. (nearzeta 1 s + Cx(&1)) * inv(s - Cx(&1))"))),4,3,31;
    ((\s.
    if s = Cx (real_of_num 1)
     then complex_derivative (nearzeta 1) (Cx (real_of_num 1))
     else complex_mul (vector_add (nearzeta 1 s) (Cx (real_of_num 1)))
     (complex_inv (vector_sub s (Cx (real_of_num 1))))) has_complex_derivative
    vector_sub
    (complex_mul (complex_derivative (nearzeta 1) s)
    (complex_inv (vector_sub s (Cx (real_of_num 1)))))
    (complex_mul (vector_add (nearzeta 1 s) (Cx (real_of_num 1)))
    (complex_inv (complex_pow (vector_sub s (Cx (real_of_num 1))) 2))))
    (at s) [33]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_AT),4,3,32;
    ((\s.
    if s = Cx (real_of_num 1)
     then complex_derivative (nearzeta 1) (Cx (real_of_num 1))
     else complex_div
     (vector_add (nearzeta 1 s)
     (complex_div (Cx (real_of_num 1))
     (Cx (real_of_num 1) cpow vector_sub s (Cx (real_of_num 1)))))
     (vector_sub s (Cx (real_of_num 1)))) has_complex_derivative
    vector_sub
    (complex_div (complex_derivative (nearzeta 1) s)
    (vector_sub s (Cx (real_of_num 1))))
    (complex_div (vector_add (nearzeta 1 s) (Cx (real_of_num 1)))
    (complex_pow (vector_sub s (Cx (real_of_num 1))) 2)))
    (at s) [34]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [CPOW_1; complex_div; COMPLEX_MUL_LID; COMPLEX_INV_1]),4,3,33;
    (zeta has_complex_derivative
    vector_sub
    (complex_div (complex_derivative (nearzeta 1) s)
    (vector_sub s (Cx (real_of_num 1))))
    (complex_div (vector_add (nearzeta 1 s) (Cx (real_of_num 1)))
    (complex_pow (vector_sub s (Cx (real_of_num 1))) 2)))
    (at s) [35] by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [REWRITE_RULE [GSYM FUN_EQ_THM; ETA_AX] (GEN_ALL zeta);
  REWRITE_RULE [GSYM FUN_EQ_THM; ETA_AX] (GEN_ALL genzeta)]),4,3,34;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE),4,3,35;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let ANALYTIC_ZETA_DERIVDIFF = Miz3_inline.prove
 (`?a. (\z. if z = Cx(&1) then a
            else (z - Cx(&1)) * complex_derivative zeta z -
                 complex_derivative zeta z / zeta z)
       analytic_on {s | Re(s) >= &1}`,
  ("@binding:100/pnt.ml:3041:4:ANALYTIC_ZETA_DERIVDIFF:0", {miz|exists a.
    (\z.
         if z = Cx (&1)
         then a
         else (z - Cx (&1)) * complex_derivative zeta z -
              complex_derivative zeta z / zeta z) analytic_on
    {s | Re s >= &1}
proof
  take complex_derivative
  (\z.
       (Cx (&1) - inv (nearzeta 1 z + Cx (&1))) *
       ((z - Cx (&1)) * complex_derivative (nearzeta 1) z -
        (nearzeta 1 z + Cx (&1))))
  (Cx (&1));
  (\z.
       (Cx (&1) - inv (nearzeta 1 z + Cx (&1))) *
       ((z - Cx (&1)) * complex_derivative (nearzeta 1) z -
        (nearzeta 1 z + Cx (&1)))) analytic_on
  {s | Re s >= &1} /\
  (forall z.
       z IN {s | Re s >= &1}
       ==> (exists d.
                &0 < d /\
                (forall w.
                     w IN ball (z,d) /\ ~(w = Cx (&1))
                     ==> (Cx (&1) - inv (nearzeta 1 w + Cx (&1))) *
                         ((w - Cx (&1)) *
                          complex_derivative (nearzeta 1) w -
                          (nearzeta 1 w + Cx (&1))) =
                         (w - Cx (&1)) *
                         ((w - Cx (&1)) * complex_derivative zeta w -
                          complex_derivative zeta w / zeta w)))) [sufficient4]
  proof
    thus (\z.
         (Cx (&1) - inv (nearzeta 1 z + Cx (&1))) *
         ((z - Cx (&1)) * complex_derivative (nearzeta 1) z -
          (nearzeta 1 z + Cx (&1)))) analytic_on
    {s | Re s >= &1}
    proof
      (\z. Cx (&1) - inv (nearzeta 1 z + Cx (&1))) analytic_on
      {s | Re s >= &1} /\
      (\z.
           (z - Cx (&1)) * complex_derivative (nearzeta 1) z -
           (nearzeta 1 z + Cx (&1))) analytic_on
      {s | Re s >= &1} [sufficient25]
      proof
        thus (\z. Cx (&1) - inv (nearzeta 1 z + Cx (&1))) analytic_on
        {s | Re s >= &1}
        proof
          exists s. nearzeta 1 analytic_on s /\ {s | &1 <= Re s} SUBSET s [sufficient42]
          proof
            take {s | Re s > &0};
            nearzeta 1 analytic_on {s | Re s > &0} /\
            (forall x. &1 <= Re x ==> Re x > &0) [sufficient43] by (SIMP_TAC
              [ETA_AX;
              ANALYTIC_ON_OPEN;
              OPEN_HALFSPACE_RE_GT;
              HOLOMORPHIC_NEARZETA;
              LE_REFL] THEN REAL_ARITH_TAC);
          qed by REWRITE_TAC [SUBSET; IN_ELIM_THM], sufficient43;
          nearzeta 1 analytic_on {s | &1 <= Re s} [sufficient41] by MATCH_MP_TAC ANALYTIC_ON_SUBSET, sufficient42;
          (\z. nearzeta 1 z) analytic_on {s | &1 <= Re s} /\
          (\z. Cx (&1)) analytic_on {s | &1 <= Re s} [sufficient40] by REWRITE_TAC [ANALYTIC_ON_CONST; ETA_AX], sufficient41;
          (\z. nearzeta 1 z + Cx (&1)) analytic_on {s | &1 <= Re s} [sufficient39] by MATCH_MP_TAC ANALYTIC_ON_ADD, sufficient40;
          (\z. nearzeta 1 z + Cx (&1)) analytic_on {s | Re s >= &1} /\
          (forall z.
               z IN {s | Re s >= &1} ==> ~(nearzeta 1 z + Cx (&1) = Cx (&0))) [sufficient38] by ASM_SIMP_TAC [IN_ELIM_THM; real_ge; NEARZETA_NONZERO], sufficient39;
          (\z. inv (nearzeta 1 z + Cx (&1))) analytic_on {s | Re s >= &1} [sufficient37] by MATCH_MP_TAC ANALYTIC_ON_INV, sufficient38;
          (\z. Cx (&1)) analytic_on {s | Re s >= &1} /\
          (\z. inv (nearzeta 1 z + Cx (&1))) analytic_on {s | Re s >= &1} [sufficient36] by REWRITE_TAC [ANALYTIC_ON_CONST], sufficient37;
        qed by MATCH_MP_TAC ANALYTIC_ON_SUB, sufficient36;
        thus (\z.
             (z - Cx (&1)) * complex_derivative (nearzeta 1) z -
             (nearzeta 1 z + Cx (&1))) analytic_on
        {s | Re s >= &1}
        proof
          (\z. (z - Cx (&1)) * complex_derivative (nearzeta 1) z) analytic_on
          {s | Re s >= &1} /\
          (\z. nearzeta 1 z + Cx (&1)) analytic_on {s | Re s >= &1} [sufficient26]
          proof
            thus (\z. (z - Cx (&1)) * complex_derivative (nearzeta 1) z) analytic_on
            {s | Re s >= &1}
            proof
              exists s. nearzeta 1 analytic_on s /\ {s | Re s >= &1} SUBSET s [sufficient34]
              proof
                take {s | Re s > &0};
                nearzeta 1 analytic_on {s | Re s > &0} /\
                (forall x. Re x >= &1 ==> Re x > &0) [sufficient35] by (SIMP_TAC
                  [ETA_AX;
                  ANALYTIC_ON_OPEN;
                  OPEN_HALFSPACE_RE_GT;
                  HOLOMORPHIC_NEARZETA;
                  LE_REFL] THEN REAL_ARITH_TAC);
              qed by REWRITE_TAC [SUBSET; IN_ELIM_THM], sufficient35;
              nearzeta 1 analytic_on {s | Re s >= &1} [sufficient33] by MATCH_MP_TAC ANALYTIC_ON_SUBSET, sufficient34;
              complex_derivative (nearzeta 1) analytic_on {s | Re s >= &1} [sufficient32] by MATCH_MP_TAC ANALYTIC_COMPLEX_DERIVATIVE, sufficient33;
              (\z. z - Cx (&1)) analytic_on {s | Re s >= &1} /\
              (\z. complex_derivative (nearzeta 1) z) analytic_on {s | Re s >= &1} [sufficient31] by SIMP_TAC [ETA_AX; ANALYTIC_ON_SUB; ANALYTIC_ON_CONST; ANALYTIC_ON_ID], sufficient32;
            qed by MATCH_MP_TAC ANALYTIC_ON_MUL, sufficient31;
            thus (\z. nearzeta 1 z + Cx (&1)) analytic_on {s | Re s >= &1}
            proof
              exists s. nearzeta 1 analytic_on s /\ {s | Re s >= &1} SUBSET s [sufficient29]
              proof
                take {s | Re s > &0};
                nearzeta 1 analytic_on {s | Re s > &0} /\
                (forall x. Re x >= &1 ==> Re x > &0) [sufficient30] by (SIMP_TAC
                  [ETA_AX;
                  ANALYTIC_ON_OPEN;
                  OPEN_HALFSPACE_RE_GT;
                  HOLOMORPHIC_NEARZETA;
                  LE_REFL] THEN REAL_ARITH_TAC);
              qed by REWRITE_TAC [SUBSET; IN_ELIM_THM], sufficient30;
              nearzeta 1 analytic_on {s | Re s >= &1} [sufficient28] by MATCH_MP_TAC ANALYTIC_ON_SUBSET, sufficient29;
              (\z. nearzeta 1 z) analytic_on {s | Re s >= &1} /\
              (\z. Cx (&1)) analytic_on {s | Re s >= &1} [sufficient27] by REWRITE_TAC [ANALYTIC_ON_CONST; ETA_AX], sufficient28;
            qed by MATCH_MP_TAC ANALYTIC_ON_ADD, sufficient27;
          end;
        qed by MATCH_MP_TAC ANALYTIC_ON_SUB, sufficient26;
      end;
    qed by MATCH_MP_TAC ANALYTIC_ON_MUL, sufficient25;
    thus forall z.
        z IN {s | Re s >= &1}
        ==> (exists d.
                 &0 < d /\
                 (forall w.
                      w IN ball (z,d) /\ ~(w = Cx (&1))
                      ==> (Cx (&1) - inv (nearzeta 1 w + Cx (&1))) *
                          ((w - Cx (&1)) *
                           complex_derivative (nearzeta 1) w -
                           (nearzeta 1 w + Cx (&1))) =
                          (w - Cx (&1)) *
                          ((w - Cx (&1)) * complex_derivative zeta w -
                           complex_derivative zeta w / zeta w)))
    proof
      let z be real^2;
      &1 <= Re z
      ==> (exists d.
               &0 < d /\
               (forall w.
                    w IN ball (z,d) /\ ~(w = Cx (&1))
                    ==> (Cx (&1) - inv (nearzeta 1 w + Cx (&1))) *
                        ((w - Cx (&1)) * complex_derivative (nearzeta 1) w -
                         (nearzeta 1 w + Cx (&1))) =
                        (w - Cx (&1)) *
                        ((w - Cx (&1)) * complex_derivative zeta w -
                         complex_derivative zeta w / zeta w))) [sufficient5]
      proof
        assume &1 <= Re z [hyp];
        ~(nearzeta 1 z + Cx (&1) = Cx (&0)) [fact] by (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP NEARZETA_NONZERO)) THEN FIRST_ASSUM ACCEPT_TAC), hyp;
        (\z. nearzeta 1 z + Cx (&1)) continuous at z /\
        ~((\z. nearzeta 1 z + Cx (&1)) z = Cx (&0)) [first]
        proof
          (forall x.
               Re x > &0
               ==> (exists f'. (nearzeta 1 has_complex_derivative f') (at x)))
          ==> (exists f'. (nearzeta 1 has_complex_derivative f') (at z)) [sufficient13] by (DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC), hyp, fact;
          (forall x.
               x IN {s | Re s > &0}
               ==> (exists f'. (nearzeta 1 has_complex_derivative f') (at x)))
          ==> nearzeta 1 complex_differentiable at z [sufficient12] by REWRITE_TAC [complex_differentiable; IN_ELIM_THM], sufficient13;
          (1 <= 1 ==> nearzeta 1 holomorphic_on {s | Re s > &0})
          ==> nearzeta 1 complex_differentiable at z [sufficient11] by SIMP_TAC [ARITH; HOLOMORPHIC_ON_OPEN; OPEN_HALFSPACE_RE_GT], hyp, fact, sufficient12;
          nearzeta 1 complex_differentiable at z [sufficient10] by MP_TAC (SPEC `1` HOLOMORPHIC_NEARZETA), hyp, fact, sufficient11;
          (\z. nearzeta 1 z) complex_differentiable at z /\
          (\z. Cx (&1)) complex_differentiable at z [sufficient9] by REWRITE_TAC [COMPLEX_DIFFERENTIABLE_CONST; ETA_AX], sufficient10;
          (\z. nearzeta 1 z + Cx (&1)) complex_differentiable at z [sufficient8] by MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_ADD, sufficient9;
          (\z. nearzeta 1 z + Cx (&1)) continuous at z [sufficient7] by MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT, sufficient8;
        qed by ASM_REWRITE_TAC [], hyp, fact, sufficient7;
        (exists e.
             &0 < e /\
             (forall y.
                  dist (z,y) < e
                  ==> ~((\z. nearzeta 1 z + Cx (&1)) y = Cx (&0))))
        ==> (exists d.
                 &0 < d /\
                 (forall w.
                      w IN ball (z,d) /\ ~(w = Cx (&1))
                      ==> (Cx (&1) - inv (nearzeta 1 w + Cx (&1))) *
                          ((w - Cx (&1)) * complex_derivative (nearzeta 1) w -
                           (nearzeta 1 w + Cx (&1))) =
                          (w - Cx (&1)) *
                          ((w - Cx (&1)) * complex_derivative zeta w -
                           complex_derivative zeta w / zeta w))) [second]
        proof
          now [sufficient15]
            let e be real;
            assume &0 < e [hyp2];
            assume forall y. dist (z,y) < e ==> ~(nearzeta 1 y + Cx (&1) = Cx (&0)) [hyp3];
            thus exists d.
                &0 < d /\
                (forall w.
                     w IN ball (z,d) /\ ~(w = Cx (&1))
                     ==> (Cx (&1) - inv (nearzeta 1 w + Cx (&1))) *
                         ((w - Cx (&1)) * complex_derivative (nearzeta 1) w -
                          (nearzeta 1 w + Cx (&1))) =
                         (w - Cx (&1)) *
                         ((w - Cx (&1)) * complex_derivative zeta w -
                          complex_derivative zeta w / zeta w))
            proof
              take min e (&1);
              forall w.
                  (dist (z,w) < e /\ dist (z,w) < &1) /\ ~(w = Cx (&1))
                  ==> (Cx (&1) - inv (nearzeta 1 w + Cx (&1))) *
                      ((w - Cx (&1)) * complex_derivative (nearzeta 1) w -
                       (nearzeta 1 w + Cx (&1))) =
                      (w - Cx (&1)) *
                      ((w - Cx (&1)) * complex_derivative zeta w -
                       complex_derivative zeta w / zeta w) [sufficient17]
              proof
                let w be real^2;
                assume (dist (z,w) < e /\ dist (z,w) < &1) /\ ~(w = Cx (&1)) [hyp4];
                &0 < Re w [fact2]
                proof
                  abs (Re (z - w)) <= norm (z - w) /\ abs (Im (z - w)) <= norm (z - w)
                  ==> &0 < Re w [sufficient24] by (REWRITE_TAC [RE_SUB] THEN ASM_NORM_ARITH_TAC), hyp, fact, hyp2, hyp3, hyp4;
                qed by MP_TAC (SPEC `z - w:complex` COMPLEX_NORM_GE_RE_IM), hyp, fact, hyp2, hyp3, hyp4, sufficient24;
                dist (z,w) < e ==> ~(nearzeta 1 w + Cx (&1) = Cx (&0)) [fact3] by SPEC `w:complex`, hyp3;
                ~(w = Cx (&1))
                ==> ~(nearzeta 1 w + Cx (&1) = Cx (&0))
                ==> (Cx (&1) - inv (nearzeta 1 w + Cx (&1))) *
                    ((w - Cx (&1)) * complex_derivative (nearzeta 1) w -
                     (nearzeta 1 w + Cx (&1))) =
                    (w - Cx (&1)) *
                    ((w - Cx (&1)) *
                     (complex_derivative (nearzeta 1) w / (w - Cx (&1)) -
                      (nearzeta 1 w + Cx (&1)) / (w - Cx (&1)) pow 2) -
                     (complex_derivative (nearzeta 1) w / (w - Cx (&1)) -
                      (nearzeta 1 w + Cx (&1)) / (w - Cx (&1)) pow 2) /
                     ((nearzeta 1 w + Cx (&1)) / (w - Cx (&1)))) [sufficient23] by CONV_TAC COMPLEX_FIELD, hyp, fact, hyp2, hyp4, fact2;
                ~(nearzeta 1 w + Cx (&1) = Cx (&0))
                ==> (Cx (&1) - inv (nearzeta 1 w + Cx (&1))) *
                    ((w - Cx (&1)) * complex_derivative (nearzeta 1) w -
                     (nearzeta 1 w + Cx (&1))) =
                    (w - Cx (&1)) *
                    ((w - Cx (&1)) *
                     (complex_derivative (nearzeta 1) w / (w - Cx (&1)) -
                      (nearzeta 1 w + Cx (&1)) / (w - Cx (&1)) pow 2) -
                     (complex_derivative (nearzeta 1) w / (w - Cx (&1)) -
                      (nearzeta 1 w + Cx (&1)) / (w - Cx (&1)) pow 2) /
                     ((nearzeta 1 w + Cx (&1)) / (w - Cx (&1)))) [sufficient22] by MATCH_MP_TAC, sufficient23, hyp4;
                (dist (z,w) < e ==> ~(nearzeta 1 w + Cx (&1) = Cx (&0)))
                ==> (Cx (&1) - inv (nearzeta 1 w + Cx (&1))) *
                    ((w - Cx (&1)) * complex_derivative (nearzeta 1) w -
                     (nearzeta 1 w + Cx (&1))) =
                    (w - Cx (&1)) *
                    ((w - Cx (&1)) *
                     (complex_derivative (nearzeta 1) w / (w - Cx (&1)) -
                      (nearzeta 1 w + Cx (&1)) / (w - Cx (&1)) pow 2) -
                     (complex_derivative (nearzeta 1) w / (w - Cx (&1)) -
                      (nearzeta 1 w + Cx (&1)) / (w - Cx (&1)) pow 2) /
                     ((nearzeta 1 w + Cx (&1)) / (w - Cx (&1)))) [sufficient21] by ASM_REWRITE_TAC [], hyp, fact, hyp2, hyp4, fact2, sufficient22;
                (Cx (&1) - inv (nearzeta 1 w + Cx (&1))) *
                ((w - Cx (&1)) * complex_derivative (nearzeta 1) w -
                 (nearzeta 1 w + Cx (&1))) =
                (w - Cx (&1)) *
                ((w - Cx (&1)) *
                 (complex_derivative (nearzeta 1) w / (w - Cx (&1)) -
                  (nearzeta 1 w + Cx (&1)) / (w - Cx (&1)) pow 2) -
                 (complex_derivative (nearzeta 1) w / (w - Cx (&1)) -
                  (nearzeta 1 w + Cx (&1)) / (w - Cx (&1)) pow 2) /
                 ((nearzeta 1 w + Cx (&1)) / (w - Cx (&1)))) [sufficient20] by MATCH_MP_TAC, sufficient21, fact3;
                (Cx (&1) - inv (nearzeta 1 w + Cx (&1))) *
                ((w - Cx (&1)) * complex_derivative (nearzeta 1) w -
                 (nearzeta 1 w + Cx (&1))) =
                (w - Cx (&1)) *
                ((w - Cx (&1)) *
                 (complex_derivative (nearzeta 1) w / (w - Cx (&1)) -
                  (nearzeta 1 w + Cx (&1)) / (w - Cx (&1)) pow 2) -
                 (complex_derivative (nearzeta 1) w / (w - Cx (&1)) -
                  (nearzeta 1 w + Cx (&1)) / (w - Cx (&1)) pow 2) /
                 ((nearzeta 1 w + Cx (&1) / Cx (&1) cpow (w - Cx (&1))) /
                  (w - Cx (&1)))) [sufficient19] by REWRITE_TAC [CPOW_1; COMPLEX_DIV_1], sufficient20;
                (Cx (&1) - inv (nearzeta 1 w + Cx (&1))) *
                ((w - Cx (&1)) * complex_derivative (nearzeta 1) w -
                 (nearzeta 1 w + Cx (&1))) =
                (w - Cx (&1)) *
                ((w - Cx (&1)) *
                 (complex_derivative (nearzeta 1) w / (w - Cx (&1)) -
                  (nearzeta 1 w + Cx (&1)) / (w - Cx (&1)) pow 2) -
                 (complex_derivative (nearzeta 1) w / (w - Cx (&1)) -
                  (nearzeta 1 w + Cx (&1)) / (w - Cx (&1)) pow 2) /
                 zeta w) [sufficient18] by ASM_REWRITE_TAC [REWRITE_RULE [GSYM FUN_EQ_THM] zeta; genzeta], hyp, fact, hyp2, hyp3, hyp4, fact2, sufficient19;
              qed by ASM_SIMP_TAC [COMPLEX_DERIVATIVE_ZETA], hyp, fact, hyp2, hyp3, hyp4, fact2, sufficient18;
              forall w.
                  w IN ball (z,min e (&1)) /\ ~(w = Cx (&1))
                  ==> (Cx (&1) - inv (nearzeta 1 w + Cx (&1))) *
                      ((w - Cx (&1)) * complex_derivative (nearzeta 1) w -
                       (nearzeta 1 w + Cx (&1))) =
                      (w - Cx (&1)) *
                      ((w - Cx (&1)) * complex_derivative zeta w -
                       complex_derivative zeta w / zeta w) [sufficient16] by REWRITE_TAC [BALL_MIN_INTER; IN_INTER; IN_BALL; REAL_LT_MIN], sufficient17;
            qed by ASM_REWRITE_TAC [REAL_LT_MIN; REAL_LT_01], hyp, fact, hyp2, hyp3, sufficient16;
          end;
          (exists e.
               &0 < e /\
               (forall y. dist (z,y) < e ==> ~(nearzeta 1 y + Cx (&1) = Cx (&0))))
          ==> (exists d.
                   &0 < d /\
                   (forall w.
                        w IN ball (z,d) /\ ~(w = Cx (&1))
                        ==> (Cx (&1) - inv (nearzeta 1 w + Cx (&1))) *
                            ((w - Cx (&1)) * complex_derivative (nearzeta 1) w -
                             (nearzeta 1 w + Cx (&1))) =
                            (w - Cx (&1)) *
                            ((w - Cx (&1)) * complex_derivative zeta w -
                             complex_derivative zeta w / zeta w))) [sufficient14] by DISCH_THEN (X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC), hyp, fact, sufficient15;
        qed by REWRITE_TAC [], sufficient14;
        ((\z. nearzeta 1 z + Cx (&1)) continuous at z /\
         ~((\z. nearzeta 1 z + Cx (&1)) z = Cx (&0))
         ==> (exists e.
                  &0 < e /\
                  (forall y.
                       dist (z,y) < e
                       ==> ~((\z. nearzeta 1 z + Cx (&1)) y = Cx (&0)))))
        ==> (exists d.
                 &0 < d /\
                 (forall w.
                      w IN ball (z,d) /\ ~(w = Cx (&1))
                      ==> (Cx (&1) - inv (nearzeta 1 w + Cx (&1))) *
                          ((w - Cx (&1)) * complex_derivative (nearzeta 1) w -
                           (nearzeta 1 w + Cx (&1))) =
                          (w - Cx (&1)) *
                          ((w - Cx (&1)) * complex_derivative zeta w -
                           complex_derivative zeta w / zeta w))) [sufficient6] by ANTS_TAC, hyp, fact, first, second;
      qed by MP_TAC
        (ISPECL
           [`\z. nearzeta 1 z + Cx(&1)`;
           `z:complex`;
           `Cx(&0)`] CONTINUOUS_AT_AVOID), hyp, fact, sufficient6;
    qed by REWRITE_TAC [IN_ELIM_THM; real_ge], sufficient5;
  end;
  (\z.
       (Cx (&1) - inv (nearzeta 1 z + Cx (&1))) *
       ((z - Cx (&1)) * complex_derivative (nearzeta 1) z -
        (nearzeta 1 z + Cx (&1)))) analytic_on
  {s | Re s >= &1} /\
  (forall z.
       z IN {s | Re s >= &1}
       ==> (exists d.
                &0 < d /\
                (forall w.
                     w IN ball (z,d) /\ ~(w = Cx (&1))
                     ==> (Cx (&1) - inv (nearzeta 1 w + Cx (&1))) *
                         ((w - Cx (&1)) *
                          complex_derivative (nearzeta 1) w -
                          (nearzeta 1 w + Cx (&1))) =
                         (w - Cx (&1)) *
                         ((w - Cx (&1)) * complex_derivative zeta w -
                          complex_derivative zeta w / zeta w)))) /\
  (Cx (&1) - inv (Cx (&0) + Cx (&1))) *
  ((Cx (&1) - Cx (&1)) * complex_derivative (nearzeta 1) (Cx (&1)) -
   (Cx (&0) + Cx (&1))) =
  Cx (&0) [sufficient3] by REWRITE_TAC
    [COMPLEX_ADD_LID; COMPLEX_INV_1; COMPLEX_SUB_REFL; COMPLEX_MUL_LZERO], sufficient4;
  (\z.
       (Cx (&1) - inv (nearzeta 1 z + Cx (&1))) *
       ((z - Cx (&1)) * complex_derivative (nearzeta 1) z -
        (nearzeta 1 z + Cx (&1)))) analytic_on
  {s | Re s >= &1} /\
  (forall z.
       z IN {s | Re s >= &1}
       ==> (exists d.
                &0 < d /\
                (forall w.
                     w IN ball (z,d) /\ ~(w = Cx (&1))
                     ==> (\z.
                              (Cx (&1) - inv (nearzeta 1 z + Cx (&1))) *
                              ((z - Cx (&1)) *
                               complex_derivative (nearzeta 1) z -
                               (nearzeta 1 z + Cx (&1))))
                         w =
                         (w - Cx (&1)) *
                         (\z.
                              if z = Cx (&1)
                              then complex_derivative
                                   (\z.
                                        (Cx (&1) -
                                         inv (nearzeta 1 z + Cx (&1))) *
                                        ((z - Cx (&1)) *
                                         complex_derivative (nearzeta 1)
                                         z -
                                         (nearzeta 1 z + Cx (&1))))
                                   (Cx (&1))
                              else (z - Cx (&1)) *
                                   complex_derivative zeta z -
                                   complex_derivative zeta z / zeta z)
                         w))) /\
  (\z.
       if z = Cx (&1)
       then complex_derivative
            (\z.
                 (Cx (&1) - inv (nearzeta 1 z + Cx (&1))) *
                 ((z - Cx (&1)) * complex_derivative (nearzeta 1) z -
                  (nearzeta 1 z + Cx (&1))))
            (Cx (&1))
       else (z - Cx (&1)) * complex_derivative zeta z -
            complex_derivative zeta z / zeta z)
  (Cx (&1)) =
  complex_derivative
  (\z.
       (Cx (&1) - inv (nearzeta 1 z + Cx (&1))) *
       ((z - Cx (&1)) * complex_derivative (nearzeta 1) z -
        (nearzeta 1 z + Cx (&1))))
  (Cx (&1)) /\
  (\z.
       (Cx (&1) - inv (nearzeta 1 z + Cx (&1))) *
       ((z - Cx (&1)) * complex_derivative (nearzeta 1) z -
        (nearzeta 1 z + Cx (&1))))
  (Cx (&1)) =
  Cx (&0) [sufficient2] by SIMP_TAC [NEARZETA_1; ARITH], sufficient3;
  exists g a.
      g analytic_on {s | Re s >= &1} /\
      (forall z.
           z IN {s | Re s >= &1}
           ==> (exists d.
                    &0 < d /\
                    (forall w.
                         w IN ball (z,d) /\ ~(w = a)
                         ==> g w =
                             (w - a) *
                             (\z.
                                  if z = Cx (&1)
                                  then complex_derivative
                                       (\z.
                                            (Cx (&1) -
                                             inv (nearzeta 1 z + Cx (&1))) *
                                            ((z - Cx (&1)) *
                                             complex_derivative
                                             (nearzeta 1)
                                             z -
                                             (nearzeta 1 z + Cx (&1))))
                                       (Cx (&1))
                                  else (z - Cx (&1)) *
                                       complex_derivative zeta z -
                                       complex_derivative zeta z / zeta z)
                             w))) /\
      (\z.
           if z = Cx (&1)
           then complex_derivative
                (\z.
                     (Cx (&1) - inv (nearzeta 1 z + Cx (&1))) *
                     ((z - Cx (&1)) * complex_derivative (nearzeta 1) z -
                      (nearzeta 1 z + Cx (&1))))
                (Cx (&1))
           else (z - Cx (&1)) * complex_derivative zeta z -
                complex_derivative zeta z / zeta z)
      a =
      complex_derivative g a /\
      g a = Cx (&0) [sufficient] by MAP_EVERY EXISTS_TAC
    [`\z. (Cx(&1) - inv(nearzeta 1 z + Cx(&1))) *
           ((z - Cx(&1)) * complex_derivative (nearzeta 1) z -
            (nearzeta 1 z + Cx(&1)))`;
    `Cx(&1)`], sufficient2;
qed by MATCH_MP_TAC POLE_THEOREM_ANALYTIC_0, sufficient;
|miz}));;

let ANALYTIC_NEWMAN_VARIANT = Miz3_inline.prove
 (`?c a. (\z. if z = Cx(&1) then a
              else newman z + complex_derivative zeta z + c * zeta z)
         analytic_on {s | Re(s) >= &1}`,
  ("@binding:100/pnt.ml:3104:4:ANALYTIC_NEWMAN_VARIANT:0", {miz|exists c a.
    (\z.
         if z = Cx (&1)
         then a
         else newman z + complex_derivative zeta z + c * zeta z) analytic_on
    {s | Re s >= &1}
proof
  now [sufficient]
    let c be real^2;
    assume (\z.
         if z = Cx (&1)
         then c
         else (z - Cx (&1)) * complex_derivative zeta z -
              complex_derivative zeta z / zeta z) analytic_on
    {s | Re s >= &1} [hyp];
    thus exists c a.
        (\z.
             if z = Cx (&1)
             then a
             else newman z + complex_derivative zeta z + c * zeta z) analytic_on
        {s | Re s >= &1}
    proof
      take --(c + nearnewman (Cx (&1)));
      take complex_derivative
      (\z.
           nearnewman z +
           (if z = Cx (&1)
            then c
            else (z - Cx (&1)) * complex_derivative zeta z -
                 complex_derivative zeta z / zeta z) +
           --(c + nearnewman (Cx (&1))) * (nearzeta 1 z + Cx (&1)))
      (Cx (&1));
      (\z.
           nearnewman z +
           (if z = Cx (&1)
            then c
            else (z - Cx (&1)) * complex_derivative zeta z -
                 complex_derivative zeta z / zeta z) +
           --(c + nearnewman (Cx (&1))) * (nearzeta 1 z + Cx (&1))) analytic_on
      {s | Re s >= &1} [branch]
      proof
        nearnewman analytic_on {s | Re s >= &1} /\
        (\z.
             (if z = Cx (&1)
              then c
              else (z - Cx (&1)) * complex_derivative zeta z -
                   complex_derivative zeta z / zeta z) +
             --(c + nearnewman (Cx (&1))) * (nearzeta 1 z + Cx (&1))) analytic_on
        {s | Re s >= &1} [sufficient5]
        proof
          thus nearnewman analytic_on {s | Re s >= &1}
          proof
            exists s. nearnewman analytic_on s /\ {s | Re s >= &1} SUBSET s [sufficient14]
            proof
              take {s | Re s > &1 / &2};
              forall x. Re x >= &1 ==> &1 / &2 < Re x [sufficient15] by REAL_ARITH_TAC, hyp;
            qed by SIMP_TAC
              [SUBSET;
              IN_ELIM_THM;
              ANALYTIC_ON_OPEN;
              OPEN_HALFSPACE_RE_GT;
              HOLOMORPHIC_ON_OPEN;
              real_gt;
              GSYM complex_differentiable;
              COMPLEX_DIFFERENTIABLE_NEARNEWMAN], hyp, sufficient15;
          qed by MATCH_MP_TAC ANALYTIC_ON_SUBSET, sufficient14;
          thus (\z.
               (if z = Cx (&1)
                then c
                else (z - Cx (&1)) * complex_derivative zeta z -
                     complex_derivative zeta z / zeta z) +
               --(c + nearnewman (Cx (&1))) * (nearzeta 1 z + Cx (&1))) analytic_on
          {s | Re s >= &1}
          proof
            exists s. (\z. nearzeta 1 z) analytic_on s /\ {s | Re s >= &1} SUBSET s [sufficient12]
            proof
              take {s | Re s > &0};
              (\z. nearzeta 1 z) analytic_on {s | Re s > &0} /\
              (forall x. Re x >= &1 ==> Re x > &0) [sufficient13] by (SIMP_TAC
                [ETA_AX;
                ANALYTIC_ON_OPEN;
                OPEN_HALFSPACE_RE_GT;
                HOLOMORPHIC_NEARZETA;
                LE_REFL] THEN REAL_ARITH_TAC), hyp;
            qed by REWRITE_TAC [SUBSET; IN_ELIM_THM], sufficient13;
            (\z. nearzeta 1 z) analytic_on {s | Re s >= &1} [sufficient11] by MATCH_MP_TAC ANALYTIC_ON_SUBSET, sufficient12;
            (\z. nearzeta 1 z) analytic_on {s | Re s >= &1} /\
            (\z. Cx (&1)) analytic_on {s | Re s >= &1} [sufficient10] by REWRITE_TAC [ANALYTIC_ON_CONST], sufficient11;
            (\z. nearzeta 1 z + Cx (&1)) analytic_on {s | Re s >= &1} [sufficient9] by MATCH_MP_TAC ANALYTIC_ON_ADD, sufficient10;
            (\z. --(c + nearnewman (Cx (&1)))) analytic_on {s | Re s >= &1} /\
            (\z. nearzeta 1 z + Cx (&1)) analytic_on {s | Re s >= &1} [sufficient8] by REWRITE_TAC [ANALYTIC_ON_CONST], sufficient9;
            (\z. --(c + nearnewman (Cx (&1))) * (nearzeta 1 z + Cx (&1))) analytic_on
            {s | Re s >= &1} [sufficient7] by MATCH_MP_TAC ANALYTIC_ON_MUL, sufficient8;
            (\z.
                 if z = Cx (&1)
                 then c
                 else (z - Cx (&1)) * complex_derivative zeta z -
                      complex_derivative zeta z / zeta z) analytic_on
            {s | Re s >= &1} /\
            (\z. --(c + nearnewman (Cx (&1))) * (nearzeta 1 z + Cx (&1))) analytic_on
            {s | Re s >= &1} [sufficient6] by ASM_REWRITE_TAC [], hyp, sufficient7;
          qed by MATCH_MP_TAC ANALYTIC_ON_ADD, sufficient6;
        end;
      qed by MATCH_MP_TAC ANALYTIC_ON_ADD, sufficient5;
      forall z.
          z IN {s | Re s >= &1}
          ==> (exists d.
                   &0 < d /\
                   (forall w.
                        w IN ball (z,d) /\ ~(w = Cx (&1))
                        ==> nearnewman w +
                            (w - Cx (&1)) * complex_derivative zeta w -
                            complex_derivative zeta w / zeta w +
                            --(c + nearnewman (Cx (&1))) *
                            (nearzeta 1 w + Cx (&1)) =
                            (w - Cx (&1)) *
                            (newman w +
                             complex_derivative zeta w +
                             --(c + nearnewman (Cx (&1))) * zeta w))) [branch2]
      proof
        let z be real^2;
        assume z IN {s | Re s >= &1} [hyp2];
        take &1;
        forall w.
            w IN ball (z,&1) /\ ~(w = Cx (&1))
            ==> nearnewman w +
                (w - Cx (&1)) * complex_derivative zeta w -
                complex_derivative zeta w / zeta w +
                --(c + nearnewman (Cx (&1))) * (nearzeta 1 w + Cx (&1)) =
                (w - Cx (&1)) *
                (newman w +
                 complex_derivative zeta w +
                 --(c + nearnewman (Cx (&1))) * zeta w) [sufficient16]
        proof
          let w be real^2;
          assume w IN ball (z,&1) /\ ~(w = Cx (&1)) [hyp3];
          ~(w = Cx (&1))
          ==> nearnewman w +
              (w - Cx (&1)) * complex_derivative zeta w -
              complex_derivative zeta w / zeta w +
              --(c + nearnewman (Cx (&1))) * (nearzeta 1 w + Cx (&1)) =
              (w - Cx (&1)) *
              ((nearnewman w - complex_derivative zeta w / zeta w) /
               (w - Cx (&1)) +
               complex_derivative zeta w +
               --(c + nearnewman (Cx (&1))) *
               (nearzeta 1 w + Cx (&1)) / (w - Cx (&1))) [sufficient20] by CONV_TAC COMPLEX_FIELD, hyp, hyp2, hyp3;
          nearnewman w +
          (w - Cx (&1)) * complex_derivative zeta w -
          complex_derivative zeta w / zeta w +
          --(c + nearnewman (Cx (&1))) * (nearzeta 1 w + Cx (&1)) =
          (w - Cx (&1)) *
          ((nearnewman w - complex_derivative zeta w / zeta w) / (w - Cx (&1)) +
           complex_derivative zeta w +
           --(c + nearnewman (Cx (&1))) *
           (nearzeta 1 w + Cx (&1)) / (w - Cx (&1))) [sufficient19] by MATCH_MP_TAC, sufficient20, hyp3;
          nearnewman w +
          (w - Cx (&1)) * complex_derivative zeta w -
          complex_derivative zeta w / zeta w +
          --(c + nearnewman (Cx (&1))) * (nearzeta 1 w + Cx (&1)) =
          (w - Cx (&1)) *
          ((nearnewman w - complex_derivative zeta w / zeta w) / (w - Cx (&1)) +
           complex_derivative zeta w +
           --(c + nearnewman (Cx (&1))) * genzeta 1 w) [sufficient18] by ASM_REWRITE_TAC [genzeta; CPOW_1; COMPLEX_DIV_1], hyp, hyp2, hyp3, sufficient19;
          nearnewman w +
          (w - Cx (&1)) * complex_derivative zeta w -
          complex_derivative zeta w / zeta w +
          --(c + nearnewman (Cx (&1))) * (nearzeta 1 w + Cx (&1)) =
          (w - Cx (&1)) *
          ((nearnewman w - complex_derivative zeta w / zeta w) / (w - Cx (&1)) +
           complex_derivative zeta w +
           --(c + nearnewman (Cx (&1))) * zeta w) [sufficient17] by GEN_REWRITE_TAC ((o) (funpow 4 RAND_CONV) ONCE_DEPTH_CONV) [zeta], hyp, hyp2, hyp3, sufficient18;
        qed by REWRITE_TAC [newman], sufficient17;
      qed by REWRITE_TAC [REAL_LT_01], sufficient16;
      nearnewman (Cx (&1)) +
      c +
      --(c + nearnewman (Cx (&1))) * (Cx (&0) + Cx (&1)) =
      Cx (&0) [branch3] by SIMPLE_COMPLEX_ARITH_TAC, hyp;
      (\z.
           nearnewman z +
           (if z = Cx (&1)
            then c
            else (z - Cx (&1)) * complex_derivative zeta z -
                 complex_derivative zeta z / zeta z) +
           --(c + nearnewman (Cx (&1))) * (nearzeta 1 z + Cx (&1))) analytic_on
      {s | Re s >= &1} /\
      (forall z.
           z IN {s | Re s >= &1}
           ==> (exists d.
                    &0 < d /\
                    (forall w.
                         w IN ball (z,d) /\ ~(w = Cx (&1))
                         ==> nearnewman w +
                             (w - Cx (&1)) * complex_derivative zeta w -
                             complex_derivative zeta w / zeta w +
                             --(c + nearnewman (Cx (&1))) *
                             (nearzeta 1 w + Cx (&1)) =
                             (w - Cx (&1)) *
                             (newman w +
                              complex_derivative zeta w +
                              --(c + nearnewman (Cx (&1))) * zeta w)))) /\
      nearnewman (Cx (&1)) +
      c +
      --(c + nearnewman (Cx (&1))) * (Cx (&0) + Cx (&1)) =
      Cx (&0) [sufficient4] by REPEAT CONJ_TAC, hyp, branch, branch2, branch3;
      (\z.
           nearnewman z +
           (if z = Cx (&1)
            then c
            else (z - Cx (&1)) * complex_derivative zeta z -
                 complex_derivative zeta z / zeta z) +
           --(c + nearnewman (Cx (&1))) * (nearzeta 1 z + Cx (&1))) analytic_on
      {s | Re s >= &1} /\
      (forall z.
           z IN {s | Re s >= &1}
           ==> (exists d.
                    &0 < d /\
                    (forall w.
                         w IN ball (z,d) /\ ~(w = Cx (&1))
                         ==> (\z.
                                  nearnewman z +
                                  (if z = Cx (&1)
                                   then c
                                   else (z - Cx (&1)) *
                                        complex_derivative zeta z -
                                        complex_derivative zeta z / zeta z) +
                                  --(c + nearnewman (Cx (&1))) *
                                  (nearzeta 1 z + Cx (&1)))
                             w =
                             (w - Cx (&1)) *
                             (\z.
                                  if z = Cx (&1)
                                  then complex_derivative
                                       (\z.
                                            nearnewman z +
                                            (if z = Cx (&1)
                                             then c
                                             else (z - Cx (&1)) *
                                                  complex_derivative zeta z -
                                                  complex_derivative zeta z /
                                                  zeta z) +
                                            --(c + nearnewman (Cx (&1))) *
                                            (nearzeta 1 z + Cx (&1)))
                                       (Cx (&1))
                                  else newman z +
                                       complex_derivative zeta z +
                                       --(c + nearnewman (Cx (&1))) * zeta z)
                             w))) /\
      (\z.
           if z = Cx (&1)
           then complex_derivative
                (\z.
                     nearnewman z +
                     (if z = Cx (&1)
                      then c
                      else (z - Cx (&1)) * complex_derivative zeta z -
                           complex_derivative zeta z / zeta z) +
                     --(c + nearnewman (Cx (&1))) * (nearzeta 1 z + Cx (&1)))
                (Cx (&1))
           else newman z +
                complex_derivative zeta z +
                --(c + nearnewman (Cx (&1))) * zeta z)
      (Cx (&1)) =
      complex_derivative
      (\z.
           nearnewman z +
           (if z = Cx (&1)
            then c
            else (z - Cx (&1)) * complex_derivative zeta z -
                 complex_derivative zeta z / zeta z) +
           --(c + nearnewman (Cx (&1))) * (nearzeta 1 z + Cx (&1)))
      (Cx (&1)) /\
      (\z.
           nearnewman z +
           (if z = Cx (&1)
            then c
            else (z - Cx (&1)) * complex_derivative zeta z -
                 complex_derivative zeta z / zeta z) +
           --(c + nearnewman (Cx (&1))) * (nearzeta 1 z + Cx (&1)))
      (Cx (&1)) =
      Cx (&0) [sufficient3] by SIMP_TAC [NEARZETA_1; LE_REFL], hyp, sufficient4;
      exists g a.
          g analytic_on {s | Re s >= &1} /\
          (forall z.
               z IN {s | Re s >= &1}
               ==> (exists d.
                        &0 < d /\
                        (forall w.
                             w IN ball (z,d) /\ ~(w = a)
                             ==> g w =
                                 (w - a) *
                                 (\z.
                                      if z = Cx (&1)
                                      then complex_derivative
                                           (\z.
                                                nearnewman z +
                                                (if z = Cx (&1)
                                                 then c
                                                 else (z - Cx (&1)) *
                                                      complex_derivative zeta
                                                      z -
                                                      complex_derivative zeta
                                                      z /
                                                      zeta z) +
                                                --(c + nearnewman (Cx (&1))) *
                                                (nearzeta 1 z + Cx (&1)))
                                           (Cx (&1))
                                      else newman z +
                                           complex_derivative zeta z +
                                           --(c + nearnewman (Cx (&1))) *
                                           zeta z)
                                 w))) /\
          (\z.
               if z = Cx (&1)
               then complex_derivative
                    (\z.
                         nearnewman z +
                         (if z = Cx (&1)
                          then c
                          else (z - Cx (&1)) * complex_derivative zeta z -
                               complex_derivative zeta z / zeta z) +
                         --(c + nearnewman (Cx (&1))) *
                         (nearzeta 1 z + Cx (&1)))
                    (Cx (&1))
               else newman z +
                    complex_derivative zeta z +
                    --(c + nearnewman (Cx (&1))) * zeta z)
          a =
          complex_derivative g a /\
          g a = Cx (&0) [sufficient2] by MAP_EVERY EXISTS_TAC
        [`\z. nearnewman z +
               (if z = Cx(&1) then c
                else (z - Cx(&1)) * complex_derivative zeta z -
                     complex_derivative zeta z / zeta z) +
                --(c + nearnewman(Cx(&1))) * (nearzeta 1 z + Cx(&1))`;
        `Cx(&1)`], hyp, sufficient3;
    qed by MATCH_MP_TAC POLE_THEOREM_ANALYTIC_0, sufficient2;
  end;
qed by X_CHOOSE_TAC `c:complex` ANALYTIC_ZETA_DERIVDIFF, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence apply the analytic lemma.                                           *)
(* ------------------------------------------------------------------------- *)

let CONVERGES_NEWMAN_PRIME = Miz3_inline.prove
 (`!s. &1 < Re s
       ==> ((\p. clog(Cx(&p)) / Cx(&p) * genzeta p s) sums newman(s))
           {p | prime p}`,
  ("@binding:100/pnt.ml:3153:4:CONVERGES_NEWMAN_PRIME:0", {miz|!s. (&1 < Re s
==> ((\p. clog (Cx (&p)) / Cx (&p) * genzeta p s) sums newman s)
    {p | prime p})
proof
  let s be real^2;
  cases;
  suppose s = Cx (&1) [case_hyp];
  qed by ASM_REWRITE_TAC [RE_CX; REAL_LT_REFL; genzeta; newman], case_hyp;
  suppose ~(s = Cx (&1)) [case_hyp2];
    &1 < Re s
    ==> ((\p.
              clog (Cx (&p)) / Cx (&p) *
              (nearzeta p s + Cx (&1) / Cx (&p) cpow (s - Cx (&1))) /
              (s - Cx (&1))) sums
         (nearnewman s - complex_derivative zeta s / zeta s) /
         (s - Cx (&1)))
        {p | prime p} [sufficient]
    proof
      assume &1 < Re s [hyp];
      ((\p. Cx (log (&p)) / (Cx (&p) cpow s - Cx (&1))) sums
       --(complex_derivative zeta s / zeta s))
      {p | prime p} [fact] by MATCH_MP CONVERGES_LOGZETA'', hyp;
      now [sufficient12]
        let p be num;
        thus p IN {p | prime p}
        ==> (\n.
                 clog (Cx (&n)) / Cx (&n) * nearzeta n s -
                 clog (Cx (&n)) / (Cx (&n) cpow s * (Cx (&n) cpow s - Cx (&1))) +
                 Cx (log (&n)) / (Cx (&n) cpow s - Cx (&1)))
            p =
            (\p.
                 clog (Cx (&p)) / Cx (&p) *
                 (nearzeta p s + Cx (&1) / Cx (&p) cpow (s - Cx (&1))))
            p
        proof
          prime p
          ==> clog (Cx (&p)) / Cx (&p) * nearzeta p s -
              clog (Cx (&p)) / (Cx (&p) cpow s * (Cx (&p) cpow s - Cx (&1))) +
              Cx (log (&p)) / (Cx (&p) cpow s - Cx (&1)) =
              clog (Cx (&p)) / Cx (&p) *
              (nearzeta p s + Cx (&1) / Cx (&p) cpow (s - Cx (&1))) [sufficient13]
          proof
            assume prime p [hyp2];
            ~(Cx (&p) cpow s = Cx (&1)) /\
            ~(Cx (&p) cpow s = Cx (&0)) /\
            ~(Cx (&p) = Cx (&0)) [sufficient21] by ASM_SIMP_TAC [CPOW_NUM_NE_1; PRIME_GE_2; REAL_ARITH `&1 < x ==> &0 < x`; CPOW_EQ_0; CX_INJ; REAL_OF_NUM_EQ; PRIME_IMP_NZ], hyp, hyp2;
            inv (Cx (&p) cpow s - Cx (&1)) -
            inv (Cx (&p) cpow s * (Cx (&p) cpow s - Cx (&1))) =
            inv (Cx (&p) * Cx (&p) cpow s / Cx (&p)) [sufficient20] by MATCH_MP_TAC
              (COMPLEX_FIELD
                 `~(ps = Cx(&1)) /\ ~(ps = Cx(&0)) /\ ~(p = Cx(&0))
                ==> inv(ps - Cx(&1)) - inv(ps * (ps - Cx(&1))) =
                    inv(p * ps / p)`), sufficient21;
            inv (Cx (&p) cpow s - Cx (&1)) -
            inv (Cx (&p) cpow s * (Cx (&p) cpow s - Cx (&1))) =
            inv (Cx (&p) * Cx (&p) cpow s / Cx (&p) pow 1) [sufficient19] by REWRITE_TAC [COMPLEX_POW_1], sufficient20;
            inv (Cx (&p) cpow s - Cx (&1)) -
            inv (Cx (&p) cpow s * (Cx (&p) cpow s - Cx (&1))) =
            inv (Cx (&p) * Cx (&p) cpow (s - Cx (&1))) [sufficient18] by ASM_SIMP_TAC [CPOW_SUB; CPOW_N; CX_INJ; REAL_OF_NUM_EQ; PRIME_IMP_NZ], case_hyp2, hyp, hyp2, sufficient19;
            inv (Cx (&p) cpow s - Cx (&1)) -
            inv (Cx (&p) cpow s * (Cx (&p) cpow s - Cx (&1))) =
            inv (Cx (&p)) * Cx (&1) * inv (Cx (&p) cpow (s - Cx (&1))) [sufficient17] by REWRITE_TAC [COMPLEX_MUL_LID; GSYM COMPLEX_INV_MUL], sufficient18;
            clog (Cx (&p)) *
            (inv (Cx (&p) cpow s - Cx (&1)) -
             inv (Cx (&p) cpow s * (Cx (&p) cpow s - Cx (&1)))) =
            clog (Cx (&p)) *
            inv (Cx (&p)) *
            Cx (&1) *
            inv (Cx (&p) cpow (s - Cx (&1))) [sufficient16] by AP_TERM_TAC, sufficient17;
            clog (Cx (&p)) * inv (Cx (&p) cpow s - Cx (&1)) -
            clog (Cx (&p)) * inv (Cx (&p) cpow s * (Cx (&p) cpow s - Cx (&1))) =
            (clog (Cx (&p)) * inv (Cx (&p))) *
            Cx (&1) *
            inv (Cx (&p) cpow (s - Cx (&1))) [sufficient15] by REWRITE_TAC [GSYM COMPLEX_MUL_ASSOC; GSYM COMPLEX_SUB_LDISTRIB], sufficient16;
            Cx (log (&p)) / (Cx (&p) cpow s - Cx (&1)) -
            clog (Cx (&p)) / (Cx (&p) cpow s * (Cx (&p) cpow s - Cx (&1))) =
            clog (Cx (&p)) / Cx (&p) * Cx (&1) / Cx (&p) cpow (s - Cx (&1)) [sufficient14] by ASM_SIMP_TAC [CX_LOG; REAL_OF_NUM_LT; LT_NZ; PRIME_IMP_NZ; complex_div], case_hyp2, hyp, hyp2, sufficient15;
          qed by MATCH_MP_TAC
            (COMPLEX_RING
               `c - b = a * m ==> (a:complex) * n - b + c = a * (n + m)`), sufficient14;
        qed by REWRITE_TAC [IN_ELIM_THM], sufficient13;
      end;
      forall x.
          x IN {p | prime p}
          ==> (\n.
                   clog (Cx (&n)) / Cx (&n) * nearzeta n s -
                   clog (Cx (&n)) /
                   (Cx (&n) cpow s * (Cx (&n) cpow s - Cx (&1))) +
                   Cx (log (&n)) / (Cx (&n) cpow s - Cx (&1)))
              x =
              (\p.
                   clog (Cx (&p)) / Cx (&p) *
                   (nearzeta p s + Cx (&1) / Cx (&p) cpow (s - Cx (&1))))
              x [sufficient11] by X_GEN_TAC `p:num`, case_hyp2, hyp, sufficient12;
      ((\n.
            clog (Cx (&n)) / Cx (&n) * nearzeta n s -
            clog (Cx (&n)) / (Cx (&n) cpow s * (Cx (&n) cpow s - Cx (&1))) +
            Cx (log (&n)) / (Cx (&n) cpow s - Cx (&1))) sums
       nearnewman s - complex_derivative zeta s / zeta s)
      {p | prime p} <=>
      ((\p.
            clog (Cx (&p)) / Cx (&p) *
            (nearzeta p s + Cx (&1) / Cx (&p) cpow (s - Cx (&1)))) sums
       nearnewman s - complex_derivative zeta s / zeta s)
      {p | prime p} [sufficient10] by MATCH_MP_TAC SUMS_IFF, sufficient11;
      ((\n.
            clog (Cx (&n)) / Cx (&n) * nearzeta n s -
            clog (Cx (&n)) / (Cx (&n) cpow s * (Cx (&n) cpow s - Cx (&1))) +
            Cx (log (&n)) / (Cx (&n) cpow s - Cx (&1))) sums
       nearnewman s - complex_derivative zeta s / zeta s)
      {p | prime p}
      ==> ((\p.
                clog (Cx (&p)) / Cx (&p) *
                (nearzeta p s + Cx (&1) / Cx (&p) cpow (s - Cx (&1)))) sums
           nearnewman s - complex_derivative zeta s / zeta s)
          {p | prime p} [sufficient9] by MATCH_MP_TAC EQ_IMP, sufficient10;
      ((\n.
            (\p.
                 clog (Cx (&p)) / Cx (&p) * nearzeta p s -
                 clog (Cx (&p)) /
                 (Cx (&p) cpow s * (Cx (&p) cpow s - Cx (&1))))
            n +
            (\p. Cx (log (&p)) / (Cx (&p) cpow s - Cx (&1))) n) sums
       nearnewman s + --(complex_derivative zeta s / zeta s))
      {p | prime p}
      ==> ((\p.
                clog (Cx (&p)) / Cx (&p) *
                (nearzeta p s + Cx (&1) / Cx (&p) cpow (s - Cx (&1)))) sums
           nearnewman s - complex_derivative zeta s / zeta s)
          {p | prime p} [sufficient8] by REWRITE_TAC [GSYM complex_sub], sufficient9;
      ((\p.
            clog (Cx (&p)) / Cx (&p) * nearzeta p s -
            clog (Cx (&p)) / (Cx (&p) cpow s * (Cx (&p) cpow s - Cx (&1)))) sums
       nearnewman s)
      {p | prime p} /\
      ((\p. Cx (log (&p)) / (Cx (&p) cpow s - Cx (&1))) sums
       --(complex_derivative zeta s / zeta s))
      {p | prime p}
      ==> ((\p.
                clog (Cx (&p)) / Cx (&p) *
                (nearzeta p s + Cx (&1) / Cx (&p) cpow (s - Cx (&1)))) sums
           nearnewman s - complex_derivative zeta s / zeta s)
          {p | prime p} [sufficient7] by DISCH_THEN ((o) MP_TAC (MATCH_MP SERIES_ADD)), case_hyp2, hyp, sufficient8;
      ((\p.
            clog (Cx (&p)) / Cx (&p) * nearzeta p s -
            clog (Cx (&p)) / (Cx (&p) cpow s * (Cx (&p) cpow s - Cx (&1)))) sums
       nearnewman s)
      {p | prime p}
      ==> ((\p. Cx (log (&p)) / (Cx (&p) cpow s - Cx (&1))) sums
           --(complex_derivative zeta s / zeta s))
          {p | prime p}
      ==> ((\p.
                clog (Cx (&p)) / Cx (&p) *
                (nearzeta p s + Cx (&1) / Cx (&p) cpow (s - Cx (&1)))) sums
           nearnewman s - complex_derivative zeta s / zeta s)
          {p | prime p} [sufficient6] by REWRITE_TAC [IMP_IMP], sufficient7;
      ((\p. Cx (log (&p)) / (Cx (&p) cpow s - Cx (&1))) sums
       --(complex_derivative zeta s / zeta s))
      {p | prime p}
      ==> ((\p.
                clog (Cx (&p)) / Cx (&p) *
                (nearzeta p s + Cx (&1) / Cx (&p) cpow (s - Cx (&1)))) sums
           nearnewman s - complex_derivative zeta s / zeta s)
          {p | prime p} [sufficient5] by FIRST_ASSUM
        ((o) ((o) MP_TAC (MATCH_MP CONVERGES_NEARNEWMAN))
           (MATCH_MP (REAL_ARITH `&1 < x ==> &1 / &2 < x`))), case_hyp2, hyp, sufficient6;
      ((\p.
            clog (Cx (&p)) / Cx (&p) *
            (nearzeta p s + Cx (&1) / Cx (&p) cpow (s - Cx (&1)))) sums
       nearnewman s - complex_derivative zeta s / zeta s)
      {p | prime p} [sufficient4] by MATCH_MP_TAC, sufficient5, fact;
      ((\p.
            (clog (Cx (&p)) * inv (Cx (&p))) *
            (nearzeta p s + Cx (&1) * inv (Cx (&p) cpow (s - Cx (&1))))) sums
       nearnewman s - complex_derivative zeta s * inv (zeta s))
      {p | prime p} [sufficient3] by REWRITE_TAC [GSYM complex_div], sufficient4;
      ((\p.
            ((clog (Cx (&p)) * inv (Cx (&p))) *
             (nearzeta p s + Cx (&1) * inv (Cx (&p) cpow (s - Cx (&1))))) *
            inv (s - Cx (&1))) sums
       (nearnewman s - complex_derivative zeta s * inv (zeta s)) *
       inv (s - Cx (&1)))
      {p | prime p} [sufficient2] by MATCH_MP_TAC SERIES_COMPLEX_RMUL, sufficient3;
    qed by REWRITE_TAC [complex_div; COMPLEX_MUL_ASSOC], sufficient2;
  qed by ASM_REWRITE_TAC [RE_CX; REAL_LT_REFL; genzeta; newman], case_hyp2, sufficient;
end;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now swap the order of summation in the series.                            *)
(* ------------------------------------------------------------------------- *)

let GENZETA_OFFSET = Miz3_inline.prove
 (`!m n s. &1 < Re s /\ m <= n
           ==> genzeta m s - vsum(m..n) (\k. Cx(&1) / Cx(&k) cpow s) =
               genzeta (n + 1) s`,
  ("@binding:100/pnt.ml:3186:4:GENZETA_OFFSET:0", {miz|forall m n s.
    &1 < Re s /\ m <= n
    ==> genzeta m s - vsum (m..n) (\k. Cx (&1) / Cx (&k) cpow s) =
        genzeta (n + 1) s
proof
  let m n be num;
  let s be real^2;
  assume &1 < Re s /\ m <= n [hyp];
  ((((/\) :bool->bool->bool)
    (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
       (\(k :num).
        (((complex_div :real^2->real^2->real^2)
          ((Cx :real->real^2)
           ((real_of_num :num->real)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
         ((((cpow) :real^2->real^2->real^2)
           ((Cx :real->real^2) ((real_of_num :num->real) (k :num))))
          (s :real^2)))))
      (((genzeta :num->real^2->real^2) (m :num)) (s :real^2)))
     ((from :num->num->bool) (m :num))))
   ((((/\) :bool->bool->bool)
     ((((<) :num->num->bool) ((NUMERAL :num->num) (_0 :num)))
      ((((+) :num->num->num) (n :num))
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
    ((((<=) :num->num->bool) (m :num))
     ((((+) :num->num->num) (n :num))
      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))) [sufficient5] by (ASM_SIMP_TAC [GENZETA_CONVERGES] THEN ASM_ARITH_TAC), hyp;
  (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
     (\(k :num).
      (((complex_div :real^2->real^2->real^2)
        ((Cx :real->real^2)
         ((real_of_num :num->real)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
       ((((cpow) :real^2->real^2->real^2)
         ((Cx :real->real^2) ((real_of_num :num->real) (k :num))))
        (s :real^2)))))
    (((vector_sub :real^2->real^2->real^2)
      (((genzeta :num->real^2->real^2) (m :num)) (s :real^2)))
     (((vsum :(num->bool)->(num->real^2)->real^2)
       ((((..) :num->num->num->bool) (m :num))
        ((((-) :num->num->num)
          ((((+) :num->num->num) (n :num))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
      (\(k :num).
       (((complex_div :real^2->real^2->real^2)
         ((Cx :real->real^2)
          ((real_of_num :num->real)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
        ((((cpow) :real^2->real^2->real^2)
          ((Cx :real->real^2) ((real_of_num :num->real) (k :num))))
         (s :real^2)))))))
   ((from :num->num->bool)
    ((((+) :num->num->num) (n :num))
     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))) [sufficient4] by MATCH_MP_TAC SUMS_OFFSET, sufficient5;
  (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
     (\(k :num).
      (((complex_div :real^2->real^2->real^2)
        ((Cx :real->real^2)
         ((real_of_num :num->real)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
       ((((cpow) :real^2->real^2->real^2)
         ((Cx :real->real^2) ((real_of_num :num->real) (k :num))))
        (s :real^2)))))
    (((vector_sub :real^2->real^2->real^2)
      (((genzeta :num->real^2->real^2) (m :num)) (s :real^2)))
     (((vsum :(num->bool)->(num->real^2)->real^2)
       ((((..) :num->num->num->bool) (m :num)) (n :num)))
      (\(k :num).
       (((complex_div :real^2->real^2->real^2)
         ((Cx :real->real^2)
          ((real_of_num :num->real)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
        ((((cpow) :real^2->real^2->real^2)
          ((Cx :real->real^2) ((real_of_num :num->real) (k :num))))
         (s :real^2)))))))
   ((from :num->num->bool)
    ((((+) :num->num->num) (n :num))
     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))) [sufficient3] by GEN_REWRITE_TAC (PAT_CONV (parse_term "\\n. (f sums (a - vsum(m..n) s)) k"))
    [ARITH_RULE (parse_term "n = (n + 1) - 1")], hyp, sufficient4;
  ((((/\) :bool->bool->bool)
    (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
       (\(k :num).
        (((complex_div :real^2->real^2->real^2)
          ((Cx :real->real^2)
           ((real_of_num :num->real)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
         ((((cpow) :real^2->real^2->real^2)
           ((Cx :real->real^2) ((real_of_num :num->real) (k :num))))
          (s :real^2)))))
      (((vector_sub :real^2->real^2->real^2)
        (((genzeta :num->real^2->real^2) (m :num)) (s :real^2)))
       (((vsum :(num->bool)->(num->real^2)->real^2)
         ((((..) :num->num->num->bool) (m :num)) (n :num)))
        (\(k :num).
         (((complex_div :real^2->real^2->real^2)
           ((Cx :real->real^2)
            ((real_of_num :num->real)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
          ((((cpow) :real^2->real^2->real^2)
            ((Cx :real->real^2) ((real_of_num :num->real) (k :num))))
           (s :real^2)))))))
     ((from :num->num->bool)
      ((((+) :num->num->num) (n :num))
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
   (((((sums) :(num->real^2)->real^2->(num->bool)->bool)
      (\(k :num).
       (((complex_div :real^2->real^2->real^2)
         ((Cx :real->real^2)
          ((real_of_num :num->real)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
        ((((cpow) :real^2->real^2->real^2)
          ((Cx :real->real^2) ((real_of_num :num->real) (k :num))))
         (s :real^2)))))
     (((genzeta :num->real^2->real^2)
       ((((+) :num->num->num) (n :num))
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))) (s :real^2)))
    ((from :num->num->bool)
     ((((+) :num->num->num) (n :num))
      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))) [sufficient2] by ASM_SIMP_TAC [GENZETA_CONVERGES], hyp, sufficient3;
  exists f s'.
      (f sums genzeta m s - vsum (m..n) (\k. Cx (&1) / Cx (&k) cpow s))
      s' /\
      (f sums genzeta (n + 1) s) s' [sufficient] by MAP_EVERY EXISTS_TAC
    [parse_term "\\k. Cx(&1) / Cx(&k) cpow s"; parse_term "from(n + 1)"], hyp, sufficient2;
qed by MATCH_MP_TAC SERIES_UNIQUE, sufficient;
|miz}));;

let NEWMAN_CONVERGES = prove
 (`!s. &1 < Re s
       ==> ((\n. vsum {p | prime p /\ p <= n} (\p. clog(Cx(&p)) / Cx(&p)) /
                 Cx(&n) cpow s)
            sums (newman s)) (from 1)`,
  let lemma = prove
   (`vsum (1..n) (\m. vsum {p | prime p /\ p <= m} (\p. f p m)) =
     vsum {p | prime p /\ p <= n} (\p. vsum (p..n) (\m. f p m))`,
    SIMP_TAC[VSUM_VSUM_PRODUCT; FINITE_NUMSEG; FINITE_ATMOST] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_NUMSEG; GSYM CONJ_ASSOC] THEN
    MATCH_MP_TAC VSUM_EQ_GENERAL_INVERSES THEN
    REPEAT(EXISTS_TAC `\(x:num,y:num). (y,x)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_NZ) THEN ASM_ARITH_TAC) in
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[sums; FROM_INTER_NUMSEG; LIM_SEQUENTIALLY] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CONVERGES_NEWMAN_PRIME) THEN
  GEN_REWRITE_TAC LAND_CONV [sums] THEN
  SUBGOAL_THEN `!n. {p | prime p} INTER (0..n) = {p | prime p /\ p <= n}`
   (fun th -> REWRITE_TAC[th])
  THENL [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER; IN_NUMSEG; LE_0];
         ALL_TAC] THEN
  REWRITE_TAC[LIM_SEQUENTIALLY] THEN
  DISCH_THEN(MP_TAC o SPEC `e / &2`) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  REWRITE_TAC[dist] THEN
  DISCH_THEN(X_CHOOSE_THEN `N0:num` (LABEL_TAC "0")) THEN
  SUBGOAL_THEN
   `((\n. Cx(&1 + &1 / (Re s - &1)) *
          (clog(Cx(&n)) + Cx(&24)) / Cx(&n) cpow (s - Cx(&1)))
     --> Cx(&0)) sequentially`
  MP_TAC THENL
   [MATCH_MP_TAC LIM_NULL_COMPLEX_LMUL THEN
    REWRITE_TAC[complex_div; COMPLEX_ADD_RDISTRIB] THEN
    MATCH_MP_TAC LIM_NULL_COMPLEX_ADD THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM complex_div] THEN MATCH_MP_TAC LIM_LOG_OVER_POWER_N;
      MATCH_MP_TAC LIM_NULL_COMPLEX_LMUL THEN
      ONCE_REWRITE_TAC[SIMPLE_COMPLEX_ARITH `inv x = Cx(&1) / x`] THEN
      MATCH_MP_TAC LIM_1_OVER_POWER] THEN
    REWRITE_TAC[RE_SUB; RE_CX] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[LIM_SEQUENTIALLY; dist; COMPLEX_SUB_RZERO] THEN
  DISCH_THEN(MP_TAC o SPEC `e / &2`) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `N1:num` (LABEL_TAC "1")) THEN
  EXISTS_TAC `N0 + N1 + 1` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  REMOVE_THEN "0" (MP_TAC o SPEC `n:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm(x - y) <= e / &2 ==> norm(x - a) < e / &2 ==> norm(y - a) < e`) THEN
  SIMP_TAC[complex_div; GSYM VSUM_COMPLEX_RMUL; FINITE_ATMOST] THEN
  REWRITE_TAC[GSYM complex_div] THEN REWRITE_TAC[lemma] THEN
  SIMP_TAC[FINITE_ATMOST; GSYM VSUM_SUB] THEN SIMP_TAC[complex_div] THEN
  SIMP_TAC[COMPLEX_MUL_ASSOC; VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
  REWRITE_TAC[GSYM COMPLEX_SUB_LDISTRIB] THEN SIMP_TAC[GSYM complex_div] THEN
  ONCE_REWRITE_TAC[SIMPLE_COMPLEX_ARITH `inv x = Cx(&1) / x`] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `norm(vsum {p | prime p /\ p <= n}
              (\p. clog(Cx(&p)) / Cx(&p) * genzeta (n + 1) s))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_EQ_IMP_LE THEN AP_TERM_TAC THEN
    MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM; GENZETA_OFFSET];
    ALL_TAC] THEN
  SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_ATMOST] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `y <= x ==> x < e ==> y <= e`) THEN
  REWRITE_TAC[complex_div] THEN
  ONCE_REWRITE_TAC[COMPLEX_RING `a * b * c:complex = b * a * c`] THEN
  REWRITE_TAC[GSYM complex_div] THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
  SUBGOAL_THEN `~(n = 0) /\ 1 <= n` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP MERTENS) THEN
    DISCH_THEN(MP_TAC o MATCH_MP (REAL_ARITH
     `abs(x - y) <= e ==> &0 <= y ==> abs(x) <= y + e`)) THEN
    ASM_SIMP_TAC[LOG_POS; REAL_OF_NUM_LE] THEN
    MATCH_MP_TAC(REAL_ARITH
      `x' <= x /\ y' = y ==> abs x <= y ==> x' <= y'`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_NORM_LE THEN SIMP_TAC[FINITE_ATMOST; IN_ELIM_THM] THEN
      X_GEN_TAC `p:num` THEN STRIP_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
      ASM_SIMP_TAC[GSYM CX_LOG; REAL_OF_NUM_LT; LT_NZ] THEN
      REWRITE_TAC[GSYM CX_DIV; COMPLEX_NORM_CX] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> abs x <= x`) THEN
      ASM_SIMP_TAC[REAL_LE_DIV; REAL_POS; LOG_POS; REAL_OF_NUM_LE; LE_1];
      ASM_SIMP_TAC[GSYM CX_LOG; REAL_OF_NUM_LT; LT_NZ] THEN
      REWRITE_TAC[GSYM CX_ADD; COMPLEX_NORM_CX] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> abs x = x`) THEN
      ASM_SIMP_TAC[REAL_LE_ADD; REAL_POS; LOG_POS; REAL_OF_NUM_LE; LE_1]];
    MP_TAC(SPECL [`n + 1`; `s:complex`] GENZETA_BOUND) THEN
    ASM_REWRITE_TAC[ADD_EQ_0; ARITH] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> x <= a ==> x <= b`) THEN
    REWRITE_TAC[complex_div; COMPLEX_NORM_MUL] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[REAL_LE_ADD; REAL_LE_DIV; REAL_POS; REAL_SUB_LE;
                 REAL_LT_IMP_LE; REAL_EXP_POS_LE] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[COMPLEX_NORM_CX] THEN
      MATCH_MP_TAC(REAL_ARITH `a <= &1 ==> a + b <= abs(&1 + b)`) THEN
      REWRITE_TAC[real_div; REAL_MUL_LID] THEN MATCH_MP_TAC REAL_INV_LE_1 THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_NORM_INV; NORM_CPOW_REAL; REAL_CX;
                 RE_CX; REAL_OF_NUM_LT; LT_NZ] THEN
    REWRITE_TAC[GSYM REAL_EXP_NEG; REAL_EXP_MONO_LE; RE_SUB; RE_CX] THEN
    REWRITE_TAC[REAL_ARITH `(&1 - s) * l <= --((s - &1) * m) <=>
                            (s - &1) * m <= (s - &1) * l`] THEN
    ASM_SIMP_TAC[REAL_LE_LMUL_EQ; REAL_SUB_LT] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    ASM_REWRITE_TAC[GSYM REAL_OF_NUM_ADD; REAL_OF_NUM_LT; LT_NZ] THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Hence the main result of the analytic part.                               *)
(* ------------------------------------------------------------------------- *)

let MAIN_RESULT = prove
 (`?c. summable (from 1)
        (\n. (vsum {p | prime p /\ p <= n} (\p. clog(Cx(&p)) / Cx(&p)) -
              clog(Cx(&n)) + c) / Cx(&n))`,
  MP_TAC ANALYTIC_NEWMAN_VARIANT THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`c:complex`; `singval:complex`] THEN DISCH_TAC THEN
  EXISTS_TAC `c:complex` THEN MP_TAC(SPECL
   [`\z. if z = Cx(&1) then singval
         else newman z + complex_derivative zeta z + c * zeta z`;
    `\n. vsum {p | prime p /\ p <= n} (\p. clog(Cx(&p)) / Cx(&p)) -
         clog(Cx(&n)) + c`;
    `&24 + norm(c:complex)`]
  NEWMAN_INGHAM_THEOREM_STRONG) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC `Cx(&1)`) THEN
    REWRITE_TAC[RE_CX; real_ge; REAL_LE_REFL] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUMS_SUMMABLE) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMMABLE_EQ) THEN
    SIMP_TAC[IN_FROM; CPOW_N; CX_INJ; REAL_OF_NUM_EQ] THEN
    SIMP_TAC[LE_1; COMPLEX_POW_1]] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC(NORM_ARITH
     `norm(x - y) <= &24 ==> norm(x - y + c) <= &24 + norm c`) THEN
    MP_TAC(SPEC `n:num` MERTENS) THEN ASM_SIMP_TAC[LE_1] THEN
    MATCH_MP_TAC(REAL_ARITH `x = y ==> x <= a ==> y <= a`) THEN
    REWRITE_TAC[GSYM COMPLEX_NORM_CX] THEN AP_TERM_TAC THEN
    SIMP_TAC[GSYM VSUM_CX; CX_SUB; FINITE_ATMOST] THEN
    ASM_SIMP_TAC[GSYM CX_LOG; REAL_OF_NUM_LT; LE_1] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM CX_LOG; CX_DIV; REAL_OF_NUM_LT; LT_NZ; PRIME_IMP_NZ];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN REWRITE_TAC[real_gt] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[RE_CX; REAL_LT_REFL] THEN
  DISCH_TAC THEN
  REWRITE_TAC[complex_div; COMPLEX_ADD_RDISTRIB; COMPLEX_SUB_RDISTRIB] THEN
  REWRITE_TAC[COMPLEX_ADD_ASSOC] THEN MATCH_MP_TAC SERIES_ADD THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP ZETA_CONVERGES) THEN
    REWRITE_TAC[complex_div; COMPLEX_MUL_LID]] THEN
  REWRITE_TAC[complex_sub] THEN MATCH_MP_TAC SERIES_ADD THEN
  REWRITE_TAC[GSYM complex_div] THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[complex_div; GSYM COMPLEX_MUL_LNEG] THEN
    REWRITE_TAC[GSYM complex_div] THEN
    ASM_SIMP_TAC[COMPLEX_DERIVATIVE_ZETA_CONVERGES]] THEN
  ASM_SIMP_TAC[NEWMAN_CONVERGES]);;

(* ------------------------------------------------------------------------- *)
(* The theorem relating summability and convergence.                         *)
(* ------------------------------------------------------------------------- *)

let SUM_GOESTOZERO_LEMMA = Miz3_inline.prove
 (`!a M N.
        abs(sum(M..N) (\i. a(i) / &i)) <= d
        ==> 0 < M /\ M < N /\ (!n. a(n) + log(&n) <= a(n + 1) + log(&n + &1))
            ==> a(M) <= d * &N / (&N - &M) + (&N - &M) / &M /\
                --a(N) <= d * &N / (&N - &M) + (&N - &M) / &M`,
  ("@binding:100/pnt.ml:3373:4:SUM_GOESTOZERO_LEMMA:0", {miz|parameter d be real;
!a M N. (abs (sum (M..N) (\i. a i / &i)) <= d
==> 0 < M /\
    M < N /\
    (forall n. a n + log (&n) <= a (n + 1) + log (&n + &1))
==> a M <= d * &N / (&N - &M) + (&N - &M) / &M /\
    --a N <= d * &N / (&N - &M) + (&N - &M) / &M)
proof
  let a be num->real;
  let M N be num;
  assume abs (sum (M..N) (\i. a i / &i)) <= d [hyp];
  assume 0 < M /\
  M < N /\
  (forall n. a n + log (&n) <= a (n + 1) + log (&n + &1)) [hyp2];
  0 < M [part] by MESON_TAC, hyp2;
  M < N [part2] by MESON_TAC, hyp2;
  forall n. a n + log (&n) <= a (n + 1) + log (&n + &1) [part3] by MESON_TAC, hyp2;
  &0 <= d [fact] by ASM_REAL_ARITH_TAC, hyp;
  0 < N [fact2] by ASM_ARITH_TAC, part2;
  now [sufficient]
    assume &0 < &M [hyp3];
    assume &M < &N [hyp4];
    assume &0 < &N [hyp5];
    thus a M <= d * &N / (&N - &M) + (&N - &M) / &M /\
    --a N <= d * &N / (&N - &M) + (&N - &M) / &M
    proof
      exists a'.
          a' <= d * &N / (&N - &M) + (&N - &M) / &M /\
          a M <= a' /\
          --a N <= a' [sufficient2]
      proof
        take d * &N / (&N - &M) + log (&N / &M);
        thus d * &N / (&N - &M) + log (&N / &M) <=
        d * &N / (&N - &M) + (&N - &M) / &M
        proof
          &0 <= &N - &M /\ &0 <= &M [sufficient62] by ASM_REAL_ARITH_TAC, hyp, hyp3, hyp4, part3, fact, hyp5;
          &0 <= (&N - &M) / &M [sufficient61] by MATCH_MP_TAC REAL_LE_DIV, sufficient62;
          log (&1 + (&N - &M) / &M) <= (&N - &M) / &M [sufficient60] by MATCH_MP_TAC LOG_LE, sufficient61;
          log (&N / &M) <= (&N - &M) / &M [sufficient59] by ASM_SIMP_TAC
            [REAL_FIELD
               `&0 < m /\ &0 < n
                                       ==> n / m = &1 + (n - m) / m`], hyp, hyp3, hyp4, part3, fact, hyp5, sufficient60;
        qed by REWRITE_TAC [REAL_LE_LADD], sufficient59;
        thus a M <= d * &N / (&N - &M) + log (&N / &M) /\
        --a N <= d * &N / (&N - &M) + log (&N / &M)
        proof
          forall m n. &m <= &n ==> a m + log (&m) <= a n + log (&n) [fact3]
          proof
            (forall x. a x + log (&x) <= a x + log (&x)) /\
            (forall x y z.
                 a x + log (&x) <= a y + log (&y) /\
                 a y + log (&y) <= a z + log (&z)
                 ==> a x + log (&x) <= a z + log (&z)) /\
            (forall n. a n + log (&n) <= a (SUC n) + log (&(SUC n))) [sufficient58] by (ASM_REWRITE_TAC [ADD1; GSYM REAL_OF_NUM_ADD] THEN REAL_ARITH_TAC), hyp, hyp3, hyp4, part3, fact, hyp5;
            forall m n. m <= n ==> a m + log (&m) <= a n + log (&n) [sufficient57] by MATCH_MP_TAC TRANSITIVE_STEPWISE_LE, sufficient58;
          qed by REWRITE_TAC [REAL_OF_NUM_LE], sufficient57;
          a M - log (&N / &M) <= (d * &N) / (&N - &M) /\
          --a N - log (&N / &M) <= (d * &N) / (&N - &M) [sufficient5]
          proof
            thus a M - log (&N / &M) <= (d * &N) / (&N - &M)
            proof
              &0 <= a M - log (&N / &M)
              ==> (a M - log (&N / &M)) * (&N - &M + &1) <= d * &N [sufficient34]
              proof
                assume &0 <= a M - log (&N / &M) [hyp10];
                exists y.
                    (&N - &M + &1) * (a M - log (&N * inv (&M))) * inv (&N) <= y /\
                    y <= d [sufficient38]
                proof
                  take abs (sum (M..N) (\i. a i / &i));
                  now [sufficient44]
                    let n be num;
                    thus M <= n /\ n <= N
                    ==> (\n. (a M - log (&N * inv (&M))) * inv (&N)) n <= (\i. a i / &i) n
                    proof
                      assume M <= n /\ n <= N [hyp11];
                      M <= n [part6] by MESON_TAC, hyp11;
                      n <= N [part7] by MESON_TAC, hyp11;
                      now [sufficient45]
                        assume &M <= &n [hyp12];
                        assume &n <= &N [hyp13];
                        thus (\n. (a M - log (&N * inv (&M))) * inv (&N)) n <= (\i. a i / &i) n
                        proof
                          &0 < &n [fact5] by (thenl_ (SUBGOAL_THEN `&0 < &n` ASSUME_TAC)
                            [ASM_REAL_ARITH_TAC; ALL_TAC] THEN FIRST_ASSUM ACCEPT_TAC), hyp, hyp3, hyp4, part3, fact, hyp5, fact3, hyp10, hyp12, hyp13;
                          exists y.
                              (a M - log (&N * inv (&M))) * inv (&N) <= y /\ y <= a n * inv (&n) [sufficient48]
                          proof
                            take (a M - log (&N * inv (&M))) * inv (&n);
                            thus (a M - log (&N * inv (&M))) * inv (&N) <=
                            (a M - log (&N * inv (&M))) * inv (&n)
                            proof
                              &0 < &n /\ &n <= &N [sufficient56] by ASM_REAL_ARITH_TAC, hyp, hyp3, hyp4, part3, fact, hyp5, fact3, hyp10, hyp12, hyp13, fact5;
                              inv (&N) <= inv (&n) [sufficient55] by MATCH_MP_TAC REAL_LE_INV2, sufficient56;
                              &0 <= a M - log (&N * inv (&M)) /\ inv (&N) <= inv (&n) [sufficient54] by ASM_REWRITE_TAC [GSYM real_div], hyp, hyp3, hyp4, part3, fact, hyp5, fact3, hyp10, hyp12, hyp13, fact5, sufficient55;
                            qed by MATCH_MP_TAC REAL_LE_LMUL, sufficient54;
                            thus (a M - log (&N * inv (&M))) * inv (&n) <= a n * inv (&n)
                            proof
                              exists x'. x' <= log (&N) /\ a M - (x' - log (&M)) <= a n [sufficient52]
                              proof
                                take log (&n);
                                thus log (&n) <= log (&N)
                                proof
                                  &0 < &n /\ &n <= &N [sufficient53] by ASM_REAL_ARITH_TAC, hyp, hyp3, hyp4, part3, fact, hyp5, fact3, hyp10, hyp12, hyp13, fact5;
                                qed by MATCH_MP_TAC LOG_MONO_LE_IMP, sufficient53;
                                thus a M - (log (&n) - log (&M)) <= a n by ASM_SIMP_TAC [REAL_ARITH `a - (x - y) <= b <=> a + y <= b + x`], hyp, hyp3, hyp4, part3, fact, hyp5, fact3, hyp10, hyp12, hyp13, fact5;
                              end;
                              a M - (log (&N) - log (&M)) <= a n [sufficient51] by MATCH_MP_TAC
                                (REAL_ARITH
                                   `!x'. x' <= x /\ a - (x' - m) <= b ==> a - (x - m) <= b`), sufficient52;
                              a M - log (&N * inv (&M)) <= a n [sufficient50] by ASM_SIMP_TAC [GSYM real_div; LOG_DIV], hyp, hyp3, hyp4, part3, fact, hyp5, fact3, hyp10, hyp12, hyp13, fact5, sufficient51;
                              a M - log (&N * inv (&M)) <= a n /\ &0 <= inv (&n) [sufficient49] by REWRITE_TAC [REAL_LE_INV_EQ; REAL_POS], sufficient50;
                            qed by MATCH_MP_TAC REAL_LE_RMUL, sufficient49;
                          end;
                          (a M - log (&N * inv (&M))) * inv (&N) <= a n * inv (&n) [sufficient47] by MATCH_MP_TAC REAL_LE_TRANS, sufficient48;
                          (a M - log (&N * inv (&M))) * inv (&N) <= a n / &n [sufficient46] by REWRITE_TAC [real_div], sufficient47;
                        qed by REWRITE_TAC [GSYM REAL_MUL_LNEG; REAL_NEG_SUB; REAL_SUB_RNEG], sufficient46;
                      end;
                    qed by RULE_ASSUM_TAC (REWRITE_RULE [GSYM REAL_OF_NUM_LE]), hyp, hyp3, hyp4, part3, fact, hyp5, fact3, hyp10, part6, part7, sufficient45;
                  end;
                  forall i.
                      M <= i /\ i <= N
                      ==> (\n. (a M - log (&N * inv (&M))) * inv (&N)) i <=
                          (\i. a i / &i) i [sufficient43] by X_GEN_TAC `n:num`, hyp, hyp3, hyp4, part3, fact, hyp5, fact3, hyp10, sufficient44;
                  sum (M..N) (\n. (a M - log (&N * inv (&M))) * inv (&N)) <=
                  sum (M..N) (\i. a i / &i) [sufficient42] by MATCH_MP_TAC SUM_LE_NUMSEG, sufficient43;
                  &((N + 1) - M) * (a M - log (&N * inv (&M))) * inv (&N) <=
                  sum (M..N) (\i. a i / &i) [sufficient41] by REWRITE_TAC [GSYM SUM_CONST_NUMSEG; GSYM SUM_NEG], sufficient42;
                  (&N - &M + &1) * (a M - log (&N * inv (&M))) * inv (&N) <=
                  sum (M..N) (\i. a i / &i) [sufficient40] by thenl_ (SUBGOAL_THEN `&N - &M + &1 = &((N + 1) - M)` SUBST1_TAC)
                    [then_
                       (ASM_SIMP_TAC
                          [GSYM REAL_OF_NUM_SUB;
                          GSYM REAL_OF_NUM_ADD;
                          GSYM REAL_OF_NUM_LE;
                          REAL_ARITH `m < n ==> m <= n + &1`]) REAL_ARITH_TAC;
                    ALL_TAC], hyp, hyp3, hyp4, part3, fact, hyp5, fact3, hyp10, sufficient41;
                  (&N - &M + &1) * (a M - log (&N * inv (&M))) * inv (&N) <=
                  abs (sum (M..N) (\i. a i / &i)) [sufficient39] by MATCH_MP_TAC (REAL_ARITH `x <= a ==> x <= abs a`), sufficient40;
                qed by ASM_REWRITE_TAC [], hyp, hyp3, hyp4, part3, fact, hyp5, fact3, hyp10, sufficient39;
                (&N - &M + &1) * (a M - log (&N * inv (&M))) * inv (&N) <= d [sufficient37] by MATCH_MP_TAC REAL_LE_TRANS, sufficient38;
                ((a M - log (&N * inv (&M))) * (&N - &M + &1)) * inv (&N) <= d [sufficient36] by ONCE_REWRITE_TAC [REAL_ARITH `(x * y) * z:real = y * (x * z)`], sufficient37;
                ((a M - log (&N / &M)) * (&N - &M + &1)) / &N <= d [sufficient35] by REWRITE_TAC [real_div], sufficient36;
              qed by ASM_SIMP_TAC [GSYM REAL_LE_LDIV_EQ], hyp, hyp3, hyp4, part3, fact, hyp5, fact3, hyp10, sufficient35;
              &0 <= (d * &N) / (&N - &M + &1) /\
              (&0 <= a M - log (&N / &M)
               ==> a M - log (&N / &M) <= (d * &N) / (&N - &M + &1)) [sufficient33] by ASM_SIMP_TAC
                [REAL_LE_RDIV_EQ;
                REAL_ARITH `m < n ==> &0 < n - m + &1`;
                REAL_LE_DIV;
                REAL_LE_MUL;
                REAL_MUL_LZERO;
                REAL_POS], hyp, hyp3, hyp4, part3, fact, hyp5, fact3, sufficient34;
              a M - log (&N / &M) <= (d * &N) / (&N - &M + &1) [sufficient32] by MATCH_MP_TAC
                (REAL_ARITH `&0 <= y /\ (&0 <= x ==> x <= y) ==> x <= y`), sufficient33;
            qed by thenl_
              (then_
                 (then_ (MATCH_MP_TAC REAL_LE_TRANS)
                    (EXISTS_TAC `(d * &N) / (&N - &M + &1)`)) CONJ_TAC)
              [ALL_TAC;
              then_
                (then_
                   (then_ (then_ (REWRITE_TAC [real_div]) (MATCH_MP_TAC REAL_LE_LMUL))
                      (ASM_SIMP_TAC [REAL_POS; REAL_LE_MUL])) (MATCH_MP_TAC REAL_LE_INV2))
                ASM_REAL_ARITH_TAC], hyp, hyp3, hyp4, part3, fact, hyp5, fact3, sufficient32;
            thus --a N - log (&N / &M) <= (d * &N) / (&N - &M)
            proof
              &0 <= --a N - log (&N / &M)
              ==> (--a N - log (&N / &M)) * (&N - &M + &1) <= d * &N [sufficient8]
              proof
                assume &0 <= --a N - log (&N / &M) [hyp6];
                exists y.
                    (&N - &M + &1) * (--a N - log (&N * inv (&M))) * inv (&N) <= y /\
                    y <= d [sufficient12]
                proof
                  take abs (sum (M..N) (\i. a i / &i));
                  now [sufficient18]
                    let n be num;
                    thus M <= n /\ n <= N
                    ==> (\i. a i / &i) n <=
                        (\x. --((--a N - log (&N * inv (&M))) * inv (&N))) n
                    proof
                      assume M <= n /\ n <= N [hyp7];
                      M <= n [part4] by MESON_TAC, hyp7;
                      n <= N [part5] by MESON_TAC, hyp7;
                      now [sufficient19]
                        assume &M <= &n [hyp8];
                        assume &n <= &N [hyp9];
                        thus (\i. a i / &i) n <=
                        (\x. --((--a N - log (&N * inv (&M))) * inv (&N))) n
                        proof
                          &0 < &n [fact4] by (thenl_ (SUBGOAL_THEN `&0 < &n` ASSUME_TAC)
                            [ASM_REAL_ARITH_TAC; ALL_TAC] THEN FIRST_ASSUM ACCEPT_TAC), hyp, hyp3, hyp4, part3, fact, hyp5, fact3, hyp6, hyp8, hyp9;
                          exists y.
                              a n * inv (&n) <= y /\ y <= (log (&N * inv (&M)) + a N) * inv (&N) [sufficient22]
                          proof
                            take (log (&N * inv (&M)) + a N) * inv (&n);
                            thus a n * inv (&n) <= (log (&N * inv (&M)) + a N) * inv (&n)
                            proof
                              exists x'. log (&M) <= x' /\ a n <= log (&N) - x' + a N [sufficient30]
                              proof
                                take log (&n);
                                thus log (&M) <= log (&n)
                                proof
                                  &0 < &M /\ &M <= &n [sufficient31] by ASM_REAL_ARITH_TAC, hyp, hyp3, hyp4, part3, fact, hyp5, fact3, hyp6, hyp8, hyp9, fact4;
                                qed by MATCH_MP_TAC LOG_MONO_LE_IMP, sufficient31;
                                thus a n <= log (&N) - log (&n) + a N by ASM_SIMP_TAC [REAL_ARITH `a <= x - y + b <=> a + y <= b + x`], hyp, hyp3, hyp4, part3, fact, hyp5, fact3, hyp6, hyp8, hyp9, fact4;
                              end;
                              a n <= log (&N) - log (&M) + a N [sufficient29] by MATCH_MP_TAC
                                (REAL_ARITH
                                   `!x'. x <= x' /\ a <= y - x' + b ==> a <= y - x + b`), sufficient30;
                              a n <= log (&N * inv (&M)) + a N [sufficient28] by ASM_SIMP_TAC [GSYM real_div; LOG_DIV], hyp, hyp3, hyp4, part3, fact, hyp5, fact3, hyp6, hyp8, hyp9, fact4, sufficient29;
                              a n <= log (&N * inv (&M)) + a N /\ &0 <= inv (&n) [sufficient27] by REWRITE_TAC [REAL_LE_INV_EQ; REAL_POS], sufficient28;
                            qed by MATCH_MP_TAC REAL_LE_RMUL, sufficient27;
                            thus (log (&N * inv (&M)) + a N) * inv (&n) <=
                            (log (&N * inv (&M)) + a N) * inv (&N)
                            proof
                              &0 < &n /\ &n <= &N [sufficient26] by ASM_REAL_ARITH_TAC, hyp, hyp3, hyp4, part3, fact, hyp5, fact3, hyp6, hyp8, hyp9, fact4;
                              inv (&N) <= inv (&n) [sufficient25] by MATCH_MP_TAC REAL_LE_INV2, sufficient26;
                              &0 <= --(log (&N * inv (&M)) + a N) /\ inv (&N) <= inv (&n) [sufficient24] by ASM_SIMP_TAC
                                [GSYM real_div; REAL_ARITH `--(x + y:real) = --y - x`], hyp, hyp3, hyp4, part3, fact, hyp5, fact3, hyp6, hyp8, hyp9, fact4, sufficient25;
                              --(log (&N * inv (&M)) + a N) * inv (&N) <=
                              --(log (&N * inv (&M)) + a N) * inv (&n) [sufficient23] by MATCH_MP_TAC REAL_LE_LMUL, sufficient24;
                            qed by ONCE_REWRITE_TAC
                              [REAL_ARITH `a * x <= a * y <=> --a * y <= --a * x`], sufficient23;
                          end;
                          a n * inv (&n) <= (log (&N * inv (&M)) + a N) * inv (&N) [sufficient21] by MATCH_MP_TAC REAL_LE_TRANS, sufficient22;
                          a n / &n <= (log (&N * inv (&M)) + a N) * inv (&N) [sufficient20] by REWRITE_TAC [real_div], sufficient21;
                        qed by REWRITE_TAC [GSYM REAL_MUL_LNEG; REAL_NEG_SUB; REAL_SUB_RNEG], sufficient20;
                      end;
                    qed by RULE_ASSUM_TAC (REWRITE_RULE [GSYM REAL_OF_NUM_LE]), hyp, hyp3, hyp4, part3, fact, hyp5, fact3, hyp6, part4, part5, sufficient19;
                  end;
                  forall i.
                      M <= i /\ i <= N
                      ==> (\i. a i / &i) i <=
                          (\x. --((--a N - log (&N * inv (&M))) * inv (&N))) i [sufficient17] by X_GEN_TAC `n:num`, hyp, hyp3, hyp4, part3, fact, hyp5, fact3, hyp6, sufficient18;
                  sum (M..N) (\i. a i / &i) <=
                  sum (M..N) (\x. --((--a N - log (&N * inv (&M))) * inv (&N))) [sufficient16] by MATCH_MP_TAC SUM_LE_NUMSEG, sufficient17;
                  sum (M..N) (\i. a i / &i) <=
                  --(&((N + 1) - M) * (--a N - log (&N * inv (&M))) * inv (&N)) [sufficient15] by REWRITE_TAC [GSYM SUM_CONST_NUMSEG; GSYM SUM_NEG], sufficient16;
                  sum (M..N) (\i. a i / &i) <=
                  --((&N - &M + &1) * (--a N - log (&N * inv (&M))) * inv (&N)) [sufficient14] by thenl_ (SUBGOAL_THEN `&N - &M + &1 = &((N + 1) - M)` SUBST1_TAC)
                    [then_
                       (ASM_SIMP_TAC
                          [GSYM REAL_OF_NUM_SUB;
                          GSYM REAL_OF_NUM_ADD;
                          GSYM REAL_OF_NUM_LE;
                          REAL_ARITH `m < n ==> m <= n + &1`]) REAL_ARITH_TAC;
                    ALL_TAC], hyp, hyp3, hyp4, part3, fact, hyp5, fact3, hyp6, sufficient15;
                  (&N - &M + &1) * (--a N - log (&N * inv (&M))) * inv (&N) <=
                  abs (sum (M..N) (\i. a i / &i)) [sufficient13] by MATCH_MP_TAC (REAL_ARITH `a <= --x ==> x <= abs a`), sufficient14;
                qed by ASM_REWRITE_TAC [], hyp, hyp3, hyp4, part3, fact, hyp5, fact3, hyp6, sufficient13;
                (&N - &M + &1) * (--a N - log (&N * inv (&M))) * inv (&N) <= d [sufficient11] by MATCH_MP_TAC REAL_LE_TRANS, sufficient12;
                ((--a N - log (&N * inv (&M))) * (&N - &M + &1)) * inv (&N) <= d [sufficient10] by ONCE_REWRITE_TAC [REAL_ARITH `(x * y) * z:real = y * (x * z)`], sufficient11;
                ((--a N - log (&N / &M)) * (&N - &M + &1)) / &N <= d [sufficient9] by REWRITE_TAC [real_div], sufficient10;
              qed by ASM_SIMP_TAC [GSYM REAL_LE_LDIV_EQ], hyp, hyp3, hyp4, part3, fact, hyp5, fact3, hyp6, sufficient9;
              &0 <= (d * &N) / (&N - &M + &1) /\
              (&0 <= --a N - log (&N / &M)
               ==> --a N - log (&N / &M) <= (d * &N) / (&N - &M + &1)) [sufficient7] by ASM_SIMP_TAC
                [REAL_LE_RDIV_EQ;
                REAL_ARITH `m < n ==> &0 < n - m + &1`;
                REAL_LE_DIV;
                REAL_LE_MUL;
                REAL_MUL_LZERO;
                REAL_POS], hyp, hyp3, hyp4, part3, fact, hyp5, fact3, sufficient8;
              --a N - log (&N / &M) <= (d * &N) / (&N - &M + &1) [sufficient6] by MATCH_MP_TAC
                (REAL_ARITH `&0 <= y /\ (&0 <= x ==> x <= y) ==> x <= y`), sufficient7;
            qed by thenl_
              (then_
                 (then_ (MATCH_MP_TAC REAL_LE_TRANS)
                    (EXISTS_TAC `(d * &N) / (&N - &M + &1)`)) CONJ_TAC)
              [ALL_TAC;
              then_
                (then_
                   (then_ (then_ (REWRITE_TAC [real_div]) (MATCH_MP_TAC REAL_LE_LMUL))
                      (ASM_SIMP_TAC [REAL_POS; REAL_LE_MUL])) (MATCH_MP_TAC REAL_LE_INV2))
                ASM_REAL_ARITH_TAC], hyp, hyp3, hyp4, part3, fact, hyp5, fact3, sufficient6;
          end;
          a M - log (&N * inv (&M)) <= (d * &N) * inv (&N - &M) /\
          --a N - log (&N * inv (&M)) <= (d * &N) * inv (&N - &M) [sufficient4] by REWRITE_TAC [GSYM real_div], sufficient5;
          a M - log (&N / &M) <= d * &N / (&N - &M) /\
          --a N - log (&N / &M) <= d * &N / (&N - &M) [sufficient3] by REWRITE_TAC [real_div; REAL_MUL_ASSOC], sufficient4;
        qed by REWRITE_TAC [GSYM REAL_LE_SUB_RADD], sufficient3;
      end;
    qed by MATCH_MP_TAC
      (REAL_ARITH
         `!a. a <= b /\ x <= a /\ y <= a ==> x <= b /\ y <= b`), sufficient2;
  end;
qed by RULE_ASSUM_TAC (REWRITE_RULE [GSYM REAL_OF_NUM_LT]), hyp, part, part2, part3, fact, fact2, sufficient;
|miz}));;

let SUM_GOESTOZERO_THEOREM = prove
 (`!a c. ((\i. a(i) / &i) real_sums c) (from 1) /\
         (!n. a(n) + log(&n) <= a(n + 1) + log(&n + &1))
         ==> (a ---> &0) sequentially`,
  let lemma = prove
   (`(!e. &0 < e /\ e < &1 / &4 ==> ?N:num. !n. N <= n ==> f(n) < e)
     ==> (!e. &0 < e ==> ?N. !n. N <= n ==> f(n) < e)`,
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `min e (&1 / &5)`) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MESON_TAC[REAL_LT_MIN]) in
  REWRITE_TAC[LEFT_FORALL_IMP_THM; LEFT_EXISTS_AND_THM] THEN
  REWRITE_TAC[REAL_SERIES_CAUCHY] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN
  MATCH_MP_TAC lemma THEN X_GEN_TAC `e:real` THEN
  STRIP_TAC THEN REWRITE_TAC[REAL_SUB_RZERO] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(e / &8) pow 2`) THEN
  ASM_SIMP_TAC[REAL_POW_LT; REAL_LT_DIV; REAL_OF_NUM_LT; ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `N0:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `e / &4` REAL_ARCH_INV) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_OF_NUM_LT; ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `N1:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `2 * N0 + N1 + 7` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MP_TAC(SPEC `&n * e / &4` FLOOR) THEN
  MP_TAC(SPEC `&n * e / &4` FLOOR_POS) THEN
  ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_DIV; REAL_POS; REAL_LT_IMP_LE] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC) THEN STRIP_TAC THEN
  SUBGOAL_THEN `0 < k /\ 4 * k <= n` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[LT_NZ] THEN DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `&n * e / &4 < &0 + &1` THEN
      REWRITE_TAC[REAL_NOT_LT; REAL_ADD_LID] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&N1 * e / &4` THEN
      CONJ_TAC THENL
       [ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
        ASM_SIMP_TAC[GSYM REAL_LE_LDIV_EQ; REAL_OF_NUM_LT; LT_NZ] THEN
        ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_RMUL THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_OF_NUM_LE] THEN ASM_ARITH_TAC];
      REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_MUL] THEN
      REWRITE_TAC[REAL_ARITH `&4 * x <= y <=> x <= y * inv(&4)`] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&n * e / &4` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_BOUNDS_LT] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`n - k:num`; `n:num`]);
    FIRST_ASSUM(MP_TAC o SPECL [`n:num`; `n + k:num`])] THEN
  (ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
   REWRITE_TAC[FROM_INTER_NUMSEG_GEN] THEN
   COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
   DISCH_THEN(MP_TAC o MATCH_MP REAL_LT_IMP_LE) THEN
   DISCH_THEN(MP_TAC o MATCH_MP SUM_GOESTOZERO_LEMMA) THEN
   ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC])
  THENL
   [DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    MATCH_MP_TAC(REAL_ARITH `a < b ==> --x <= a ==> --b < x`);
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC(REAL_ARITH `a < b ==> x <= a ==> x < b`)] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; ARITH_RULE `4 * k <= n ==> k <= n`;
               GSYM REAL_OF_NUM_ADD] THEN
  REWRITE_TAC[REAL_ARITH `n - (n - k):real = k`;
              REAL_ARITH `(n + k) - n:real = k`] THEN
  MATCH_MP_TAC(REAL_ARITH
   `x < e / &2 /\ y < e / &2 ==> x + y < e`) THEN
  ASM_SIMP_TAC[REAL_LT_LMUL_EQ; REAL_ARITH
   `(e / &8) pow 2 * x < e / &2 <=> e * e / &16 * x < e * &2`] THEN
  REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN REWRITE_TAC[GSYM real_div] THEN
  ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_SUB_LT; REAL_OF_NUM_LT;
               ARITH_RULE `0 < k /\ 4 * k <= n ==> k < n`;
               ARITH_RULE `~(n < 1) ==> 0 < n`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH
     `n * e / &4 < k + &1 /\ &1 <= k ==> e / &16 * n < &2 * k`) THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
    MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `&n * e / &4` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[REAL_LT_LMUL_EQ; REAL_ARITH
     `n * e / &4 < e / &2 * m <=> e * n < e * &2 * m`] THEN
    REWRITE_TAC[REAL_ARITH `n < &2 * (n - k) <=> &2 * k < n`] THEN
    REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
    MATCH_MP_TAC(REAL_ARITH
     `n * e / &4 < k + &1 /\ &1 <= k /\ (&1 / &4 + e / &16) * k < &1 * k
      ==> e / &16 * (n + k) < &2 * k`) THEN
    ASM_SIMP_TAC[REAL_LT_RMUL_EQ; REAL_OF_NUM_LE; REAL_OF_NUM_LT;
                 ARITH_RULE `1 <= n <=> 0 < n`] THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC(REAL_ARITH
     `k <= n * e / &4 /\ &0 < n * e ==> k < e / &2 * n`) THEN
    ASM_SIMP_TAC[REAL_LT_MUL; REAL_OF_NUM_LT;
                 ARITH_RULE `~(n < 1) ==> 0 < n`]]);;

(* ------------------------------------------------------------------------- *)
(* Hence transform into the desired limit.                                   *)
(* ------------------------------------------------------------------------- *)

let MERTENS_LIMIT = prove
 (`?c. ((\n. sum {p | prime p /\ p <= n} (\p. log(&p) / &p) - log(&n))
        ---> c) sequentially`,
  X_CHOOSE_THEN `c:complex` MP_TAC MAIN_RESULT THEN
  REWRITE_TAC[summable] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `--Re(c)` THEN ONCE_REWRITE_TAC[REALLIM_NULL] THEN
  MATCH_MP_TAC SUM_GOESTOZERO_THEOREM THEN EXISTS_TAC `Re l` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP REAL_SUMS_RE) THEN
    REWRITE_TAC[o_DEF] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] REAL_SUMS_EQ) THEN
    X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RE_ADD; RE_DIV_CX; RE_SUB; REAL_SUB_RNEG] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[GSYM CX_LOG; REAL_OF_NUM_LT; LE_1; RE_CX] THEN
    SIMP_TAC[RE_VSUM; FINITE_ATMOST] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC SUM_EQ THEN
    SIMP_TAC[IN_ELIM_THM; GSYM CX_LOG; REAL_OF_NUM_LT; PRIME_IMP_NZ; LT_NZ;
             GSYM CX_DIV; RE_CX];
    GEN_TAC THEN REWRITE_TAC[REAL_OF_NUM_ADD] THEN MATCH_MP_TAC(REAL_ARITH
     `s <= s' ==> (s - l - c) + l <= (s' - l' - c) + l'`) THEN
    MATCH_MP_TAC SUM_SUBSET THEN REWRITE_TAC[FINITE_ATMOST] THEN
    REWRITE_TAC[IN_DIFF; IN_ELIM_THM] THEN CONJ_TAC THEN
    X_GEN_TAC `p:num` THEN ASM_CASES_TAC `prime p` THEN ASM_REWRITE_TAC[] THENL
     [ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC LOG_POS THEN FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    REWRITE_TAC[REAL_OF_NUM_LE] THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Reformulate the PNT using partial summation.                              *)
(* ------------------------------------------------------------------------- *)

let PNT_PARTIAL_SUMMATION = Miz3_inline.prove
 (`&(CARD {p | prime p /\ p <= n}) =
        sum(1..n)
         (\k. &k / log (&k) *
              (sum {p | prime p /\ p <= k} (\p. log (&p) / &p) -
               sum {p | prime p /\ p <= k - 1} (\p. log (&p) / &p)))`,
  ("@binding:100/pnt.ml:3582:4:PNT_PARTIAL_SUMMATION:0", {miz|parameter n be num;
&(CARD {p | prime p /\ p <= n}) =
sum (1..n)
(\k.
     &k / log (&k) *
     (sum {p | prime p /\ p <= k} (\p. log (&p) / &p) -
      sum {p | prime p /\ p <= k - 1} (\p. log (&p) / &p)))
proof
  now [sufficient6]
    let p be num;
    thus p IN 1..n
    ==> (\p. if prime p then &1 else &0) p =
        (\k.
             &k / log (&k) *
             (sum (1..k) (\p. if prime p then log (&p) / &p else &0) -
              sum (1..k - 1) (\p. if prime p then log (&p) / &p else &0)))
        p
    proof
      1 <= p /\ p <= n
      ==> (if prime p then &1 else &0) =
          &p / log (&p) *
          (sum (1..p) (\p. if prime p then log (&p) / &p else &0) -
           sum (1..p - 1) (\p. if prime p then log (&p) / &p else &0)) [sufficient7]
      proof
        assume 1 <= p /\ p <= n [hyp];
        1 <= p [part] by MESON_TAC, hyp;
        p <= n [part2] by MESON_TAC, hyp;
        (if prime p then &1 else &0) =
        &p / log (&p) * (if prime p then log (&p) / &p else &0) [sufficient11]
        proof
          cases;
          suppose prime p [case_hyp];
            &0 < &p /\ &0 < log (&p) [sufficient13] by ASM_SIMP_TAC
              [LOG_POS_LT;
              REAL_OF_NUM_LT;
              LE_1;
              PRIME_GE_2;
              ARITH_RULE `2 <= p ==> 1 < p`], part, case_hyp;
            &1 = &p / log (&p) * log (&p) / &p [sufficient12] by MATCH_MP_TAC
              (REAL_FIELD `&0 < x /\ &0 < y ==> &1 = x / y * y / x`), sufficient13;
            &1 = &p / log (&p) * (if true then log (&p) / &p else &0) [reduced] by ASM_REWRITE_TAC [REAL_MUL_RZERO], part, part2, case_hyp, sufficient12;
          qed by REWRITE_TAC, case_hyp, reduced;
          suppose ~prime p [case_hyp2];
          qed by ASM_REWRITE_TAC [REAL_MUL_RZERO], case_hyp2;
        end;
        (if prime p then &1 else &0) =
        &p / log (&p) *
        (if prime (SUC (p - 1))
         then log (&(SUC (p - 1))) / &(SUC (p - 1))
         else &0) [sufficient10] by ASM_SIMP_TAC [ARITH_RULE `1 <= p ==> SUC(p - 1) = p`], part, part2, sufficient11;
        (if prime p then &1 else &0) =
        &p / log (&p) *
        ((sum (1..p - 1) (\p. if prime p then log (&p) / &p else &0) +
          (if prime (SUC (p - 1))
           then log (&(SUC (p - 1))) / &(SUC (p - 1))
           else &0)) -
         sum (1..p - 1) (\p. if prime p then log (&p) / &p else &0)) [sufficient9] by REWRITE_TAC [REAL_ADD_SUB], sufficient10;
        (if prime p then &1 else &0) =
        &p / log (&p) *
        (sum (1..SUC (p - 1)) (\p. if prime p then log (&p) / &p else &0) -
         sum (1..p - 1) (\p. if prime p then log (&p) / &p else &0)) [sufficient8] by SIMP_TAC [SUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC n`], part, part2, sufficient9;
      qed by FIRST_ASSUM
        (fun th ->
           GEN_REWRITE_TAC (PAT_CONV `\x. l = a * (sum(1..x) f - s)`)
             [MATCH_MP (ARITH_RULE `1 <= p ==> p = SUC(p - 1)`) th]), part, part2, sufficient8;
    qed by REWRITE_TAC [IN_NUMSEG], sufficient7;
  end;
  forall x.
      x IN 1..n
      ==> (\p. if prime p then &1 else &0) x =
          (\k.
               &k / log (&k) *
               (sum (1..k) (\p. if prime p then log (&p) / &p else &0) -
                sum (1..k - 1)
                (\p. if prime p then log (&p) / &p else &0)))
          x [sufficient5] by X_GEN_TAC `p:num`, sufficient6;
  sum (1..n) (\p. if prime p then &1 else &0) =
  sum (1..n)
  (\k.
       &k / log (&k) *
       (sum (1..k) (\p. if prime p then log (&p) / &p else &0) -
        sum (1..k - 1) (\p. if prime p then log (&p) / &p else &0))) [sufficient4] by MATCH_MP_TAC SUM_EQ, sufficient5;
  sum {p | p IN 1..n /\ prime p} (\n. &1) =
  sum (1..n)
  (\k.
       &k / log (&k) *
       (sum {p | p IN 1..k /\ prime p} (\p. log (&p) / &p) -
        sum {p | p IN 1..k - 1 /\ prime p} (\p. log (&p) / &p))) [sufficient3] by SIMP_TAC [FINITE_NUMSEG; SUM_RESTRICT_SET], sufficient4;
  &(CARD {p | p IN 1..n /\ prime p}) * &1 =
  sum (1..n)
  (\k.
       &k / log (&k) *
       (sum {p | p IN 1..k /\ prime p} (\p. log (&p) / &p) -
        sum {p | p IN 1..k - 1 /\ prime p} (\p. log (&p) / &p))) [sufficient2] by SIMP_TAC [GSYM SUM_CONST; FINITE_NUMSEG; FINITE_RESTRICT], sufficient3;
  &(CARD {p | p IN 1..n /\ prime p}) =
  sum (1..n)
  (\k.
       &k / log (&k) *
       (sum {p | p IN 1..k /\ prime p} (\p. log (&p) / &p) -
        sum {p | p IN 1..k - 1 /\ prime p} (\p. log (&p) / &p))) [sufficient] by GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID], sufficient2;
qed by REWRITE_TAC [PRIME_ATMOST_ALT], sufficient;
|miz}));;

let SUM_PARTIAL_LIMIT = Miz3_inline.prove
 (`!f e c M.
        (!k. M <= k ==> &0 < f k) /\
        (!k. M <= k ==> f(k) <= f(k + 1)) /\
        ((\k. inv(f k)) ---> &0) sequentially /\
        (e ---> c) sequentially
        ==> ((\n. (sum(1..n) (\k. e(k) * (f(k + 1) - f(k))) - e(n) * f(n + 1)) /
                  f(n + 1)) ---> &0) sequentially`,
  ("@binding:100/pnt.ml:3605:4:SUM_PARTIAL_LIMIT:0", {miz|!f e c M.
    (!k. M <= k ==> real_lt (real_of_num 0) (f k)) /\
    (!k. M <= k ==> real_le (f k) (f (k + 1))) /\
    ((\k. real_inv (f k)) ---> (real_of_num 0)) sequentially /\
    (e ---> c) sequentially
    ==> ((\n.
              real_div
              (real_sub
               (sum (1..n)
               (\k. real_mul (e k) (real_sub (f (k + 1)) (f k))))
              (real_mul (e n) (f (n + 1))))
              (f (n + 1))) --->
         (real_of_num 0))
        sequentially [1]
proof
  !M c e f.
      (!k. M <= k ==> real_lt (real_of_num 0) (f k)) /\
      (!k. M <= k ==> real_le (f k) (f (k + 1))) /\
      ((\k. real_inv (f k)) ---> (real_of_num 0)) sequentially /\
      (e ---> c) sequentially
      ==> ((\n.
                real_div
                (real_sub
                 (sum (1..n)
                 (\k. real_mul (e k) (real_sub (f (k + 1)) (f k))))
                (real_mul (e n) (f (n + 1))))
                (f (n + 1))) --->
           (real_of_num 0))
          sequentially [2]
  proof
    let M be num;
    let c be real;
    let e f be num->real;
    (!k. M <= k ==> real_lt (real_of_num 0) (f k))
    ==> (!k. M <= k ==> real_le (f k) (f (k + 1))) /\
    ((\k. real_inv (f k)) ---> (real_of_num 0)) sequentially /\
    (e ---> c) sequentially
    ==> ((\n.
    real_div
    (real_sub
     (sum (1..n) (\k. real_mul (e k) (real_sub (f (k + 1)) (f k))))
    (real_mul (e n) (f (n + 1))))
    (f (n + 1))) --->
    (real_of_num 0))
    sequentially [3]
    proof
      assume !k. M <= k ==> real_lt (real_of_num 0) (f k) [4];
      (!k. M <= k ==> real_le (f k) (f (k + 1)))
      ==> ((\k. real_inv (f k)) ---> (real_of_num 0)) sequentially /\
          (e ---> c) sequentially
      ==> ((\n.
                real_div
                (real_sub
                 (sum (1..n)
                 (\k. real_mul (e k) (real_sub (f (k + 1)) (f k))))
                (real_mul (e n) (f (n + 1))))
                (f (n + 1))) --->
           (real_of_num 0))
          sequentially [5]
      proof
        assume !k. M <= k ==> real_le (f k) (f (k + 1)) [6];
        (e ---> c) sequentially
        ==> ((\k. real_inv (f k)) ---> (real_of_num 0)) sequentially
        ==> ((\n.
                  real_div
                  (real_sub
                   (sum (1..n)
                   (\k. real_mul (e k) (real_sub (f (k + 1)) (f k))))
                  (real_mul (e n) (f (n + 1))))
                  (f (n + 1))) --->
             (real_of_num 0))
            sequentially [7]
        proof
          assume (e ---> c) sequentially [8];
          assume ((\k. real_inv (f k)) ---> (real_of_num 0))
                 sequentially [9];
          !k. M <= k ==> real_le (real_of_num 0) (f k) [10]
            by MIZ3_HOL_CONTEXT [""; ""; "g"; "e"] (ASM_SIMP_TAC [REAL_LT_IMP_LE]),4,6,9,8;
          (!k. M <= k ==> real_le (real_of_num 0) (f k))
          ==> ((\n.
                    real_div
                    (real_sub
                     (sum (1..n)
                     (\k. real_mul (e k) (real_sub (f (k + 1)) (f k))))
                    (real_mul (e n) (f (n + 1))))
                    (f (n + 1))) --->
               (real_of_num 0))
              sequentially [11]
          proof
            assume !k. M <= k ==> real_le (real_of_num 0) (f k) [12];
            !d.
                real_lt (real_of_num 0) d
                ==> eventually
                    (\x.
                         real_lt
                         (real_abs
                         (real_sub
                          (real_div
                           (real_sub
                            (sum (1..x)
                            (\k.
                                 real_mul (e k)
                                 (real_sub (f (k + 1)) (f k))))
                           (real_mul (e x) (f (x + 1))))
                          (f (x + 1)))
                         (real_of_num 0)))
                         d)
                    sequentially [13]
            proof
              let d be real;
              real_lt (real_of_num 0) d
              ==> eventually
                  (\x.
                       real_lt
                       (real_abs
                       (real_sub
                        (real_div
                         (real_sub
                          (sum (1..x)
                          (\k.
                               real_mul (e k)
                               (real_sub (f (k + 1)) (f k))))
                         (real_mul (e x) (f (x + 1))))
                        (f (x + 1)))
                       (real_of_num 0)))
                       d)
                  sequentially [14]
              proof
                assume real_lt (real_of_num 0) d [15];
                !N.
                    (!n.
                         N <= n
                         ==> real_lt (real_abs (real_sub (e n) c))
                             (real_div d (real_of_num 4)))
                    ==> (?N.
                             (!k.
                                  N <= k
                                  ==> real_lt (real_of_num 0) (f k)) /\
                             (!k. N <= k ==> real_le (f k) (f (k + 1))) /\
                             (!k.
                                  N <= k
                                  ==> real_lt
                                      (real_abs (real_sub (e k) c))
                                      (real_div d (real_of_num 4)))) [16]
                proof
                  let N be num;
                  assume !n.
                             N <= n
                             ==> real_lt (real_abs (real_sub (e n) c))
                                 (real_div d (real_of_num 4)) [17];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; "g"; "e"; ""; ""; ""] (ASM_MESON_TAC
  [ARITH_RULE (parse_term "M + N <= (n:num) ==> M <= n /\\ N <= n")]),4,6,9,8,12,15,17;
                (?N.
                     !n.
                         N <= n
                         ==> real_lt (real_abs (real_sub (e n) c))
                             (real_div d (real_of_num 4)))
                ==> (?N.
                         (!k. N <= k ==> real_lt (real_of_num 0) (f k)) /\
                         (!k. N <= k ==> real_le (f k) (f (k + 1))) /\
                         (!k.
                              N <= k
                              ==> real_lt (real_abs (real_sub (e k) c))
                                  (real_div d (real_of_num 4)))) [18]
                  by MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "N:num") STRIP_ASSUME_TAC)),4,6,9,8,12,15,16;
                (real_lt (real_of_num 0) (real_div d (real_of_num 4))
                 ==> (?N.
                          !n.
                              N <= n
                              ==> real_lt (real_abs (real_sub (e n) c))
                                  (real_div d (real_of_num 4))))
                ==> (?N.
                         (!k. N <= k ==> real_lt (real_of_num 0) (f k)) /\
                         (!k. N <= k ==> real_le (f k) (f (k + 1))) /\
                         (!k.
                              N <= k
                              ==> real_lt (real_abs (real_sub (e k) c))
                                  (real_div d (real_of_num 4)))) [19]
                  by MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""; ""] 1 (ASM_SIMP_TAC [REAL_LT_DIV; REAL_OF_NUM_LT; ARITH]),4,6,9,8,12,15,18;
                (!e'.
                     real_lt (real_of_num 0) e'
                     ==> (?N.
                              !n.
                                  N <= n
                                  ==> real_lt
                                      (real_abs (real_sub (e n) c))
                                      e'))
                ==> (?N.
                         (!k. N <= k ==> real_lt (real_of_num 0) (f k)) /\
                         (!k. N <= k ==> real_le (f k) (f (k + 1))) /\
                         (!k.
                              N <= k
                              ==> real_lt (real_abs (real_sub (e k) c))
                                  (real_div d (real_of_num 4)))) [20]
                  by MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "d / &4")))),4,6,9,8,12,15,19;
                ?N.
                    (!k. N <= k ==> real_lt (real_of_num 0) (f k)) /\
                    (!k. N <= k ==> real_le (f k) (f (k + 1))) /\
                    (!k.
                         N <= k
                         ==> real_lt (real_abs (real_sub (e k) c))
                             (real_div d (real_of_num 4))) [21]
                  by MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""; ""] 1 (USE_THEN "e" ((o) MP_TAC (GEN_REWRITE_RULE I [REALLIM_SEQUENTIALLY]))),4,6,9,8,12,15,20;
                !N.
                    (!k.
                         N <= k
                         ==> real_lt (real_abs (real_sub (e k) c))
                             (real_div d (real_of_num 4)))
                    ==> (!k. N <= k ==> real_le (f k) (f (k + 1)))
                    ==> (!k. N <= k ==> real_lt (real_of_num 0) (f k))
                    ==> eventually
                        (\x.
                             real_lt
                             (real_abs
                             (real_sub
                              (real_div
                               (real_sub
                                (sum (1..x)
                                (\k.
                                     real_mul (e k)
                                     (real_sub (f (k + 1)) (f k))))
                               (real_mul (e x) (f (x + 1))))
                              (f (x + 1)))
                             (real_of_num 0)))
                             d)
                        sequentially [22]
                proof
                  let N be num;
                  assume !k.
                             N <= k
                             ==> real_lt (real_abs (real_sub (e k) c))
                                 (real_div d (real_of_num 4)) [23];
                  assume !k. N <= k ==> real_le (f k) (f (k + 1)) [24];
                  assume !k. N <= k ==> real_lt (real_of_num 0) (f k) [25];
                  !n.
                      N + 1 <= n
                      ==> real_le
                          (real_abs
                          (real_add
                           (real_sub
                            (sum (N + 1..n)
                            (\k.
                                 real_mul (e k)
                                 (real_sub (f (k + 1)) (f k))))
                           (real_mul (e n) (f (n + 1))))
                          (real_mul c (f (N + 1)))))
                          (real_mul (real_div d (real_of_num 2))
                          (f (n + 1))) [26]
                  proof
                    let n be num;
                    assume N + 1 <= n [27];
                    !x.
                        x <= n
                        ==> N + 1 <= x
                        ==> real_le
                            (real_abs
                            (real_mul (real_sub (e x) c)
                            (real_sub (f (x + 1)) (f x))))
                            (real_mul (real_div d (real_of_num 4))
                            (real_sub (f (x + 1)) (f x))) [28]
                    proof
                      let x be num;
                      assume x <= n [29];
                      assume N + 1 <= x [30];
                      real_le (real_abs (real_sub (e x) c))
                      (real_div d (real_of_num 4)) /\
                      real_le (f x) (f (x + 1)) [31]
                        by MIZ3_HOL_CONTEXT [""; ""; "g"; "e"; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [REAL_LT_IMP_LE; ARITH_RULE (parse_term "N + 1 <= n ==> N <= n")]),4,6,9,8,12,15,25,24,23,27,30,29;
                      real_le (real_abs (real_sub (e x) c))
                      (real_div d (real_of_num 4)) /\
                      real_le (real_of_num 0)
                      (real_sub (f (x + 1)) (f x)) [32]
                        by MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_SUB_LE]),4,6,9,8,12,15,25,24,23,27,30,29,31;
                      real_le
                      (real_mul (real_abs (real_sub (e x) c))
                      (real_sub (f (x + 1)) (f x)))
                      (real_mul (real_div d (real_of_num 4))
                      (real_sub (f (x + 1)) (f x))) [33]
                        by MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_RMUL),4,6,9,8,12,15,25,24,23,27,30,29,32;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [REAL_ABS_MUL;
  ARITH_RULE (parse_term "N + 1 <= n ==> N <= n");
  REAL_ARITH (parse_term "a <= b ==> abs(b - a) = b - a")]),4,6,9,8,12,15,25,24,23,27,30,29,33;
                    !x.
                        N + 1 <= x /\ x <= n
                        ==> real_le
                            (real_abs
                            (real_mul (real_sub (e x) c)
                            (real_sub (f (x + 1)) (f x))))
                            (real_mul (real_div d (real_of_num 4))
                            (real_sub (f (x + 1)) (f x))) [34]
                      by MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),4,6,9,8,12,15,25,24,23,27,28;
                    real_le (real_of_num 0) d /\
                    real_le (real_of_num 0) (f (n + 1)) [35]
                      by MIZ3_HOL_CONTEXT [""; ""; "g"; "e"; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [REAL_LE_MUL;
  REAL_LT_DIV;
  REAL_LT_IMP_LE;
  REAL_OF_NUM_LT;
  ARITH;
  LE_ADD;
  ARITH_RULE (parse_term "N + 1 <= n ==> N <= n + 1")]),4,6,9,8,12,15,25,24,23,27;
                    real_le (real_of_num 0) (real_mul d (f (n + 1))) [36]
                      by MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""; ""; ""; ""; ""; ""] 1 (TRY (MATCH_MP_TAC REAL_LE_MUL)),4,6,9,8,12,15,25,24,23,27,35;
                    real_le (real_of_num 0)
                    (real_div d (real_of_num 4)) /\
                    real_le (real_of_num 0) (f (N + 1)) [37]
                      by MIZ3_HOL_CONTEXT [""; ""; "g"; "e"; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [REAL_LE_MUL;
  REAL_LT_DIV;
  REAL_LT_IMP_LE;
  REAL_OF_NUM_LT;
  ARITH;
  LE_ADD;
  ARITH_RULE (parse_term "N + 1 <= n ==> N <= n + 1")]),4,6,9,8,12,15,25,24,23,27;
                    real_le (real_of_num 0)
                    (real_mul (real_div d (real_of_num 4)) (f (N + 1))) [38]
                      by MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""; ""; ""; ""; ""; ""] 1 (TRY (MATCH_MP_TAC REAL_LE_MUL)),4,6,9,8,12,15,25,24,23,27,37;
                    real_le (real_abs (real_sub (e n) c))
                    (real_div d (real_of_num 4)) /\
                    real_le (real_of_num 0) (f (n + 1)) [39]
                      by MIZ3_HOL_CONTEXT [""; ""; "g"; "e"; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [REAL_LT_IMP_LE;
  ARITH_RULE (parse_term "N + 1 <= n ==> N <= n");
  ARITH_RULE (parse_term "N + 1 <= n ==> N <= n + 1")]),4,6,9,8,12,15,25,24,23,27;
                    real_le (real_abs (real_sub (e n) c))
                    (real_div d (real_of_num 4)) /\
                    real_le (real_abs (f (n + 1))) (f (n + 1)) [40]
                      by MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "abs x <= x <=> &0 <= x")]),4,6,9,8,12,15,25,24,23,27,39;
                    real_le (real_of_num 0)
                    (real_abs (real_sub (e n) c)) /\
                    real_le (real_abs (real_sub (e n) c))
                    (real_div d (real_of_num 4)) /\
                    real_le (real_of_num 0) (real_abs (f (n + 1))) /\
                    real_le (real_abs (f (n + 1))) (f (n + 1)) [41]
                      by MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_POS]),4,6,9,8,12,15,25,24,23,27,40;
                    real_le
                    (real_mul (real_abs (real_sub (e n) c))
                    (real_abs (f (n + 1))))
                    (real_mul (real_div d (real_of_num 4)) (f (n + 1))) [42]
                      by MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL2),4,6,9,8,12,15,25,24,23,27,41;
                    real_le (real_of_num 0) (real_mul d (f (n + 1))) /\
                    real_le (real_of_num 0)
                    (real_mul (real_div d (real_of_num 4)) (f (N + 1))) /\
                    real_le
                    (real_mul (real_abs (real_sub (e n) c))
                    (real_abs (f (n + 1))))
                    (real_mul (real_div d (real_of_num 4)) (f (n + 1))) [43]
                      by MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),4,6,9,8,12,15,25,24,23,27,36,38,42;
                    real_le (real_of_num 0) (real_mul d (f (n + 1))) /\
                    real_le (real_of_num 0)
                    (real_mul (real_div d (real_of_num 4)) (f (N + 1))) /\
                    real_le
                    (real_abs
                    (real_sub (real_mul (e n) (f (n + 1)))
                    (real_mul c (f (n + 1)))))
                    (real_mul (real_div d (real_of_num 4)) (f (n + 1))) [44]
                      by MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_MUL; GSYM REAL_SUB_RDISTRIB]),4,6,9,8,12,15,25,24,23,27,43;
                    real_le
                    (real_abs
                    (real_sub
                     (sum (N + 1..n)
                     (\k. real_mul (e k) (real_sub (f (k + 1)) (f k))))
                    (real_sub (real_mul c (f (n + 1)))
                    (real_mul c (f (N + 1))))))
                    (real_sub
                     (real_mul (real_div d (real_of_num 4))
                     (f (n + 1)))
                    (real_mul (real_div d (real_of_num 4)) (f (N + 1))))
                    ==> real_le
                        (real_abs
                        (real_add
                         (real_sub
                          (sum (N + 1..n)
                          (\k.
                               real_mul (e k)
                               (real_sub (f (k + 1)) (f k))))
                         (real_mul (e n) (f (n + 1))))
                        (real_mul c (f (N + 1)))))
                        (real_mul (real_div d (real_of_num 2))
                        (f (n + 1))) [45]
                      by MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term
        "&0 <= d * f1 /\\ &0 <= dd /\\ abs(en - cn) <= d / &4 * f1\n      ==> abs(s - (cn - cN)) <= d / &4 * f1 - dd\n          ==> abs(s - en + cN) <= d / &2 * f1"))),4,6,9,8,12,15,25,24,23,27,44;
                    real_le
                    (real_abs
                    (real_sub
                     (sum (N + 1..n)
                     (\k. real_mul (e k) (real_sub (f (k + 1)) (f k))))
                    (if N + 1 <= n
                     then real_sub
                          (real_sub (real_mul c (f (n + 1)))
                          (real_mul c (f (N + 1))))
                          (sum (N + 1..n)
                          (\k. real_mul (f (k + 1)) (real_sub c c)))
                     else (real_of_num 0))))
                    (if N + 1 <= n
                     then real_sub
                          (real_sub
                           (real_mul (real_div d (real_of_num 4))
                           (f (n + 1)))
                          (real_mul (real_div d (real_of_num 4))
                          (f (N + 1))))
                          (sum (N + 1..n)
                          (\k.
                               real_mul (f (k + 1))
                               (real_sub (real_div d (real_of_num 4))
                               (real_div d (real_of_num 4)))))
                     else (real_of_num 0))
                    ==> real_le
                        (real_abs
                        (real_add
                         (real_sub
                          (sum (N + 1..n)
                          (\k.
                               real_mul (e k)
                               (real_sub (f (k + 1)) (f k))))
                         (real_mul (e n) (f (n + 1))))
                        (real_mul c (f (N + 1)))))
                        (real_mul (real_div d (real_of_num 2))
                        (f (n + 1))) [46]
                      by MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_SUB_RZERO; REAL_SUB_REFL; REAL_MUL_RZERO; SUM_0]),4,6,9,8,12,15,25,24,23,27,45;
                    real_le
                    (real_abs
                    (real_sub
                     (sum (N + 1..n)
                     (\k. real_mul (e k) (real_sub (f (k + 1)) (f k))))
                    (sum (N + 1..n)
                    (\k. real_mul c (real_sub (f (k + 1)) (f k))))))
                    (if N + 1 <= n
                     then real_sub
                          (real_sub
                           (real_mul (real_div d (real_of_num 4))
                           (f (n + 1)))
                          (real_mul (real_div d (real_of_num 4))
                          (f (N + 1))))
                          (sum (N + 1..n)
                          (\k.
                               real_mul (f (k + 1))
                               (real_sub (real_div d (real_of_num 4))
                               (real_div d (real_of_num 4)))))
                     else (real_of_num 0))
                    ==> real_le
                        (real_abs
                        (real_add
                         (real_sub
                          (sum (N + 1..n)
                          (\k.
                               real_mul (e k)
                               (real_sub (f (k + 1)) (f k))))
                         (real_mul (e n) (f (n + 1))))
                        (real_mul c (f (N + 1)))))
                        (real_mul (real_div d (real_of_num 2))
                        (f (n + 1))) [47] by MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) ((o) ((o) LAND_CONV LAND_CONV) RAND_CONV) RAND_CONV)
  [SUM_PARTIAL_SUC]),4,6,9,8,12,15,25,24,23,27,46;
                    real_le
                    (real_abs
                    (real_sub
                     (sum (N + 1..n)
                     (\k. real_mul (e k) (real_sub (f (k + 1)) (f k))))
                    (sum (N + 1..n)
                    (\k. real_mul c (real_sub (f (k + 1)) (f k))))))
                    (sum (N + 1..n)
                    (\k.
                         real_mul (real_div d (real_of_num 4))
                         (real_sub (f (k + 1)) (f k))))
                    ==> real_le
                        (real_abs
                        (real_add
                         (real_sub
                          (sum (N + 1..n)
                          (\k.
                               real_mul (e k)
                               (real_sub (f (k + 1)) (f k))))
                         (real_mul (e n) (f (n + 1))))
                        (real_mul c (f (N + 1)))))
                        (real_mul (real_div d (real_of_num 2))
                        (f (n + 1))) [48]
                      by MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [SUM_PARTIAL_SUC]),4,6,9,8,12,15,25,24,23,27,47;
                    real_le
                    (real_abs
                    (sum (N + 1..n)
                    (\k.
                         real_sub
                         (real_mul (e k) (real_sub (f (k + 1)) (f k)))
                         (real_mul c (real_sub (f (k + 1)) (f k))))))
                    (sum (N + 1..n)
                    (\k.
                         real_mul (real_div d (real_of_num 4))
                         (real_sub (f (k + 1)) (f k))))
                    ==> real_le
                        (real_abs
                        (real_add
                         (real_sub
                          (sum (N + 1..n)
                          (\k.
                               real_mul (e k)
                               (real_sub (f (k + 1)) (f k))))
                         (real_mul (e n) (f (n + 1))))
                        (real_mul c (f (N + 1)))))
                        (real_mul (real_div d (real_of_num 2))
                        (f (n + 1))) [49]
                      by MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUM_SUB_NUMSEG]),4,6,9,8,12,15,25,24,23,27,48;
                    real_le
                    (real_abs
                    (sum (N + 1..n)
                    (\k.
                         real_mul (real_sub (e k) c)
                         (real_sub (f (k + 1)) (f k)))))
                    (sum (N + 1..n)
                    (\k.
                         real_mul (real_div d (real_of_num 4))
                         (real_sub (f (k + 1)) (f k))))
                    ==> real_le
                        (real_abs
                        (real_add
                         (real_sub
                          (sum (N + 1..n)
                          (\k.
                               real_mul (e k)
                               (real_sub (f (k + 1)) (f k))))
                         (real_mul (e n) (f (n + 1))))
                        (real_mul c (f (N + 1)))))
                        (real_mul (real_div d (real_of_num 2))
                        (f (n + 1))) [50]
                      by MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [REAL_SUB_RDISTRIB]),4,6,9,8,12,15,25,24,23,27,49;
                    ((!x.
                          N + 1 <= x /\ x <= n
                          ==> real_le
                              (real_abs
                              (real_mul (real_sub (e x) c)
                              (real_sub (f (x + 1)) (f x))))
                              (real_mul (real_div d (real_of_num 4))
                              (real_sub (f (x + 1)) (f x))))
                     ==> real_le
                         (real_abs
                         (sum (N + 1..n)
                         (\k.
                              real_mul (real_sub (e k) c)
                              (real_sub (f (k + 1)) (f k)))))
                         (sum (N + 1..n)
                         (\k.
                              real_mul (real_div d (real_of_num 4))
                              (real_sub (f (k + 1)) (f k)))))
                    ==> real_le
                        (real_abs
                        (real_add
                         (real_sub
                          (sum (N + 1..n)
                          (\k.
                               real_mul (e k)
                               (real_sub (f (k + 1)) (f k))))
                         (real_mul (e n) (f (n + 1))))
                        (real_mul c (f (N + 1)))))
                        (real_mul (real_div d (real_of_num 2))
                        (f (n + 1))) [51]
                      by MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,6,9,8,12,15,25,24,23,27,34,50;
                    (FINITE (N + 1..n) /\
                     (!x.
                          x IN N + 1..n
                          ==> real_le
                              (real_abs
                              ((\k.
                                    real_mul (real_sub (e k) c)
                                    (real_sub (f (k + 1)) (f k)))
                              x))
                              ((\k.
                                    real_mul
                                    (real_div d (real_of_num 4))
                                    (real_sub (f (k + 1)) (f k)))
                              x))
                     ==> real_le
                         (real_abs
                         (sum (N + 1..n)
                         (\k.
                              real_mul (real_sub (e k) c)
                              (real_sub (f (k + 1)) (f k)))))
                         (sum (N + 1..n)
                         (\k.
                              real_mul (real_div d (real_of_num 4))
                              (real_sub (f (k + 1)) (f k)))))
                    ==> real_le
                        (real_abs
                        (real_add
                         (real_sub
                          (sum (N + 1..n)
                          (\k.
                               real_mul (e k)
                               (real_sub (f (k + 1)) (f k))))
                         (real_mul (e n) (f (n + 1))))
                        (real_mul c (f (N + 1)))))
                        (real_mul (real_div d (real_of_num 2))
                        (f (n + 1))) [52]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_NUMSEG; FINITE_NUMSEG])),4,6,9,8,12,15,25,24,23,27,51;
                  qed by MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "\\k. (e k - c:real) * (f (k + 1) - f k)";
     parse_term "\\k. d / &4 * (f (k + 1) - f k)";
     parse_term "(N+1)..n"] SUM_ABS_LE)),4,6,9,8,12,15,25,24,23,27,52;
                  (!n.
                       N + 1 <= n
                       ==> real_le
                           (real_abs
                           (real_add
                            (real_sub
                             (sum (N + 1..n)
                             (\k.
                                  real_mul (e k)
                                  (real_sub (f (k + 1)) (f k))))
                            (real_mul (e n) (f (n + 1))))
                           (real_mul c (f (N + 1)))))
                           (real_mul (real_div d (real_of_num 2))
                           (f (n + 1))))
                  ==> eventually
                      (\x.
                           real_lt
                           (real_abs
                           (real_sub
                            (real_div
                             (real_sub
                              (sum (1..x)
                              (\k.
                                   real_mul (e k)
                                   (real_sub (f (k + 1)) (f k))))
                             (real_mul (e x) (f (x + 1))))
                            (f (x + 1)))
                           (real_of_num 0)))
                           d)
                      sequentially [53]
                  proof
                    assume !n.
                               N + 1 <= n
                               ==> real_le
                                   (real_abs
                                   (real_add
                                    (real_sub
                                     (sum (N + 1..n)
                                     (\k.
                                          real_mul (e k)
                                          (real_sub (f (k + 1)) (f k))))
                                    (real_mul (e n) (f (n + 1))))
                                   (real_mul c (f (N + 1)))))
                                   (real_mul
                                    (real_div d (real_of_num 2))
                                   (f (n + 1))) [54];
                    !n.
                        N + 1 <= n
                        ==> real_lt
                            (real_abs
                            (real_mul
                             (real_sub
                              (sum (1..N)
                              (\k.
                                   real_mul (e k)
                                   (real_sub (f (k + 1)) (f k))))
                             (real_mul c (f (N + 1))))
                            (real_inv (f (n + 1)))))
                            (real_div d (real_of_num 2))
                        ==> real_lt
                            (real_abs
                            (real_div
                             (real_sub
                              (sum (1..n)
                              (\k.
                                   real_mul (e k)
                                   (real_sub (f (k + 1)) (f k))))
                             (real_mul (e n) (f (n + 1))))
                            (f (n + 1))))
                            d [55]
                    proof
                      let n be num;
                      N + 1 <= n
                      ==> real_lt
                          (real_abs
                          (real_mul
                           (real_sub
                            (sum (1..N)
                            (\k.
                                 real_mul (e k)
                                 (real_sub (f (k + 1)) (f k))))
                           (real_mul c (f (N + 1))))
                          (real_inv (f (n + 1)))))
                          (real_div d (real_of_num 2))
                      ==> real_lt
                          (real_abs
                          (real_div
                           (real_sub
                            (sum (1..n)
                            (\k.
                                 real_mul (e k)
                                 (real_sub (f (k + 1)) (f k))))
                           (real_mul (e n) (f (n + 1))))
                          (f (n + 1))))
                          d [56]
                      proof
                        assume N + 1 <= n [57];
                        1 <= N + 1 /\ N <= n [58]
                          by MIZ3_HOL_CONTEXT [""; ""; "g"; "e"; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),4,6,9,8,12,15,25,24,23,57;
                        real_le
                        (real_abs
                        (real_add
                         (real_sub
                          (sum (N + 1..n)
                          (\k.
                               real_mul (e k)
                               (real_sub (f (k + 1)) (f k))))
                         (real_mul (e n) (f (n + 1))))
                        (real_mul c (f (N + 1)))))
                        (real_mul (real_div d (real_of_num 2))
                        (f (n + 1)))
                        ==> real_lt
                            (real_abs
                            (real_sub
                             (sum (1..N)
                             (\k.
                                  real_mul (e k)
                                  (real_sub (f (k + 1)) (f k))))
                            (real_mul c (f (N + 1)))))
                            (real_mul (real_div d (real_of_num 2))
                            (f (n + 1)))
                        ==> real_lt
                            (real_abs
                            (real_sub
                             (real_add
                              (sum (1..N)
                              (\k.
                                   real_mul (e k)
                                   (real_sub (f (k + 1)) (f k))))
                             (sum (N + 1..n)
                             (\k.
                                  real_mul (e k)
                                  (real_sub (f (k + 1)) (f k)))))
                            (real_mul (e n) (f (n + 1)))))
                            (real_mul d (f (n + 1))) [59]
                          by MIZ3_HOL_CONTEXT [""; ""; "g"; "e"; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),4,6,9,8,12,15,25,24,23,57;
                        1 <= N + 1 /\ N <= n
                        ==> real_le
                            (real_abs
                            (real_add
                             (real_sub
                              (sum (N + 1..n)
                              (\k.
                                   real_mul (e k)
                                   (real_sub (f (k + 1)) (f k))))
                             (real_mul (e n) (f (n + 1))))
                            (real_mul c (f (N + 1)))))
                            (real_mul (real_div d (real_of_num 2))
                            (f (n + 1)))
                        ==> real_lt
                            (real_abs
                            (real_sub
                             (sum (1..N)
                             (\k.
                                  real_mul (e k)
                                  (real_sub (f (k + 1)) (f k))))
                            (real_mul c (f (N + 1)))))
                            (real_mul (real_div d (real_of_num 2))
                            (f (n + 1)))
                        ==> real_lt
                            (real_abs
                            (real_sub
                             (sum (1..n)
                             (\k.
                                  real_mul (e k)
                                  (real_sub (f (k + 1)) (f k))))
                            (real_mul (e n) (f (n + 1)))))
                            (real_mul d (f (n + 1))) [60]
                          by MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> REWRITE_TAC [GSYM (MATCH_MP SUM_COMBINE_R th)])),4,6,9,8,12,15,25,24,23,57,59;
                        real_le
                        (real_abs
                        (real_add
                         (real_sub
                          (sum (N + 1..n)
                          (\k.
                               real_mul (e k)
                               (real_sub (f (k + 1)) (f k))))
                         (real_mul (e n) (f (n + 1))))
                        (real_mul c (f (N + 1)))))
                        (real_mul (real_div d (real_of_num 2))
                        (f (n + 1)))
                        ==> real_lt
                            (real_abs
                            (real_sub
                             (sum (1..N)
                             (\k.
                                  real_mul (e k)
                                  (real_sub (f (k + 1)) (f k))))
                            (real_mul c (f (N + 1)))))
                            (real_mul (real_div d (real_of_num 2))
                            (f (n + 1)))
                        ==> real_lt
                            (real_abs
                            (real_sub
                             (sum (1..n)
                             (\k.
                                  real_mul (e k)
                                  (real_sub (f (k + 1)) (f k))))
                            (real_mul (e n) (f (n + 1)))))
                            (real_mul d (f (n + 1))) [61]
                          by MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "1 <= N + 1 /\\ N <= n") MP_TAC),4,6,9,8,12,15,25,24,23,57,58,60;
                        real_le
                        (real_abs
                        (real_add
                         (real_sub
                          (sum (N + 1..n)
                          (\k.
                               real_mul (e k)
                               (real_sub (f (k + 1)) (f k))))
                         (real_mul (e n) (f (n + 1))))
                        (real_mul c (f (N + 1)))))
                        (real_mul (real_div d (real_of_num 2))
                        (f (n + 1)))
                        ==> real_lt
                            (real_mul
                             (real_abs
                             (real_sub
                              (sum (1..N)
                              (\k.
                                   real_mul (e k)
                                   (real_sub (f (k + 1)) (f k))))
                             (real_mul c (f (N + 1)))))
                            (real_inv (real_abs (f (n + 1)))))
                            (real_div d (real_of_num 2))
                        ==> real_lt
                            (real_div
                             (real_abs
                             (real_sub
                              (sum (1..n)
                              (\k.
                                   real_mul (e k)
                                   (real_sub (f (k + 1)) (f k))))
                             (real_mul (e n) (f (n + 1)))))
                            (real_abs (f (n + 1))))
                            d [62] by MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [GSYM real_div;
  REAL_ARITH (parse_term "&0 < x ==> abs x = x");
  ARITH_RULE (parse_term "N + 1 <= n ==> N <= n + 1");
  REAL_LT_LDIV_EQ]),4,6,9,8,12,15,25,24,23,57,61;
                        real_le
                        (real_abs
                        (real_add
                         (real_sub
                          (sum (N + 1..n)
                          (\k.
                               real_mul (e k)
                               (real_sub (f (k + 1)) (f k))))
                         (real_mul (e n) (f (n + 1))))
                        (real_mul c (f (N + 1)))))
                        (real_mul (real_div d (real_of_num 2))
                        (f (n + 1)))
                        ==> real_lt
                            (real_abs
                            (real_mul
                             (real_sub
                              (sum (1..N)
                              (\k.
                                   real_mul (e k)
                                   (real_sub (f (k + 1)) (f k))))
                             (real_mul c (f (N + 1))))
                            (real_inv (f (n + 1)))))
                            (real_div d (real_of_num 2))
                        ==> real_lt
                            (real_abs
                            (real_div
                             (real_sub
                              (sum (1..n)
                              (\k.
                                   real_mul (e k)
                                   (real_sub (f (k + 1)) (f k))))
                             (real_mul (e n) (f (n + 1))))
                            (f (n + 1))))
                            d [63]
                          by MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_MUL; REAL_ABS_DIV; REAL_ABS_INV]),4,6,9,8,12,15,25,24,23,57,62;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (C MATCH_MP (ASSUME (parse_term "N + 1 <= n"))))),4,6,9,8,12,15,25,24,23,54,57,63;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),4,6,9,8,12,15,25,24,23,54,56;
                    ?N'.
                        !n.
                            N' <= n
                            ==> real_lt
                                (real_abs
                                (real_mul
                                 (real_sub
                                  (sum (1..N)
                                  (\k.
                                       real_mul (e k)
                                       (real_sub (f (k + 1)) (f k))))
                                 (real_mul c (f (N + 1))))
                                (real_inv (f (n + 1)))))
                                (real_div d (real_of_num 2))
                            ==> real_lt
                                (real_abs
                                (real_div
                                 (real_sub
                                  (sum (1..n)
                                  (\k.
                                       real_mul (e k)
                                       (real_sub (f (k + 1)) (f k))))
                                 (real_mul (e n) (f (n + 1))))
                                (f (n + 1))))
                                d [64]
                      by MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "N + 1")),4,6,9,8,12,15,25,24,23,54,55;
                    eventually
                    (\x.
                         (\x.
                              real_lt
                              (real_abs
                              (real_mul
                               (real_sub
                                (sum (1..N)
                                (\k.
                                     real_mul (e k)
                                     (real_sub (f (k + 1)) (f k))))
                               (real_mul c (f (N + 1))))
                              (real_inv (f (x + 1)))))
                              (real_div d (real_of_num 2)))
                         x
                         ==> (\x.
                                  real_lt
                                  (real_abs
                                  (real_div
                                   (real_sub
                                    (sum (1..x)
                                    (\k.
                                         real_mul (e k)
                                         (real_sub (f (k + 1)) (f k))))
                                   (real_mul (e x) (f (x + 1))))
                                  (f (x + 1))))
                                  d)
                             x)
                    sequentially [65]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EVENTUALLY_SEQUENTIALLY])),4,6,9,8,12,15,25,24,23,54,64;
                    eventually
                    (\x.
                         real_lt
                         (real_abs
                         (real_mul
                          (real_sub
                           (sum (1..N)
                           (\k.
                                real_mul (e k)
                                (real_sub (f (k + 1)) (f k))))
                          (real_mul c (f (N + 1))))
                         (real_inv (f (x + 1)))))
                         (real_div d (real_of_num 2)))
                    sequentially
                    ==> eventually
                        (\x.
                             real_lt
                             (real_abs
                             (real_div
                              (real_sub
                               (sum (1..x)
                               (\k.
                                    real_mul (e k)
                                    (real_sub (f (k + 1)) (f k))))
                              (real_mul (e x) (f (x + 1))))
                             (f (x + 1))))
                             d)
                        sequentially [66]
                      by MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] EVENTUALLY_MP)),4,6,9,8,12,15,25,24,23,54,65;
                    (real_lt (real_of_num 0)
                     (real_div d (real_of_num 2))
                     ==> eventually
                         (\x.
                              real_lt
                              (real_abs
                              (real_mul
                               (real_sub
                                (sum (1..N)
                                (\k.
                                     real_mul (e k)
                                     (real_sub (f (k + 1)) (f k))))
                               (real_mul c (f (N + 1))))
                              (real_inv (f (x + 1)))))
                              (real_div d (real_of_num 2)))
                         sequentially)
                    ==> eventually
                        (\x.
                             real_lt
                             (real_abs
                             (real_div
                              (real_sub
                               (sum (1..x)
                               (\k.
                                    real_mul (e k)
                                    (real_sub (f (k + 1)) (f k))))
                              (real_mul (e x) (f (x + 1))))
                             (f (x + 1))))
                             d)
                        sequentially [67]
                      by MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_HALF]),4,6,9,8,12,15,25,24,23,54,66;
                    (!e'.
                         real_lt (real_of_num 0) e'
                         ==> eventually
                             (\x.
                                  real_lt
                                  (real_abs
                                  (real_mul
                                   (real_sub
                                    (sum (1..N)
                                    (\k.
                                         real_mul (e k)
                                         (real_sub (f (k + 1)) (f k))))
                                   (real_mul c (f (N + 1))))
                                  (real_inv (f (x + 1)))))
                                  e')
                             sequentially)
                    ==> eventually
                        (\x.
                             real_lt
                             (real_abs
                             (real_div
                              (real_sub
                               (sum (1..x)
                               (\k.
                                    real_mul (e k)
                                    (real_sub (f (k + 1)) (f k))))
                              (real_mul (e x) (f (x + 1))))
                             (f (x + 1))))
                             d)
                        sequentially [68]
                      by MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "d / &2")))),4,6,9,8,12,15,25,24,23,54,67;
                    ((\i.
                          (\x.
                               real_mul
                               (real_sub
                                (sum (1..N)
                                (\k.
                                     real_mul (e k)
                                     (real_sub (f (k + 1)) (f k))))
                               (real_mul c (f (N + 1))))
                               ((\k. real_inv (f k)) x))
                          (i + 1)) --->
                     real_mul
                     (real_sub
                      (sum (1..N)
                      (\k. real_mul (e k) (real_sub (f (k + 1)) (f k))))
                     (real_mul c (f (N + 1))))
                     (real_of_num 0))
                    sequentially
                    ==> eventually
                        (\x.
                             real_lt
                             (real_abs
                             (real_div
                              (real_sub
                               (sum (1..x)
                               (\k.
                                    real_mul (e k)
                                    (real_sub (f (k + 1)) (f k))))
                              (real_mul (e x) (f (x + 1))))
                             (f (x + 1))))
                             d)
                        sequentially [69]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_RZERO; tendsto_real; REAL_SUB_RZERO])),4,6,9,8,12,15,25,24,23,54,68;
                    ((\x.
                          real_mul
                          (real_sub
                           (sum (1..N)
                           (\k.
                                real_mul (e k)
                                (real_sub (f (k + 1)) (f k))))
                          (real_mul c (f (N + 1))))
                          ((\k. real_inv (f k)) x)) --->
                     real_mul
                     (real_sub
                      (sum (1..N)
                      (\k. real_mul (e k) (real_sub (f (k + 1)) (f k))))
                     (real_mul c (f (N + 1))))
                     (real_of_num 0))
                    sequentially
                    ==> eventually
                        (\x.
                             real_lt
                             (real_abs
                             (real_div
                              (real_sub
                               (sum (1..x)
                               (\k.
                                    real_mul (e k)
                                    (real_sub (f (k + 1)) (f k))))
                              (real_mul (e x) (f (x + 1))))
                             (f (x + 1))))
                             d)
                        sequentially [70]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (SPEC (parse_term "1"))) (MATCH_MP REAL_SEQ_OFFSET)))),4,6,9,8,12,15,25,24,23,54,69;
                    (!c.
                         ((\x. real_mul c ((\k. real_inv (f k)) x)) --->
                          real_mul c (real_of_num 0))
                         sequentially)
                    ==> eventually
                        (\x.
                             real_lt
                             (real_abs
                             (real_div
                              (real_sub
                               (sum (1..x)
                               (\k.
                                    real_mul (e k)
                                    (real_sub (f (k + 1)) (f k))))
                              (real_mul (e x) (f (x + 1))))
                             (f (x + 1))))
                             d)
                        sequentially [71]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (SPEC
        (parse_term "sum(1..N) (\\k. e k * (f (k + 1) - f k)) - c * f(N + 1)"))))),4,6,9,8,12,15,25,24,23,54,70;
                    eventually
                    (\x.
                         real_lt
                         (real_abs
                         (real_div
                          (real_sub
                           (sum (1..x)
                           (\k.
                                real_mul (e k)
                                (real_sub (f (k + 1)) (f k))))
                          (real_mul (e x) (f (x + 1))))
                         (f (x + 1))))
                         d)
                    sequentially [72]
                      by MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""; ""; ""; ""; ""; ""] 1 (USE_THEN "g" ((o) MP_TAC (MATCH_MP REALLIM_LMUL))),4,6,9,8,12,15,25,24,23,54,71;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_SUB_RZERO]),4,6,9,8,12,15,25,24,23,54,72;
                qed by MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!n. N + 1 <= n\n        ==> abs((sum((N+1)..n) (\\k. e k * (f (k + 1) - f k)) -\n                 e(n) * f(n + 1)) +\n                c * f(N + 1))\n            <= d / &2 * f(n + 1)")
  MP_TAC),4,6,9,8,12,15,25,24,23,26,53;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?N. (!k. N <= k ==> &0 < f k) /\\\n                    (!k. N <= k ==> f(k) <= f(k + 1)) /\\\n                    (!k. N <= k ==> abs(e k - c) < d / &4)")
  (X_CHOOSE_THEN (parse_term "N:num") STRIP_ASSUME_TAC)),4,6,9,8,12,15,21,22;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""] 1 (DISCH_TAC),4,6,9,8,12,14;
            !e'.
                real_lt (real_of_num 0) e'
                ==> eventually
                    (\x.
                         real_lt
                         (real_abs
                         (real_sub
                          (real_div
                           (real_sub
                            (sum (1..x)
                            (\k.
                                 real_mul (e k)
                                 (real_sub (f (k + 1)) (f k))))
                           (real_mul (e x) (f (x + 1))))
                          (f (x + 1)))
                         (real_of_num 0)))
                         e')
                    sequentially [73]
              by MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""] 1 (X_GEN_TAC (parse_term "d:real")),4,6,9,8,12,13;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; "g"; "e"; ""] 1 (SIMP_TAC [tendsto_real]),4,6,9,8,12,73;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; "g"; "e"] 2 (SUBGOAL_THEN (parse_term "!k:num. M <= k ==> &0 <= f k") ASSUME_TAC),4,6,9,8,10,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 (LABEL_TAC "g") (LABEL_TAC "e"))),4,6,7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),4,5;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let SUM_PARTIAL_LIMIT_ALT = Miz3_inline.prove
 (`!f e b c M.
        (!k. M <= k ==> &0 < f k) /\
        (!k. M <= k ==> f(k) <= f(k + 1)) /\
        ((\k. inv(f k)) ---> &0) sequentially /\
        ((\n. f(n + 1) / f n) ---> b) sequentially /\
        (e ---> c) sequentially
        ==> ((\n. (sum(1..n) (\k. e(k) * (f(k + 1) - f(k))) - e(n) * f(n + 1)) /
                  f(n)) ---> &0) sequentially`,
  ("@binding:100/pnt.ml:3686:4:SUM_PARTIAL_LIMIT_ALT:0", {miz|!f e b c M. ((forall k. M <= k ==> &0 < f k) /\
(forall k. M <= k ==> f k <= f (k + 1)) /\
((\k. inv (f k)) ---> &0) sequentially /\
((\n. f (n + 1) / f n) ---> b) sequentially /\
(e ---> c) sequentially
==> ((\n.
          (sum (1..n) (\k. e k * (f (k + 1) - f k)) - e n * f (n + 1)) /
          f n) --->
     &0)
    sequentially)
proof
  let f e be num->real;
  let b c be real;
  let M be num;
  assume (forall k. M <= k ==> &0 < f k) /\
  (forall k. M <= k ==> f k <= f (k + 1)) /\
  ((\k. inv (f k)) ---> &0) sequentially /\
  ((\n. f (n + 1) / f n) ---> b) sequentially /\
  (e ---> c) sequentially [hyp];
  exists f'.
      eventually
      (\x.
           f' x =
           (\n.
                (sum (1..n) (\k. e k * (f (k + 1) - f k)) -
                 e n * f (n + 1)) /
                f n)
           x)
      sequentially /\
      (f' ---> &0) sequentially [sufficient]
  proof
    take \n.
        (sum (1..n) (\k. e k * (f (k + 1) - f k)) - e n * f (n + 1)) /
        f (n + 1) *
        f (n + 1) / f n;
    eventually
    (\x.
         (sum (1..x) (\k. e k * (f (k + 1) - f k)) - e x * f (x + 1)) /
         f (x + 1) *
         f (x + 1) / f x =
         (sum (1..x) (\k. e k * (f (k + 1) - f k)) - e x * f (x + 1)) / f x)
    sequentially /\
    ((\n.
          (sum (1..n) (\k. e k * (f (k + 1) - f k)) - e n * f (n + 1)) /
          f (n + 1) *
          f (n + 1) / f n) --->
     &0)
    sequentially [sufficient2]
    proof
      thus eventually
      (\x.
           (sum (1..x) (\k. e k * (f (k + 1) - f k)) - e x * f (x + 1)) /
           f (x + 1) *
           f (x + 1) / f x =
           (sum (1..x) (\k. e k * (f (k + 1) - f k)) - e x * f (x + 1)) / f x)
      sequentially
      proof
        exists N.
            forall n.
                N <= n
                ==> (sum (1..n) (\k. e k * (f (k + 1) - f k)) -
                     e n * f (n + 1)) /
                    f (n + 1) *
                    f (n + 1) / f n =
                    (sum (1..n) (\k. e k * (f (k + 1) - f k)) -
                     e n * f (n + 1)) /
                    f n [sufficient7]
        proof
          take M;
          let n be num;
          assume M <= n [hyp2];
        qed by ASM_SIMP_TAC
          [REAL_FIELD `&0 < a /\ &0 < b ==> x / b * b / a = x / a`;
          ARITH_RULE `M <= n ==> M <= n + 1`], hyp, hyp2;
      qed by REWRITE_TAC [EVENTUALLY_SEQUENTIALLY], sufficient7;
      thus ((\n.
            (sum (1..n) (\k. e k * (f (k + 1) - f k)) - e n * f (n + 1)) /
            f (n + 1) *
            f (n + 1) / f n) --->
       &0)
      sequentially
      proof
        exists c M.
            (forall k. M <= k ==> &0 < f k) /\
            (forall k. M <= k ==> f k <= f (k + 1)) /\
            ((\k. inv (f k)) ---> &0) sequentially /\
            (e ---> c) sequentially [sufficient6] by ASM_MESON_TAC [], hyp;
        ((\n.
              (sum (1..n) (\k. e k * (f (k + 1) - f k)) - e n * f (n + 1)) /
              f (n + 1)) --->
         &0)
        sequentially [sufficient5] by MATCH_MP_TAC SUM_PARTIAL_LIMIT, sufficient6;
        ((\n.
              (sum (1..n) (\k. e k * (f (k + 1) - f k)) - e n * f (n + 1)) /
              f (n + 1)) --->
         &0)
        sequentially /\
        ((\n. f (n + 1) / f n) ---> b) sequentially [sufficient4] by ASM_REWRITE_TAC [], hyp, sufficient5;
        ((\n.
              (sum (1..n) (\k. e k * (f (k + 1) - f k)) - e n * f (n + 1)) /
              f (n + 1) *
              f (n + 1) / f n) --->
         &0 * b)
        sequentially [sufficient3] by MATCH_MP_TAC REALLIM_MUL, sufficient4;
      qed by SUBST1_TAC (REAL_ARITH `&0 = &0 * b`), hyp, sufficient3;
    end;
  qed by REWRITE_TAC [], sufficient2;
qed by MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY, sufficient;
|miz}));;

let REALLIM_NA_OVER_N = Miz3_inline.prove
 (`!a. ((\n. (&n + a) / &n) ---> &1) sequentially`,
  ("@binding:100/pnt.ml:3710:4:REALLIM_NA_OVER_N:0", {miz|forall a. ((\n. (&n + a) / &n) ---> &1) sequentially
proof
  let a be real;
  ((\n. &n * inv (&n)) ---> &1) sequentially /\
  ((\n. a * inv (&n)) ---> &0) sequentially [sufficient3]
  proof
    thus ((\n. &n * inv (&n)) ---> &1) sequentially
    proof
      exists f.
          eventually (\x. f x = (\n. &n * inv (&n)) x) sequentially /\
          (f ---> &1) sequentially [sufficient5]
      proof
        take \(n :num). &1;
        exists N. forall n. N <= n ==> &1 = &n * inv (&n) [sufficient7]
        proof
          take 1;
        qed by (REWRITE_TAC [GSYM REAL_OF_NUM_LE] THEN CONV_TAC REAL_FIELD);
        eventually (\x. &1 = &x * inv (&x)) sequentially [sufficient6] by REWRITE_TAC [EVENTUALLY_SEQUENTIALLY], sufficient7;
      qed by REWRITE_TAC [REALLIM_CONST], sufficient6;
    qed by MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY, sufficient5;
    thus ((\n. a * inv (&n)) ---> &0) sequentially
    proof
      ((\n. inv (&n)) ---> &0) sequentially [sufficient4] by REWRITE_TAC [REALLIM_1_OVER_N];
    qed by MATCH_MP_TAC REALLIM_NULL_LMUL, sufficient4;
  end;
  ((\n. &n * inv (&n) + a * inv (&n)) ---> &1 + &0) sequentially [sufficient2] by MATCH_MP_TAC REALLIM_ADD, sufficient3;
  ((\n. &n * inv (&n) + a * inv (&n)) ---> &1) sequentially [sufficient] by GEN_REWRITE_TAC LAND_CONV [GSYM REAL_ADD_RID], sufficient2;
qed by REWRITE_TAC [real_div; REAL_ADD_RDISTRIB], sufficient;
|miz}));;

let REALLIM_N_OVER_NA = Miz3_inline.prove
 (`!a. ((\n. &n / (&n + &1)) ---> &1) sequentially`,
  ("@binding:100/pnt.ml:3721:4:REALLIM_N_OVER_NA:0", {miz|!(a:?2028377). (((\n. &n / (&n + &1)) ---> &1) sequentially)
proof
  let a be ?2028377;
  ((\n. (&n + &1) / &n) ---> &1) sequentially /\ ~(&1 = &0) [sufficient3] by (REWRITE_TAC [REALLIM_NA_OVER_N] THEN CONV_TAC REAL_RAT_REDUCE_CONV);
  ((\n. inv ((&n + &1) / &n)) ---> inv (&1)) sequentially [sufficient2] by MATCH_MP_TAC REALLIM_INV, sufficient3;
  ((\n. inv ((&n + &1) / &n)) ---> &1) sequentially [sufficient] by GEN_REWRITE_TAC LAND_CONV [GSYM REAL_INV_1], sufficient2;
qed by ONCE_REWRITE_TAC [GSYM REAL_INV_DIV], sufficient;
|miz}));;

let REALLIM_LOG1_OVER_LOG = Miz3_inline.prove
 (`((\n. log(&n + &1) / log(&n)) ---> &1) sequentially`,
  ("@binding:100/pnt.ml:3728:4:REALLIM_LOG1_OVER_LOG:0", {miz|((\n. log (&n + &1) / log (&n)) ---> &1) sequentially
proof
  exists f.
      eventually (\x. f x = (\n. log (&n + &1) / log (&n)) x)
      sequentially /\
      (f ---> &1) sequentially [sufficient]
  proof
    take \n. &1 + log (&1 + &1 / &n) / log (&n);
    thus eventually
    (\x.
         (\n. &1 + log (&1 + &1 / &n) / log (&n)) x =
         (\n. log (&n + &1) / log (&n)) x)
    sequentially
    proof
      exists N.
          forall n.
              N <= n
              ==> &1 + log (&1 + &1 / &n) / log (&n) =
                  log (&n + &1) / log (&n) [sufficient23]
      proof
        take 2;
        forall n.
            &2 <= &n
            ==> &1 + log (&1 + &1 / &n) / log (&n) = log (&n + &1) / log (&n) [sufficient24]
        proof
          let n be num;
          assume &2 <= &n [hyp2];
          &2 <= &n ==> &n * (&1 + &1 / &n) = &n + &1 [sufficient28] by CONV_TAC REAL_FIELD;
          &n * (&1 + &1 / &n) = &n + &1 [sufficient27] by MATCH_MP_TAC, sufficient28, hyp2;
          log (&n * (&1 + &1 / &n)) = log (&n + &1) [sufficient26] by AP_TERM_TAC, sufficient27;
          log (&n) + log (&1 + &1 / &n) = log (&n + &1) [sufficient25] by ASM_SIMP_TAC
            [GSYM LOG_MUL;
            REAL_ARITH `&0 <= x ==> &0 < &1 + x`;
            REAL_LE_DIV;
            REAL_POS;
            REAL_ARITH `&2 <= x ==> &0 < x`], hyp2, sufficient26;
        qed by ASM_SIMP_TAC
          [LOG_POS_LT;
          REAL_ARITH `&2 <= x ==> &1 < x`;
          REAL_FIELD `&0 < x ==> (&1 + a / x = b / x <=> x + a = b)`], hyp2, sufficient25;
      qed by REWRITE_TAC [GSYM REAL_OF_NUM_LE], sufficient24;
    qed by REWRITE_TAC [EVENTUALLY_SEQUENTIALLY], sufficient23;
    thus ((\n. &1 + log (&1 + &1 / &n) / log (&n)) ---> &1) sequentially
    proof
      exists g.
          eventually (\x. abs ((\n. log (&1 + &1 / &n) / log (&n)) x) <= g x)
          sequentially /\
          (g ---> &0) sequentially [sufficient5]
      proof
        take \n. inv (&n);
        exists N.
            forall n.
                N <= n ==> abs (log (&1 + &1 / &n) / log (&n)) <= inv (&n) [sufficient7]
        proof
          take 16;
          let n be num;
          assume 16 <= n [hyp];
          abs (log (&1 + &1 * inv (&n))) <= inv (&n) /\
          abs (inv (log (&n))) <= &1 [sufficient11]
          proof
            thus abs (log (&1 + &1 * inv (&n))) <= inv (&n)
            proof
              &0 <= inv (&n) [sufficient22] by REWRITE_TAC [REAL_LE_INV_EQ; REAL_POS];
              log (&1 + inv (&n)) <= inv (&n) [sufficient21] by MATCH_MP_TAC LOG_LE, sufficient22;
              &0 <= log (&1 + inv (&n)) /\ log (&1 + inv (&n)) <= inv (&n) [sufficient20] by ASM_SIMP_TAC
                [LOG_POS;
                REAL_LE_INV_EQ;
                REAL_POS;
                REAL_ARITH `&0 <= x ==> &1 <= &1 + x`], hyp, sufficient21;
              abs (log (&1 + inv (&n))) <= inv (&n) [sufficient19] by MATCH_MP_TAC (REAL_ARITH `&0 <= x /\ x <= y ==> abs x <= y`), sufficient20;
            qed by REWRITE_TAC [REAL_MUL_LID], sufficient19;
            thus abs (inv (log (&n))) <= &1
            proof
              exists y. &1 <= y /\ y <= abs (log (&n)) [sufficient14]
              proof
                take &2 * log (&2);
                thus &1 <= &2 * log (&2) by (MP_TAC LOG_2_BOUNDS THEN REAL_ARITH_TAC), hyp;
                thus &2 * log (&2) <= abs (log (&n))
                proof
                  &4 <= &n [sufficient18] by (REWRITE_TAC [REAL_OF_NUM_LE] THEN ASM_ARITH_TAC), hyp;
                  &0 < &2 pow 2 /\ &2 pow 2 <= &n [sufficient17] by CONV_TAC REAL_RAT_REDUCE_CONV, hyp, sufficient18;
                  log (&2 pow 2) <= log (&n) [sufficient16] by MATCH_MP_TAC LOG_MONO_LE_IMP, sufficient17;
                  log (&2 pow 2) <= abs (log (&n)) [sufficient15] by MATCH_MP_TAC (REAL_ARITH `a <= b ==> a <= abs b`), sufficient16;
                qed by SIMP_TAC [GSYM LOG_POW; REAL_OF_NUM_LT; ARITH], hyp, sufficient15;
              end;
              &1 <= abs (log (&n)) [sufficient13] by MATCH_MP_TAC REAL_LE_TRANS, sufficient14;
              inv (abs (log (&n))) <= &1 [sufficient12] by MATCH_MP_TAC REAL_INV_LE_1, sufficient13;
            qed by REWRITE_TAC [REAL_ABS_INV], sufficient12;
          end;
          &0 <= abs (log (&1 + &1 * inv (&n))) /\
          abs (log (&1 + &1 * inv (&n))) <= inv (&n) /\
          &0 <= abs (inv (log (&n))) /\
          abs (inv (log (&n))) <= &1 [sufficient10] by REWRITE_TAC [REAL_ABS_POS], sufficient11;
          abs (log (&1 + &1 * inv (&n))) * abs (inv (log (&n))) <= inv (&n) * &1 [sufficient9] by MATCH_MP_TAC REAL_LE_MUL2, sufficient10;
          abs (log (&1 + &1 * inv (&n))) * abs (inv (log (&n))) <= inv (&n) [sufficient8] by GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID], hyp, sufficient9;
        qed by REWRITE_TAC [real_div; REAL_ABS_MUL], sufficient8;
        eventually (\x. abs (log (&1 + &1 / &x) / log (&x)) <= inv (&x))
        sequentially [sufficient6] by REWRITE_TAC [EVENTUALLY_SEQUENTIALLY], sufficient7;
      qed by REWRITE_TAC [REALLIM_1_OVER_N], sufficient6;
      ((\n. log (&1 + &1 / &n) / log (&n)) ---> &0) sequentially [sufficient4] by MATCH_MP_TAC REALLIM_NULL_COMPARISON, sufficient5;
      ((\n. &1) ---> &1) sequentially /\
      ((\n. log (&1 + &1 / &n) / log (&n)) ---> &0) sequentially [sufficient3] by REWRITE_TAC [REALLIM_CONST], sufficient4;
      ((\n. &1 + log (&1 + &1 / &n) / log (&n)) ---> &1 + &0) sequentially [sufficient2] by MATCH_MP_TAC REALLIM_ADD, sufficient3;
    qed by GEN_REWRITE_TAC LAND_CONV [GSYM REAL_ADD_RID], sufficient2;
  end;
qed by MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY, sufficient;
|miz}));;

let REALLIM_LOG_OVER_LOG1 = Miz3_inline.prove
 (`((\n. log(&n) / log(&n + &1)) ---> &1) sequentially`,
  ("@binding:100/pnt.ml:3764:4:REALLIM_LOG_OVER_LOG1:0", {miz|((\n. log (&n) / log (&n + &1)) ---> &1) sequentially
proof
  ((\n. log (&n + &1) / log (&n)) ---> &1) sequentially /\ ~(&1 = &0) [sufficient3] by (REWRITE_TAC [REALLIM_LOG1_OVER_LOG] THEN CONV_TAC REAL_RAT_REDUCE_CONV);
  ((\n. inv (log (&n + &1) / log (&n))) ---> inv (&1)) sequentially [sufficient2] by MATCH_MP_TAC REALLIM_INV, sufficient3;
  ((\n. inv (log (&n + &1) / log (&n))) ---> &1) sequentially [sufficient] by GEN_REWRITE_TAC LAND_CONV [GSYM REAL_INV_1], sufficient2;
qed by ONCE_REWRITE_TAC [GSYM REAL_INV_DIV], sufficient;
|miz}));;

let ADHOC_BOUND_LEMMA = Miz3_inline.prove
 (`!k. 1 <= k ==> abs((&k + &1) * (log(&k + &1) - log(&k)) - &1)
                  <= &2 / &k`,
  ("@binding:100/pnt.ml:3771:4:ADHOC_BOUND_LEMMA:0", {miz|!k. (1 <= k ==> abs ((&k + &1) * (log (&k + &1) - log (&k)) - &1) <= &2 / &k)
proof
  forall k.
      &1 <= &k
      ==> abs ((&k + &1) * (log (&k + &1) - log (&k)) - &1) <= &2 / &k [sufficient]
  proof
    let k be num;
    assume &1 <= &k [hyp];
    forall i x.
        x IN segment [Cx (&k + &1),Cx (&k)] /\ i <= 1
        ==> ((\z.
                  if i = 0
                  then clog z
                  else if i = 1 then inv z else --inv (z pow 2)) has_complex_derivative
             (if i + 1 = 1 then inv x else --inv (x pow 2)))
            (at x) [first]
    proof
      now [sufficient11]
        let n be num;
        let z be real^2;
        thus z IN segment [Cx (&k + &1),Cx (&k)] /\ n <= 1
        ==> ((\z.
                  if n = 0
                  then clog z
                  else if n = 1 then inv z else --inv (z pow 2)) has_complex_derivative
             (if n + 1 = 1 then inv z else --inv (z pow 2)))
            (at z)
        proof
          now [first2]
            assume (z IN segment [Cx (&k + &1),Cx (&k)]) [hyp2];
            assume n = 0 [hyp3];
            thus ((\z.
                  if n = 0
                  then clog z
                  else if n = 1 then inv z else --inv (z pow 2)) has_complex_derivative
             (if n + 1 = 1 then inv z else --inv (z pow 2)))
            (at z)
            proof
              &1 <= &k
              ==> Im z = &0 /\
                  (&k + &1 <= Re z /\ Re z <= &k \/ &k <= Re z /\ Re z <= &k + &1)
              ==> Im z = &0
              ==> &0 < Re z [sufficient18] by REAL_ARITH_TAC;
              Im z = &0 /\
              (&k + &1 <= Re z /\ Re z <= &k \/ &k <= Re z /\ Re z <= &k + &1)
              ==> Im z = &0
              ==> &0 < Re z [sufficient17] by MATCH_MP_TAC, sufficient18, hyp;
              Im z = &0 ==> &0 < Re z [sufficient16] by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [IN_SEGMENT_CX_GEN])), hyp, hyp2, sufficient17;
              (Im z = &0 ==> &0 < Re z) /\ Cx (&1) * inv z = inv z [sufficient15] by REWRITE_TAC [COMPLEX_MUL_LID; complex_div; COMPLEX_MUL_LNEG], sufficient16;
              ((\z. clog z) has_complex_derivative inv z) (at z) [sufficient14] by COMPLEX_DIFF_TAC, hyp, hyp2, sufficient15;
              ((\z.
                    if 0 = 0
                    then clog z
                    else if 0 = 1 then inv z else --inv (z pow 2)) has_complex_derivative
               (if 0 + 1 = 1 then inv z else --inv (z pow 2)))
              (at z) [sufficient13] by REWRITE_TAC [ARITH], sufficient14;
            qed by FIRST_X_ASSUM SUBST_ALL_TAC, hyp, hyp2, hyp3, sufficient13;
          end;
          now [second]
            assume (z IN segment [Cx (&k + &1),Cx (&k)]) [hyp4];
            assume n = 1 [hyp5];
            thus ((\z.
                  if n = 0
                  then clog z
                  else if n = 1 then inv z else --inv (z pow 2)) has_complex_derivative
             (if n + 1 = 1 then inv z else --inv (z pow 2)))
            (at z)
            proof
              &1 <= &k
              ==> Im z = &0 /\
                  (&k + &1 <= Re z /\ Re z <= &k \/ &k <= Re z /\ Re z <= &k + &1)
              ==> ~(Re z = &0 /\ Im z = &0) [sufficient25] by REAL_ARITH_TAC;
              Im z = &0 /\
              (&k + &1 <= Re z /\ Re z <= &k \/ &k <= Re z /\ Re z <= &k + &1)
              ==> ~(Re z = &0 /\ Im z = &0) [sufficient24] by MATCH_MP_TAC, sufficient25, hyp;
              ~(Re z = &0 /\ Im z = &0) [sufficient23] by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [IN_SEGMENT_CX_GEN])), hyp, hyp4, sufficient24;
              ~(z = Cx (&0)) [sufficient22] by REWRITE_TAC [COMPLEX_EQ; RE_CX; IM_CX], sufficient23;
              ~(z = Cx (&0)) /\ --Cx (&1) / z pow 2 = --inv (z pow 2) [sufficient21] by REWRITE_TAC [COMPLEX_MUL_LID; complex_div; COMPLEX_MUL_LNEG], sufficient22;
              ((\z. inv z) has_complex_derivative --inv (z pow 2)) (at z) [sufficient20] by COMPLEX_DIFF_TAC, hyp, hyp4, sufficient21;
              ((\z.
                    if 1 = 0
                    then clog z
                    else if 1 = 1 then inv z else --inv (z pow 2)) has_complex_derivative
               (if 1 + 1 = 1 then inv z else --inv (z pow 2)))
              (at z) [sufficient19] by REWRITE_TAC [ARITH], sufficient20;
            qed by FIRST_X_ASSUM SUBST_ALL_TAC, hyp, hyp4, hyp5, sufficient19;
          end;
          z IN segment [Cx (&k + &1),Cx (&k)] /\ (n = 0 \/ n = 1)
          ==> ((\z.
                    if n = 0
                    then clog z
                    else if n = 1 then inv z else --inv (z pow 2)) has_complex_derivative
               (if n + 1 = 1 then inv z else --inv (z pow 2)))
              (at z) [sufficient12] by STRIP_TAC, hyp, first2, second;
        qed by REWRITE_TAC [ARITH_RULE `n <= 1 <=> n = 0 \/ n = 1`], sufficient12;
      end;
    qed by MAP_EVERY X_GEN_TAC [`n:num`; `z:complex`], hyp, sufficient11;
    (exists u.
         u IN segment [Cx (&k + &1),Cx (&k)] /\
         Re (clog (Cx (&k))) =
         Re
         ((clog (Cx (&k + &1)) + --inv (Cx (&k + &1))) +
          inv (u pow 2) * (Cx (&k) - u)))
    ==> abs ((&k + &1) * (log (&k + &1) - log (&k)) - &1) <= &2 / &k [second2]
    proof
      now [sufficient26]
        let z be real^2;
        assume (z IN segment [Cx (&k + &1),Cx (&k)]) [hyp6];
        thus Re (clog (Cx (&k))) =
        Re
        ((clog (Cx (&k + &1)) + --inv (Cx (&k + &1))) +
         inv (z pow 2) * (Cx (&k) - z))
        ==> abs ((&k + &1) * (log (&k + &1) - log (&k)) - &1) <= &2 / &k
        proof
          now [first3]
            assume &k + &1 <= Re z [hyp8];
            assume Re z <= &k [hyp9];
            thus Re (clog (Cx (&k))) =
            Re
            ((clog (Cx (&k + &1)) + --inv (Cx (&k + &1))) +
             inv (z pow 2) * (Cx (&k) - z))
            ==> abs ((&k + &1) * (log (&k + &1) - log (&k)) - &1) <= &2 / &k by ASM_REAL_ARITH_TAC, hyp8, hyp9;
          end;
          now [second3]
            assume Im z = &0 [hyp10];
            assume &k <= Re z [hyp11];
            assume Re z <= &k + &1 [hyp12];
            thus Re (clog (Cx (&k))) =
            Re
            ((clog (Cx (&k + &1)) + --inv (Cx (&k + &1))) +
             inv (z pow 2) * (Cx (&k) - z))
            ==> abs ((&k + &1) * (log (&k + &1) - log (&k)) - &1) <= &2 / &k
            proof
              &0 < &k /\ &0 < &k + &1 [first4] by ASM_REAL_ARITH_TAC, hyp;
              now [second4]
                assume &0 < &k [hyp13];
                assume &0 < &k + &1 [hyp14];
                thus Re (clog (Cx (&k))) =
                Re
                ((clog (Cx (&k + &1)) + --inv (Cx (&k + &1))) +
                 inv (z pow 2) * (Cx (&k) - z))
                ==> abs ((&k + &1) * (log (&k + &1) - log (&k)) - &1) <= &2 / &k
                proof
                  abs ((&k + &1) * inv (Re z)) <= &2 /\
                  abs (inv (Re z) * (&k - Re z)) <= inv (&k) [sufficient44]
                  proof
                    &0 < Re z [fact] by ASM_REAL_ARITH_TAC, hyp11, hyp13;
                    thus abs ((&k + &1) * inv (Re z)) <= &2
                    proof
                      &k + &1 <= &2 * Re z [sufficient51] by ASM_REAL_ARITH_TAC, hyp, hyp11, hyp12, hyp13, hyp14, fact;
                    qed by ASM_SIMP_TAC
                      [GSYM real_div;
                      REAL_ABS_DIV;
                      REAL_LE_LDIV_EQ;
                      REAL_ARITH `&0 < x ==> abs x = x`], hyp, hyp11, hyp12, hyp13, hyp14, fact, sufficient51;
                    thus abs (inv (Re z) * (&k - Re z)) <= inv (&k)
                    proof
                      abs (inv (Re z)) <= inv (&k) /\ abs (&k - Re z) <= &1 [sufficient48]
                      proof
                        thus abs (inv (Re z)) <= inv (&k)
                        proof
                          &0 < &k /\ &k <= abs (Re z) [sufficient50] by ASM_REAL_ARITH_TAC, hyp, hyp11, hyp12, hyp13, hyp14, fact;
                          inv (abs (Re z)) <= inv (&k) [sufficient49] by MATCH_MP_TAC REAL_LE_INV2, sufficient50;
                        qed by REWRITE_TAC [REAL_ABS_INV], sufficient49;
                        thus abs (&k - Re z) <= &1 by ASM_REAL_ARITH_TAC, hyp, hyp11, hyp12, hyp13, hyp14, fact;
                      end;
                      &0 <= abs (inv (Re z)) /\
                      abs (inv (Re z)) <= inv (&k) /\
                      &0 <= abs (&k - Re z) /\
                      abs (&k - Re z) <= &1 [sufficient47] by REWRITE_TAC [REAL_ABS_POS], sufficient48;
                      abs (inv (Re z)) * abs (&k - Re z) <= inv (&k) * &1 [sufficient46] by MATCH_MP_TAC REAL_LE_MUL2, sufficient47;
                      abs (inv (Re z)) * abs (&k - Re z) <= inv (&k) [sufficient45] by GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID], hyp, hyp11, hyp12, hyp13, hyp14, fact, sufficient46;
                    qed by REWRITE_TAC [REAL_ABS_MUL], sufficient45;
                  end;
                  &0 <= abs ((&k + &1) * inv (Re z)) /\
                  abs ((&k + &1) * inv (Re z)) <= &2 /\
                  &0 <= abs (inv (Re z) * (&k - Re z)) /\
                  abs (inv (Re z) * (&k - Re z)) <= inv (&k) [sufficient43] by REWRITE_TAC [REAL_ABS_POS], sufficient44;
                  abs ((&k + &1) * inv (Re z)) * abs (inv (Re z) * (&k - Re z)) <=
                  &2 * inv (&k) [sufficient42] by MATCH_MP_TAC REAL_LE_MUL2, sufficient43;
                  abs (((&k + &1) * inv (Re z)) * inv (Re z) * (&k - Re z)) <=
                  &2 * inv (&k) [sufficient41] by ONCE_REWRITE_TAC [REAL_ABS_MUL], sufficient42;
                  abs (((&k + &1) * inv (Re z)) * inv (Re z) * (&k - Re z)) <= &2 / &k [sufficient40] by REWRITE_TAC [real_div], sufficient41;
                  abs ((&k + &1) * inv (Re z) * inv (Re z) * (&k - Re z)) <= &2 / &k [sufficient39] by ONCE_REWRITE_TAC
                    [REAL_ARITH `a * b * c * d = (a * b:real) * (c * d)`], sufficient40;
                  abs ((&k + &1) * inv (Re z pow 2) * (&k - Re z)) <= &2 / &k [sufficient38] by REWRITE_TAC [REAL_POW_2; GSYM REAL_POW_INV; GSYM REAL_MUL_ASSOC], sufficient39;
                  abs ((&k + &1) * Re (inv (Cx (Re z) pow 2) * (Cx (&k) - Cx (Re z)))) <=
                  &2 / &k [sufficient37] by REWRITE_TAC [GSYM CX_SUB; GSYM CX_MUL; GSYM CX_POW; GSYM CX_INV; RE_CX], sufficient38;
                  Cx (Re z) = z
                  ==> abs ((&k + &1) * Re (inv (z pow 2) * (Cx (&k) - z))) <= &2 / &k [sufficient36] by DISCH_THEN ((o) SUBST1_TAC SYM), hyp, hyp11, hyp12, hyp13, hyp14, sufficient37;
                  real z
                  ==> abs ((&k + &1) * Re (inv (z pow 2) * (Cx (&k) - z))) <= &2 / &k [sufficient35] by REWRITE_TAC [REAL], sufficient36;
                  abs ((&k + &1) * Re (inv (z pow 2) * (Cx (&k) - z))) <= &2 / &k [sufficient34] by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [GSYM real])), hyp, hyp10, hyp11, hyp12, hyp13, hyp14, sufficient35;
                  &1 - (&k + &1) * (log (&k + &1) - log (&k)) =
                  (&k + &1) * Re (inv (z pow 2) * (Cx (&k) - z))
                  ==> abs (&1 - (&k + &1) * (log (&k + &1) - log (&k))) <= &2 / &k [sufficient33] by DISCH_THEN SUBST1_TAC, hyp, hyp10, hyp11, hyp12, hyp13, hyp14, sufficient34;
                  &1 - (&k + &1) * (log (&k + &1) - log (&k)) =
                  (&k + &1) * Re (inv (z pow 2) * (Cx (&k) - z))
                  ==> abs ((&k + &1) * (log (&k + &1) - log (&k)) - &1) <= &2 / &k [sufficient32] by ONCE_REWRITE_TAC [REAL_ABS_SUB], sufficient33;
                  (&k + &1) * (log (&k) - (log (&k + &1) + --inv (&k + &1))) =
                  (&k + &1) * Re (inv (z pow 2) * (Cx (&k) - z))
                  ==> abs ((&k + &1) * (log (&k + &1) - log (&k)) - &1) <= &2 / &k [sufficient31] by ASM_SIMP_TAC
                    [REAL_FIELD
                       `&0 < x ==> x * (y - (z + --inv x)) = &1 - x * (z - y)`], hyp, hyp10, hyp11, hyp12, hyp13, hyp14, sufficient32;
                  log (&k) - (log (&k + &1) + --inv (&k + &1)) =
                  Re (inv (z pow 2) * (Cx (&k) - z))
                  ==> abs ((&k + &1) * (log (&k + &1) - log (&k)) - &1) <= &2 / &k [sufficient30] by DISCH_THEN ((o) MP_TAC (AP_TERM `(*) (&k + &1)`)), hyp, hyp10, hyp11, hyp12, hyp13, hyp14, sufficient31;
                  Re (clog (Cx (&k))) -
                  (Re (clog (Cx (&k + &1))) + Re (--inv (Cx (&k + &1)))) =
                  Re (inv (z pow 2) * (Cx (&k) - z))
                  ==> abs ((&k + &1) * (log (&k + &1) - log (&k)) - &1) <= &2 / &k [sufficient29] by ASM_SIMP_TAC
                    [GSYM CX_LOG; GSYM CX_INV; GSYM CX_ADD; GSYM CX_SUB; GSYM CX_NEG; RE_CX], hyp, hyp10, hyp11, hyp12, hyp13, hyp14, sufficient30;
                  Re (clog (Cx (&k))) =
                  (Re (clog (Cx (&k + &1))) + Re (--inv (Cx (&k + &1)))) +
                  Re (inv (z pow 2) * (Cx (&k) - z))
                  ==> abs ((&k + &1) * (log (&k + &1) - log (&k)) - &1) <= &2 / &k [sufficient28] by ONCE_REWRITE_TAC [REAL_RING `w:real = z + u <=> w - z = u`], sufficient29;
                qed by REWRITE_TAC [RE_ADD], sufficient28;
              end;
            qed by SUBGOAL_THEN `&0 < &k /\ &0 < &k + &1` STRIP_ASSUME_TAC, hyp, hyp10, hyp11, hyp12, first4, second4;
          end;
          Im z = &0 /\
          (&k + &1 <= Re z /\ Re z <= &k \/ &k <= Re z /\ Re z <= &k + &1)
          ==> Re (clog (Cx (&k))) =
              Re
              ((clog (Cx (&k + &1)) + --inv (Cx (&k + &1))) +
               inv (z pow 2) * (Cx (&k) - z))
          ==> abs ((&k + &1) * (log (&k + &1) - log (&k)) - &1) <= &2 / &k [sufficient27] by STRIP_TAC, hyp, first3, second3;
        qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [IN_SEGMENT_CX_GEN])), hyp, hyp6, sufficient27;
      end;
    qed by DISCH_THEN
      (X_CHOOSE_THEN `z:complex` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)), hyp, sufficient26;
    ((forall i x.
          x IN segment [Cx (&k + &1),Cx (&k)] /\ i <= 1
          ==> ((\z.
                    if i = 0
                    then clog z
                    else if i = 1 then inv z else --inv (z pow 2)) has_complex_derivative
               (if i + 1 = 1 then inv x else --inv (x pow 2)))
              (at x))
     ==> (exists u.
              u IN segment [Cx (&k + &1),Cx (&k)] /\
              Re (clog (Cx (&k))) =
              Re
              ((clog (Cx (&k + &1)) + --inv (Cx (&k + &1))) +
               inv (u pow 2) * (Cx (&k) - u))))
    ==> abs ((&k + &1) * (log (&k + &1) - log (&k)) - &1) <= &2 / &k [sufficient10] by ANTS_TAC, hyp, first, second2;
    ((forall i x.
          x IN segment [Cx (&k + &1),Cx (&k)] /\ i <= 1
          ==> ((\z.
                    if i = 0
                    then clog z
                    else if i = 1 then inv z else --inv (z pow 2)) has_complex_derivative
               (if i + 1 = 1 then inv x else --inv (x pow 2)))
              (at x))
     ==> (exists u.
              u IN segment [Cx (&k + &1),Cx (&k)] /\
              Re (clog (Cx (&k))) =
              Re
              ((clog (Cx (&k + &1)) * Cx (&1) +
                inv (Cx (&k + &1)) * Cx (-- &1)) +
               (--inv (u pow 2) * (Cx (&k) - u)) * Cx (-- &1))))
    ==> abs ((&k + &1) * (log (&k + &1) - log (&k)) - &1) <= &2 / &k [sufficient9] by REWRITE_TAC
      [CX_SUB;
      CX_NEG;
      COMPLEX_MUL_LNEG;
      COMPLEX_MUL_RNEG;
      COMPLEX_NEG_NEG;
      COMPLEX_MUL_RID], sufficient10;
    ((forall i x.
          x IN segment [Cx (&k + &1),Cx (&k)] /\ i <= 1
          ==> ((\z.
                    if i = 0
                    then clog z
                    else if i = 1 then inv z else --inv (z pow 2)) has_complex_derivative
               (if i + 1 = 1 then inv x else --inv (x pow 2)))
              (at x))
     ==> (exists u.
              u IN segment [Cx (&k + &1),Cx (&k)] /\
              Re (clog (Cx (&k))) =
              Re
              ((clog (Cx (&k + &1)) * Cx (&1) +
                inv (Cx (&k + &1)) * (Cx (&k) - Cx (&k + &1)) +
                Cx (&0)) +
               (--inv (u pow 2) * (Cx (&k) - u)) * (Cx (&k) - Cx (&k + &1)))))
    ==> abs ((&k + &1) * (log (&k + &1) - log (&k)) - &1) <= &2 / &k [sufficient8] by REWRITE_TAC
      [GSYM CX_SUB;
      COMPLEX_ADD_RID;
      REAL_ARITH `k - (k + &1) = -- &1`], sufficient9;
    ((forall i x.
          x IN segment [Cx (&k + &1),Cx (&k)] /\ i <= 1
          ==> ((\z.
                    if i = 0
                    then clog z
                    else if i = 1 then inv z else --inv (z pow 2)) has_complex_derivative
               (if i + 1 = 1 then inv x else --inv (x pow 2)))
              (at x))
     ==> (exists u.
              u IN segment [Cx (&k + &1),Cx (&k)] /\
              Re (clog (Cx (&k))) =
              Re
              ((clog (Cx (&k + &1)) *
                (Cx (&k) - Cx (&k + &1)) pow 0 / Cx (&1) +
                inv (Cx (&k + &1)) *
                (Cx (&k) - Cx (&k + &1)) pow 1 / Cx (&1) +
                vec 0) +
               (--inv (u pow 2) * (Cx (&k) - u) pow 1 / Cx (&1)) *
               (Cx (&k) - Cx (&k + &1)))))
    ==> abs ((&k + &1) * (log (&k + &1) - log (&k)) - &1) <= &2 / &k [sufficient7] by REWRITE_TAC [COMPLEX_DIV_1; complex_pow; COMPLEX_POW_1; COMPLEX_VEC_0], sufficient8;
    ((forall i x.
          x IN segment [Cx (&k + &1),Cx (&k)] /\ i <= 1
          ==> ((\z.
                    if i = 0
                    then clog z
                    else if i = 1 then inv z else --inv (z pow 2)) has_complex_derivative
               (if i + 1 = 1 then inv x else --inv (x pow 2)))
              (at x))
     ==> (exists u.
              u IN segment [Cx (&k + &1),Cx (&k)] /\
              Re (clog (Cx (&k))) =
              Re
              ((clog (Cx (&k + &1)) *
                (Cx (&k) - Cx (&k + &1)) pow 0 / Cx (&(FACT 0)) +
                inv (Cx (&k + &1)) *
                (Cx (&k) - Cx (&k + &1)) pow 1 / Cx (&(FACT 1)) +
                vec 0) +
               (--inv (u pow 2) * (Cx (&k) - u) pow 1 / Cx (&(FACT 1))) *
               (Cx (&k) - Cx (&k + &1)))))
    ==> abs ((&k + &1) * (log (&k + &1) - log (&k)) - &1) <= &2 / &k [sufficient6] by CONV_TAC NUM_REDUCE_CONV, hyp, sufficient7;
    ((forall i x.
          x IN segment [Cx (&k + &1),Cx (&k)] /\ i <= 1
          ==> ((\z.
                    if i = 0
                    then clog z
                    else if i = 1 then inv z else --inv (z pow 2)) has_complex_derivative
               (if i + 1 = 1 then inv x else --inv (x pow 2)))
              (at x))
     ==> (exists u.
              u IN segment [Cx (&k + &1),Cx (&k)] /\
              Re (clog (Cx (&k))) =
              Re
              ((if 0 IN {1}
                then if 1 IN {}
                     then vec 0
                     else (if 1 = 0
                           then clog (Cx (&k + &0))
                           else inv (Cx (&k + &1))) *
                          (Cx (&k) - Cx (&k + &1)) pow 1 / Cx (&(FACT 1)) +
                          vec 0
                else clog (Cx (&k + &1)) *
                     (Cx (&k) - Cx (&k + &1)) pow 0 / Cx (&(FACT 0)) +
                     (if 1 IN {}
                      then vec 0
                      else (if 1 = 0
                            then clog (Cx (&k + &0))
                            else inv (Cx (&k + &1))) *
                           (Cx (&k) - Cx (&k + &1)) pow 1 / Cx (&(FACT 1)) +
                           vec 0)) +
               (--inv (u pow 2) * (Cx (&k) - u) pow 1 / Cx (&(FACT 1))) *
               (Cx (&k) - Cx (&k + &1)))))
    ==> abs ((&k + &1) * (log (&k + &1) - log (&k)) - &1) <= &2 / &k [sufficient5] by REWRITE_TAC [IN_INSERT; NOT_IN_EMPTY; ARITH], sufficient6;
    ((forall i x.
          x IN segment [Cx (&k + &1),Cx (&k)] /\ i <= 1
          ==> ((\z.
                    if i = 0
                    then clog z
                    else if i = 1 then inv z else --inv (z pow 2)) has_complex_derivative
               (if i + 1 = 1 then inv x else --inv (x pow 2)))
              (at x))
     ==> (exists u.
              u IN segment [Cx (&k + &1),Cx (&k)] /\
              Re (clog (Cx (&k))) =
              Re
              (vsum {0, 1}
               (\i.
                    (if i = 0
                     then clog (Cx (&k + &1))
                     else if i = 1
                          then inv (Cx (&k + &1))
                          else --inv (Cx (&k + &1) pow 2)) *
                    (Cx (&k) - Cx (&k + &1)) pow i / Cx (&(FACT i))) +
               (--inv (u pow 2) * (Cx (&k) - u) pow 1 / Cx (&(FACT 1))) *
               (Cx (&k) - Cx (&k + &1)))))
    ==> abs ((&k + &1) * (log (&k + &1) - log (&k)) - &1) <= &2 / &k [sufficient4] by SIMP_TAC [VSUM_CLAUSES; FINITE_INSERT; FINITE_RULES], hyp, sufficient5;
    ((forall i x.
          x IN segment [Cx (&k + &1),Cx (&k)] /\ i <= 1
          ==> ((\z.
                    if i = 0
                    then clog z
                    else if i = 1 then inv z else --inv (z pow 2)) has_complex_derivative
               (if i + 1 = 1 then inv x else --inv (x pow 2)))
              (at x))
     ==> (exists u.
              u IN segment [Cx (&k + &1),Cx (&k)] /\
              Re (clog (Cx (&k))) =
              Re
              (vsum (0..1)
               (\i.
                    (if i = 0
                     then clog (Cx (&k + &1))
                     else if i = 1
                          then inv (Cx (&k + &1))
                          else --inv (Cx (&k + &1) pow 2)) *
                    (Cx (&k) - Cx (&k + &1)) pow i / Cx (&(FACT i))) +
               (--inv (u pow 2) * (Cx (&k) - u) pow 1 / Cx (&(FACT 1))) *
               (Cx (&k) - Cx (&k + &1)))))
    ==> abs ((&k + &1) * (log (&k + &1) - log (&k)) - &1) <= &2 / &k [sufficient3] by CONV_TAC (ONCE_DEPTH_CONV NUMSEG_CONV), hyp, sufficient4;
    ((forall i x.
          x IN segment [Cx (&k + &1),Cx (&k)] /\ i <= 1
          ==> ((\n z.
                    if n = 0
                    then clog z
                    else if n = 1 then inv z else --inv (z pow 2))
               i has_complex_derivative
               (\n z.
                    if n = 0
                    then clog z
                    else if n = 1 then inv z else --inv (z pow 2))
               (i + 1)
               x)
              (at x))
     ==> (exists u.
              u IN segment [Cx (&k + &1),Cx (&k)] /\
              Re
              ((\n z.
                    if n = 0
                    then clog z
                    else if n = 1 then inv z else --inv (z pow 2))
               0
              (Cx (&k))) =
              Re
              (vsum (0..1)
               (\i.
                    (\n z.
                         if n = 0
                         then clog z
                         else if n = 1 then inv z else --inv (z pow 2))
                    i
                    (Cx (&k + &1)) *
                    (Cx (&k) - Cx (&k + &1)) pow i / Cx (&(FACT i))) +
               ((\n z.
                     if n = 0
                     then clog z
                     else if n = 1 then inv z else --inv (z pow 2))
                (1 + 1)
                u *
                (Cx (&k) - u) pow 1 / Cx (&(FACT 1))) *
               (Cx (&k) - Cx (&k + &1)))))
    ==> abs ((&k + &1) * (log (&k + &1) - log (&k)) - &1) <= &2 / &k [sufficient2] by REWRITE_TAC [ARITH; ADD_EQ_0], sufficient3;
  qed by MP_TAC
    (ISPECL
       [`\n z. if n = 0 then clog z
             else if n = 1 then inv z
             else --inv(z pow 2)`;
       `Cx(&k + &1)`;
       `Cx(&k)`;
       `1`] COMPLEX_TAYLOR_MVT), hyp, sufficient2;
qed by REWRITE_TAC [GSYM REAL_OF_NUM_LE], sufficient;
|miz}));;

let REALLIM_MUL_SERIES = Miz3_inline.prove
 (`!x y z B.
        eventually (\n. &0 < x n) sequentially /\
        eventually (\n. &0 < y n) sequentially /\
        eventually (\n. &0 < z n) sequentially /\
        ((\n. inv(z n)) ---> &0) sequentially /\
        eventually (\n. abs(sum (1..n) x / z(n)) <= B) sequentially /\
        ((\n. y(n) / x(n)) ---> &0) sequentially
        ==> ((\n. sum (1..n) y / z(n)) ---> &0) sequentially`,
  ("@binding:100/pnt.ml:3834:4:REALLIM_MUL_SERIES:0", {miz|forall x y z B.
    eventually (\n. &0 < x n) sequentially /\
    eventually (\n. &0 < y n) sequentially /\
    eventually (\n. &0 < z n) sequentially /\
    ((\n. inv (z n)) ---> &0) sequentially /\
    eventually (\n. abs (sum (1..n) x / z n) <= B) sequentially /\
    ((\n. y n / x n) ---> &0) sequentially
    ==> ((\n. sum (1..n) y / z n) ---> &0) sequentially
proof
  forall x y z B.
      eventually (\x'. &0 < x x' /\ &0 < y x' /\ &0 < z x') sequentially /\
      ((\n. inv (z n)) ---> &0) sequentially /\
      eventually (\n. abs (sum (1..n) x / z n) <= B) sequentially /\
      ((\n. y n / x n) ---> &0) sequentially
      ==> ((\n. sum (1..n) y / z n) ---> &0) sequentially [sufficient2]
  proof
    let x y z be num->real;
    let B be real;
    assume eventually (\x'. &0 < x x' /\ &0 < y x' /\ &0 < z x') sequentially /\
    ((\n. inv (z n)) ---> &0) sequentially /\
    eventually (\n. abs (sum (1..n) x / z n) <= B) sequentially /\
    ((\n. y n / x n) ---> &0) sequentially [hyp];
    eventually (\x'. &0 < x x' /\ &0 < y x' /\ &0 < z x') sequentially [part] by MESON_TAC, hyp;
    ((\n. inv (z n)) ---> &0) sequentially [part2] by MESON_TAC, hyp;
    eventually (\n. abs (sum (1..n) x / z n) <= B) sequentially [part3] by MESON_TAC, hyp;
    ((\n. y n / x n) ---> &0) sequentially [part4] by MESON_TAC, hyp;
    forall e.
        &0 < e
        ==> eventually (\x. abs (sum (1..x) y / z x - &0) < e) sequentially [sufficient3]
    proof
      let e be real;
      assume &0 < e [hyp2];
      &0 < e / (&2 * (&1 + abs B)) [first]
      proof
        &0 < e /\ &0 < &2 * (&1 + abs B) [sufficient8] by ASM_REAL_ARITH_TAC, hyp2;
      qed by MATCH_MP_TAC REAL_LT_DIV, sufficient8;
      eventually (\x'. abs (y x' / x x' - &0) < e / (&2 * (&1 + abs B)))
      sequentially
      ==> eventually (\n. &0 < x n /\ &0 < y n /\ &0 < z n) sequentially
      ==> eventually (\x. abs (sum (1..x) y / z x - &0) < e) sequentially [second]
      proof
        (exists N.
             forall n.
                 N <= n
                 ==> abs (y n / x n) < e / (&2 * (&1 + abs B)) /\
                     &0 < x n /\
                     &0 < y n /\
                     &0 < z n)
        ==> eventually (\x. abs (sum (1..x) y / z x) < e) sequentially [sufficient11]
        proof
          assume exists N.
              forall n.
                  N <= n
                  ==> abs (y n / x n) < e / (&2 * (&1 + abs B)) /\
                      &0 < x n /\
                      &0 < y n /\
                      &0 < z n [given];
          consider N such that forall n.
              N <= n
              ==> abs (y n / x n) < e / (&2 * (&1 + abs B)) /\
                  &0 < x n /\
                  &0 < y n /\
                  &0 < z n [given_fact] by MESON_TAC, given;
          exists N'.
              forall n.
                  N' <= n
                  ==> abs (sum (1..n) x / z n) <= B /\
                      abs
                      ((e / (&2 * (&1 + abs B)) * abs (sum (1..N) x) +
                        abs (sum (1..N) y)) *
                       inv (z n)) <
                      e / &2
                  ==> abs (sum (1..n) y / z n) < e [sufficient21]
          proof
            take N + 1;
            let n be num;
            assume N + 1 <= n [hyp3];
            1 <= N + 1 /\ N <= n [first2] by ASM_ARITH_TAC, part, part2, part3, part4, hyp2, given_fact, hyp3;
            1 <= N + 1 /\ N <= n
            ==> abs (sum (1..n) x / z n) <= B /\
                abs
                ((e / (&2 * (&1 + abs B)) * abs (sum (1..N) x) +
                  abs (sum (1..N) y)) *
                 inv (z n)) <
                e / &2
            ==> abs (sum (1..n) y / z n) < e [second2]
            proof
              forall x. abs x / z n = abs (x / z n) [first3] by ASM_SIMP_TAC
                [REAL_ABS_DIV;
                REAL_ARITH `&0 < n ==> abs n = n`;
                ARITH_RULE `N + 1 <= n ==> N <= n`], part, part2, part3, part4, hyp2, given_fact, hyp3;
              abs (sum (1..N) x / z n + sum (N + 1..n) x / z n) <= B /\
              abs
              (e * inv (&2 * (&1 + abs B)) * abs (sum (1..N) x / z n) +
               abs (sum (1..N) y / z n)) <
              e / &2
              ==> abs (sum (1..N) y / z n + sum (N + 1..n) y / z n) < e [second3]
              proof
                abs (sum (1..N) x / z n + sum (N + 1..n) x / z n) <= B /\
                abs
                (e / (&2 * (&1 + abs B)) * abs (sum (1..N) x / z n) +
                 abs (sum (1..N) y / z n)) <
                e / &2
                ==> abs (sum (1..N) y / z n + sum (N + 1..n) y / z n) < e [sufficient26]
                proof
                  assume abs (sum (1..N) x / z n + sum (N + 1..n) x / z n) <= B /\
                  abs
                  (e / (&2 * (&1 + abs B)) * abs (sum (1..N) x / z n) +
                   abs (sum (1..N) y / z n)) <
                  e / &2 [hyp4];
                  abs (sum (1..N) x / z n + sum (N + 1..n) x / z n) <= B [part5] by MESON_TAC, hyp4;
                  abs
                  (e / (&2 * (&1 + abs B)) * abs (sum (1..N) x / z n) +
                   abs (sum (1..N) y / z n)) <
                  e / &2 [part6] by MESON_TAC, hyp4;
                  exists y'.
                      abs (sum (N + 1..n) y / z n) <= y' /\
                      abs (sum (1..N) y / z n) + y' < e [sufficient27]
                  proof
                    take e / (&2 * (&1 + abs B)) * sum (N + 1..n) x / z n;
                    thus abs (sum (N + 1..n) y / z n) <=
                    e / (&2 * (&1 + abs B)) * sum (N + 1..n) x / z n
                    proof
                      now [sufficient38]
                        let x' be num;
                        assume N + 1 <= x' [hyp5];
                        assume x' <= n [hyp6];
                        thus y x' / x x' <= e * inv (&2 * (&1 + abs B))
                        proof
                          &0 < y x' / x x' /\ abs (y x' / x x') < e * inv (&2 * (&1 + abs B)) [sufficient39] by ASM_SIMP_TAC
                            [GSYM real_div;
                            REAL_LT_DIV;
                            ARITH_RULE `N + 1 <= n ==> N <= n`], part, part2, part3, part4, hyp2, given_fact, hyp3, part5, part6, hyp5, hyp6;
                        qed by MATCH_MP_TAC (REAL_ARITH `&0 < x /\ abs x < y ==> x <= y`), sufficient39;
                      end;
                      forall x'.
                          N + 1 <= x' /\ x' <= n
                          ==> y x' / x x' <= e * inv (&2 * (&1 + abs B)) [sufficient37] by REPEAT STRIP_TAC, part, part2, part3, part4, hyp2, given_fact, hyp3, part5, part6, sufficient38;
                      FINITE (N + 1..n) /\
                      (forall x'.
                           x' IN N + 1..n
                           ==> abs ((\x. y x * inv (z n)) x') <=
                               (\x'. (e * inv (&2 * (&1 + abs B))) * x x' * inv (z n)) x') [sufficient36] by ASM_SIMP_TAC
                        [FINITE_NUMSEG;
                        IN_NUMSEG;
                        REAL_ABS_MUL;
                        REAL_ABS_INV;
                        REAL_ARITH `&0 < n ==> abs n = n`;
                        ARITH_RULE `N + 1 <= n ==> N <= n`;
                        REAL_LE_RMUL_EQ;
                        REAL_LT_INV_EQ;
                        REAL_MUL_ASSOC;
                        GSYM REAL_LE_LDIV_EQ], part, part2, part3, part4, hyp2, given_fact, hyp3, part5, part6, sufficient37;
                      abs (sum (N + 1..n) (\x. y x * inv (z n))) <=
                      sum (N + 1..n) (\x'. (e * inv (&2 * (&1 + abs B))) * x x' * inv (z n)) [sufficient35] by MATCH_MP_TAC SUM_ABS_LE, sufficient36;
                    qed by REWRITE_TAC [real_div; GSYM SUM_LMUL; GSYM SUM_RMUL], sufficient35;
                    thus abs (sum (1..N) y / z n) +
                    e / (&2 * (&1 + abs B)) * sum (N + 1..n) x / z n <
                    e
                    proof
                      &0 <= e * inv (&2) /\
                      abs (sum (1..N) x * inv (z n) + sum (N + 1..n) x * inv (z n)) *
                      inv (&1 + abs B) <=
                      &1 [sufficient34] by (SIMP_TAC
                        [GSYM real_div; REAL_LE_LDIV_EQ; REAL_ARITH `&0 < &1 + abs B`] THEN ASM_REAL_ARITH_TAC), part, part2, part3, part4, hyp2, given_fact, hyp3, part5;
                      (e * inv (&2)) *
                      abs (sum (1..N) x * inv (z n) + sum (N + 1..n) x * inv (z n)) *
                      inv (&1 + abs B) <=
                      (e * inv (&2)) * &1 [sufficient33] by MATCH_MP_TAC REAL_LE_LMUL, sufficient34;
                      (e * inv (&2)) *
                      abs (sum (1..N) x * inv (z n) + sum (N + 1..n) x * inv (z n)) *
                      inv (&1 + abs B) <=
                      e * inv (&2) [sufficient32] by GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID], part, part2, part3, part4, hyp2, given_fact, hyp3, part5, sufficient33;
                      (e * inv (&2) * inv (&1 + abs B)) *
                      abs (sum (1..N) x * inv (z n) + sum (N + 1..n) x * inv (z n)) <=
                      e * inv (&2) [sufficient31] by ONCE_REWRITE_TAC
                        [REAL_ARITH `(e * inv(&2) * i) * x = (e * inv(&2)) * x * i`], sufficient32;
                      e / (&2 * (&1 + abs B)) *
                      abs (sum (1..N) x / z n + sum (N + 1..n) x / z n) <=
                      e / &2 [sufficient30] by REWRITE_TAC [real_div; REAL_INV_MUL], sufficient31;
                      e / (&2 * (&1 + abs B)) * abs (sum (1..N) x) / abs (z n) =
                      abs e / (&2 * abs (&1 + abs B)) * abs (sum (1..N) x) / abs (z n) /\
                      abs e / (&2 * abs (&1 + abs B)) *
                      abs (sum (1..N) x / z n + sum (N + 1..n) x / z n) <=
                      e / &2 [sufficient29] by ASM_SIMP_TAC
                        [REAL_ARITH `&0 < n ==> abs n = n`;
                        REAL_ARITH `abs(&1 + abs B) = &1 + abs B`], part, part2, part3, part4, hyp2, given_fact, hyp3, part5, sufficient30;
                      e / (&2 * (&1 + abs B)) * abs (sum (1..N) x / z n) =
                      abs (e / (&2 * (&1 + abs B)) * sum (1..N) x / z n) /\
                      abs
                      (e / (&2 * (&1 + abs B)) * sum (1..N) x / z n +
                       e / (&2 * (&1 + abs B)) * sum (N + 1..n) x / z n) <=
                      e / &2 [sufficient28] by REWRITE_TAC
                        [REAL_ABS_MUL;
                        REAL_ABS_DIV;
                        REAL_ABS_NUM;
                        GSYM REAL_ADD_LDISTRIB;
                        REAL_ABS_MUL], sufficient29;
                    qed by FIRST_X_ASSUM
                      ((o) MATCH_MP_TAC
                         (MATCH_MP
                            (REAL_ARITH
                               `abs(d * abs xN + abs yN) < e / &2
                        ==> d * abs xN = abs(d * xN) /\ abs(d * xN + xn) <= e / &2
                            ==> abs(yN) + xn < e`))), part, part2, part3, part4, hyp2, given_fact, hyp3, part5, part6, sufficient28;
                  end;
                qed by MATCH_MP_TAC
                  (REAL_ARITH
                     `!y'. abs(y) <= y' /\ abs(x) + y' < e ==> abs(x + y) < e`), sufficient27;
              qed by REWRITE_TAC [REAL_MUL_ASSOC; GSYM real_div], sufficient26;
              abs (sum (1..N) x / z n + sum (N + 1..n) x / z n) <= B /\
              abs
              (e * inv (&2 * (&1 + abs B)) * abs (sum (1..N) x) / z n +
               abs (sum (1..N) y) / z n) <
              e / &2
              ==> abs (sum (1..N) y / z n + sum (N + 1..n) y / z n) < e [sufficient25] by SUBGOAL_THEN `!x. abs(x) / z(n:num) = abs(x / z n)`
                (fun th -> REWRITE_TAC [th]), part, part2, part3, part4, hyp2, given_fact, hyp3, first3, second3;
              abs (sum (1..N) x * inv (z n) + sum (N + 1..n) x * inv (z n)) <= B /\
              abs
              (e * inv (&2 * (&1 + abs B)) * abs (sum (1..N) x) * inv (z n) +
               abs (sum (1..N) y) * inv (z n)) <
              e * inv (&2)
              ==> abs (sum (1..N) y * inv (z n) + sum (N + 1..n) y * inv (z n)) < e [sufficient24] by REWRITE_TAC [GSYM real_div], sufficient25;
              abs (sum (1..N) x * inv (z n) + sum (N + 1..n) x * inv (z n)) <= B /\
              abs
              (((e * inv (&2 * (&1 + abs B))) * abs (sum (1..N) x)) * inv (z n) +
               abs (sum (1..N) y) * inv (z n)) <
              e * inv (&2)
              ==> abs (sum (1..N) y * inv (z n) + sum (N + 1..n) y * inv (z n)) < e [sufficient23] by REWRITE_TAC [GSYM REAL_MUL_ASSOC], sufficient24;
              abs ((sum (1..N) x + sum (N + 1..n) x) / z n) <= B /\
              abs
              ((e / (&2 * (&1 + abs B)) * abs (sum (1..N) x) + abs (sum (1..N) y)) *
               inv (z n)) <
              e / &2
              ==> abs ((sum (1..N) y + sum (N + 1..n) y) / z n) < e [sufficient22] by REWRITE_TAC [real_div; REAL_ADD_RDISTRIB; REAL_SUB_RDISTRIB], sufficient23;
            qed by DISCH_THEN (fun th -> REWRITE_TAC [GSYM (MATCH_MP SUM_COMBINE_R th)]), part, part2, part3, part4, hyp2, given_fact, hyp3, sufficient22;
          qed by SUBGOAL_THEN `1 <= N + 1 /\ N <= n` MP_TAC, part, part2, part3, part4, hyp2, given_fact, hyp3, first2, second2;
          eventually
          (\x'.
               (\x'.
                    abs (sum (1..x') x / z x') <= B /\
                    abs
                    ((e / (&2 * (&1 + abs B)) * abs (sum (1..N) x) +
                      abs (sum (1..N) y)) *
                     inv (z x')) <
                    e / &2)
               x'
               ==> (\x. abs (sum (1..x) y / z x) < e) x')
          sequentially [sufficient20] by REWRITE_TAC [EVENTUALLY_SEQUENTIALLY], sufficient21;
          eventually
          (\x'.
               abs (sum (1..x') x / z x') <= B /\
               abs
               ((e / (&2 * (&1 + abs B)) * abs (sum (1..N) x) +
                 abs (sum (1..N) y)) *
                inv (z x')) <
               e / &2)
          sequentially
          ==> eventually (\x. abs (sum (1..x) y / z x) < e) sequentially [sufficient19] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] EVENTUALLY_MP), sufficient20;
          eventually (\n. abs (sum (1..n) x / z n) <= B) sequentially
          ==> eventually
              (\x'.
                   abs
                   ((e / (&2 * (&1 + abs B)) * abs (sum (1..N) x) +
                     abs (sum (1..N) y)) *
                    inv (z x')) <
                   e / &2)
              sequentially
          ==> eventually (\x. abs (sum (1..x) y / z x) < e) sequentially [sufficient18] by REWRITE_TAC [IMP_IMP; GSYM EVENTUALLY_AND], sufficient19;
          eventually
          (\x'.
               abs
               ((e / (&2 * (&1 + abs B)) * abs (sum (1..N) x) +
                 abs (sum (1..N) y)) *
                inv (z x')) <
               e / &2)
          sequentially
          ==> eventually (\x. abs (sum (1..x) y / z x) < e) sequentially [sufficient17] by MP_TAC
            (ASSUME
               `eventually (\n. abs (sum (1..n) x / z n) <= B) sequentially`), part, part2, part3, part4, hyp2, given_fact, sufficient18;
          (&0 < e / &2
           ==> eventually
               (\x'.
                    abs
                    ((e / (&2 * (&1 + abs B)) * abs (sum (1..N) x) +
                      abs (sum (1..N) y)) *
                     inv (z x')) <
                    e / &2)
               sequentially)
          ==> eventually (\x. abs (sum (1..x) y / z x) < e) sequentially [sufficient16] by ASM_REWRITE_TAC [REAL_HALF], part, part2, part3, part4, hyp2, given_fact, sufficient17;
          (forall e'.
               &0 < e'
               ==> eventually
                   (\x'.
                        abs
                        ((e / (&2 * (&1 + abs B)) * abs (sum (1..N) x) +
                          abs (sum (1..N) y)) *
                         inv (z x')) <
                        e')
                   sequentially)
          ==> eventually (\x. abs (sum (1..x) y / z x) < e) sequentially [sufficient15] by DISCH_THEN ((o) MP_TAC (SPEC `e / &2`)), part, part2, part3, part4, hyp2, given_fact, sufficient16;
          ((\x'.
                (e / (&2 * (&1 + abs B)) * abs (sum (1..N) x) +
                 abs (sum (1..N) y)) *
                (\n. inv (z n)) x') --->
           (e / (&2 * (&1 + abs B)) * abs (sum (1..N) x) + abs (sum (1..N) y)) *
           &0)
          sequentially
          ==> eventually (\x. abs (sum (1..x) y / z x) < e) sequentially [sufficient14] by REWRITE_TAC [REAL_MUL_RZERO; tendsto_real; REAL_SUB_RZERO], sufficient15;
          (forall c. ((\x. c * (\n. inv (z n)) x) ---> c * &0) sequentially)
          ==> eventually (\x. abs (sum (1..x) y / z x) < e) sequentially [sufficient13] by DISCH_THEN
            ((o) MP_TAC
               (SPEC
                  `e / (&2 * (&1 + abs B)) * abs(sum(1..N) x) + abs(sum(1..N) y)`)), part, part2, part3, part4, hyp2, given_fact, sufficient14;
          ((\n. inv (z n)) ---> &0) sequentially
          ==> eventually (\x. abs (sum (1..x) y / z x) < e) sequentially [sufficient12] by DISCH_THEN ((o) MP_TAC (MATCH_MP REALLIM_LMUL)), part, part2, part3, part4, hyp2, given_fact, sufficient13;
        qed by MP_TAC (ASSUME `((\n. inv (z n)) ---> &0) sequentially`), part, part2, part3, part4, hyp2, given_fact, sufficient12;
        (exists N.
             forall n.
                 N <= n
                 ==> (\x'.
                          abs (y x' / x x' - &0) < e / (&2 * (&1 + abs B)) /\
                          &0 < x x' /\
                          &0 < y x' /\
                          &0 < z x')
                     n)
        ==> eventually (\x. abs (sum (1..x) y / z x - &0) < e) sequentially [sufficient10] by REWRITE_TAC [REAL_SUB_RZERO], sufficient11;
        eventually
        (\x'.
             abs (y x' / x x' - &0) < e / (&2 * (&1 + abs B)) /\
             &0 < x x' /\
             &0 < y x' /\
             &0 < z x')
        sequentially
        ==> eventually (\x. abs (sum (1..x) y / z x - &0) < e) sequentially [sufficient9] by GEN_REWRITE_TAC LAND_CONV [EVENTUALLY_SEQUENTIALLY], part, part2, part3, part4, hyp2, sufficient10;
      qed by REWRITE_TAC [REAL_HALF; IMP_IMP; GSYM EVENTUALLY_AND], sufficient9;
      (&0 < e / (&2 * (&1 + abs B))
       ==> eventually (\x'. abs (y x' / x x' - &0) < e / (&2 * (&1 + abs B)))
           sequentially)
      ==> eventually (\n. &0 < x n /\ &0 < y n /\ &0 < z n) sequentially
      ==> eventually (\x. abs (sum (1..x) y / z x - &0) < e) sequentially [sufficient7] by ANTS_TAC, part, part2, part3, part4, hyp2, first, second;
      (forall e.
           &0 < e
           ==> eventually (\x'. abs (y x' / x x' - &0) < e) sequentially)
      ==> eventually (\n. &0 < x n /\ &0 < y n /\ &0 < z n) sequentially
      ==> eventually (\x. abs (sum (1..x) y / z x - &0) < e) sequentially [sufficient6] by DISCH_THEN ((o) MP_TAC (SPEC `e / (&2 * (&1 + abs B))`)), part, part2, part3, part4, hyp2, sufficient7;
      ((\n. y n / x n) ---> &0) sequentially
      ==> eventually (\n. &0 < x n /\ &0 < y n /\ &0 < z n) sequentially
      ==> eventually (\x. abs (sum (1..x) y / z x - &0) < e) sequentially [sufficient5] by REWRITE_TAC [tendsto_real], sufficient6;
      eventually (\n. &0 < x n /\ &0 < y n /\ &0 < z n) sequentially
      ==> eventually (\x. abs (sum (1..x) y / z x - &0) < e) sequentially [sufficient4] by MP_TAC (ASSUME `((\n. y n / x n) ---> &0) sequentially`), part, part2, part3, part4, hyp2, sufficient5;
    qed by MP_TAC
      (ASSUME
         `eventually (\n. &0 < x n /\ &0 < y n /\ &0 < z n) sequentially`), part, part2, part3, part4, hyp2, sufficient4;
  qed by REWRITE_TAC [tendsto_real], sufficient3;
  forall x y z B.
      ((eventually (\x'. (&0 < x x' /\ &0 < y x') /\ &0 < z x')
        sequentially /\
        ((\n. inv (z n)) ---> &0) sequentially) /\
       eventually (\n. abs (sum (1..n) x / z n) <= B) sequentially) /\
      ((\n. y n / x n) ---> &0) sequentially
      ==> ((\n. sum (1..n) y / z n) ---> &0) sequentially [sufficient] by REWRITE_TAC [GSYM CONJ_ASSOC], sufficient2;
qed by REWRITE_TAC [CONJ_ASSOC; GSYM EVENTUALLY_AND], sufficient;
|miz}));;

let REALLIM_MUL_SERIES_LIM = Miz3_inline.prove
 (`!x y z l.
        eventually (\n. &0 < x n) sequentially /\
        eventually (\n. &0 < y n) sequentially /\
        eventually (\n. &0 < z n) sequentially /\
        ((\n. inv(z n)) ---> &0) sequentially /\
        ((\n. sum (1..n) x / z(n)) ---> l) sequentially /\
        ((\n. y(n) / x(n)) ---> &0) sequentially
        ==> ((\n. sum (1..n) y / z(n)) ---> &0) sequentially`,
  ("@binding:100/pnt.ml:3912:4:REALLIM_MUL_SERIES_LIM:0", {miz|forall x y z l.
    eventually (\n. &0 < x n) sequentially /\
    eventually (\n. &0 < y n) sequentially /\
    eventually (\n. &0 < z n) sequentially /\
    ((\n. inv (z n)) ---> &0) sequentially /\
    ((\n. sum (1..n) x / z n) ---> l) sequentially /\
    ((\n. y n / x n) ---> &0) sequentially
    ==> ((\n. sum (1..n) y / z n) ---> &0) sequentially
proof
  let x y z be num->real;
  let l be real;
  assume eventually (\n. &0 < x n) sequentially /\
  eventually (\n. &0 < y n) sequentially /\
  eventually (\n. &0 < z n) sequentially /\
  ((\n. inv (z n)) ---> &0) sequentially /\
  ((\n. sum (1..n) x / z n) ---> l) sequentially /\
  ((\n. y n / x n) ---> &0) sequentially [hyp];
  eventually (\n. &0 < x n) sequentially [part] by MESON_TAC, hyp;
  eventually (\n. &0 < y n) sequentially [part2] by MESON_TAC, hyp;
  eventually (\n. &0 < z n) sequentially [part3] by MESON_TAC, hyp;
  ((\n. inv (z n)) ---> &0) sequentially [part4] by MESON_TAC, hyp;
  ((\n. sum (1..n) x / z n) ---> l) sequentially [part5] by MESON_TAC, hyp;
  ((\n. y n / x n) ---> &0) sequentially [part6] by MESON_TAC, hyp;
  forall B.
      (forall x'.
           x' IN IMAGE (\n. sum (1..n) x / z n) (:num) ==> abs x' <= B)
      ==> eventually (\n. &0 < x n) sequentially /\
          eventually (\n. &0 < y n) sequentially /\
          eventually (\n. &0 < z n) sequentially /\
          ((\n. inv (z n)) ---> &0) sequentially /\
          eventually (\n. abs (sum (1..n) x / z n) <= B) sequentially /\
          ((\n. y n / x n) ---> &0) sequentially [sufficient5] by ASM_SIMP_TAC [ALWAYS_EVENTUALLY; FORALL_IN_IMAGE; IN_UNIV], part, part2, part3, part4, part5, part6;
  (exists B.
       forall x'.
           x' IN IMAGE (\n. sum (1..n) x / z n) (:num) ==> abs x' <= B)
  ==> (exists B.
           eventually (\n. &0 < x n) sequentially /\
           eventually (\n. &0 < y n) sequentially /\
           eventually (\n. &0 < z n) sequentially /\
           ((\n. inv (z n)) ---> &0) sequentially /\
           eventually (\n. abs (sum (1..n) x / z n) <= B) sequentially /\
           ((\n. y n / x n) ---> &0) sequentially) [sufficient4] by MATCH_MP_TAC MONO_EXISTS, sufficient5;
  real_bounded (IMAGE (\n. sum (1..n) x / z n) (:num))
  ==> (exists B.
           eventually (\n. &0 < x n) sequentially /\
           eventually (\n. &0 < y n) sequentially /\
           eventually (\n. &0 < z n) sequentially /\
           ((\n. inv (z n)) ---> &0) sequentially /\
           eventually (\n. abs (sum (1..n) x / z n) <= B) sequentially /\
           ((\n. y n / x n) ---> &0) sequentially) [sufficient3] by REWRITE_TAC [real_bounded], sufficient4;
  exists B.
      eventually (\n. &0 < x n) sequentially /\
      eventually (\n. &0 < y n) sequentially /\
      eventually (\n. &0 < z n) sequentially /\
      ((\n. inv (z n)) ---> &0) sequentially /\
      eventually (\n. abs (sum (1..n) x / z n) <= B) sequentially /\
      ((\n. y n / x n) ---> &0) sequentially [sufficient2] by MP_TAC
    (MATCH_MP REAL_CONVERGENT_IMP_BOUNDED
       (ASSUME `((\n. sum (1..n) x / z n) ---> l) sequentially`)), part, part2, part3, part4, part5, part6, sufficient3;
  exists x B.
      eventually (\n. &0 < x n) sequentially /\
      eventually (\n. &0 < y n) sequentially /\
      eventually (\n. &0 < z n) sequentially /\
      ((\n. inv (z n)) ---> &0) sequentially /\
      eventually (\n. abs (sum (1..n) x / z n) <= B) sequentially /\
      ((\n. y n / x n) ---> &0) sequentially [sufficient] by EXISTS_TAC `x:num->real`, part, part2, part3, part4, part5, part6, sufficient2;
qed by MATCH_MP_TAC REALLIM_MUL_SERIES, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Finally, the Prime Number Theorem!                                        *)
(* ------------------------------------------------------------------------- *)

let PNT = prove
 (`((\n. &(CARD {p | prime p /\ p <= n}) / (&n / log(&n)))
    ---> &1) sequentially`,
  REWRITE_TAC[PNT_PARTIAL_SUMMATION] THEN
  REWRITE_TAC[SUM_PARTIAL_PRE] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; SUB_REFL; CONJUNCT1 LE] THEN
  SUBGOAL_THEN `{p | prime p /\ p = 0} = {}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    MESON_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_CLAUSES; REAL_MUL_RZERO; REAL_SUB_RZERO] THEN
  MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC
   `\n. ((&n + &1) / log(&n + &1) *
         sum {p | prime p /\ p <= n} (\p. log(&p) / &p) -
         sum (1..n)
         (\k. sum {p | prime p /\ p <= k} (\p. log(&p) / &p) *
              ((&k + &1) / log(&k + &1) - &k / log(&k)))) / (&n / log(&n))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `1` THEN SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC REALLIM_TRANSFORM THEN
  EXISTS_TAC
   `\n. ((&n + &1) / log(&n + &1) * log(&n) -
         sum (1..n)
         (\k. log(&k) * ((&k + &1) / log(&k + &1) - &k / log(&k)))) /
        (&n / log(&n))` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_ARITH
     `(a * x - s) / b - (a * x' - s') / b:real =
      ((s' - s) - (x' - x) * a) / b`] THEN
    REWRITE_TAC[GSYM SUM_SUB_NUMSEG; GSYM REAL_SUB_RDISTRIB] THEN
    REWRITE_TAC[REAL_OF_NUM_ADD] THEN
    MATCH_MP_TAC SUM_PARTIAL_LIMIT_ALT THEN
    EXISTS_TAC `&1` THEN ONCE_REWRITE_TAC[SWAP_EXISTS_THM] THEN
    EXISTS_TAC `16` THEN REWRITE_TAC[RIGHT_EXISTS_AND_THM] THEN
    REWRITE_TAC[MERTENS_LIMIT] THEN REWRITE_TAC[REAL_INV_DIV] THEN
    SIMP_TAC[REAL_LT_DIV; LOG_POS_LT; REAL_OF_NUM_LT;
             ARITH_RULE `16 <= n ==> 0 < n /\ 1 < n`] THEN
    REWRITE_TAC[REALLIM_LOG_OVER_N] THEN CONJ_TAC THENL
     [ALL_TAC;
      MP_TAC(CONJ REALLIM_LOG_OVER_LOG1 (SPEC `&1` REALLIM_NA_OVER_N)) THEN
      DISCH_THEN(MP_TAC o MATCH_MP REALLIM_MUL) THEN
      REWRITE_TAC[REAL_MUL_LID] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_ADD_ASSOC] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN MATCH_MP_TAC EQ_IMP THEN
      AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; real_div; REAL_INV_MUL; REAL_INV_INV] THEN
      REWRITE_TAC[REAL_MUL_AC]] THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`\z. z / clog z`; `\z. inv(clog z) - inv(clog z) pow 2`;
                  `Cx(&n)`; `Cx(&n + &1)`]
                COMPLEX_MVT_LINE) THEN
    REWRITE_TAC[IN_SEGMENT_CX_GEN] THEN
    REWRITE_TAC[REAL_ARITH `~(n + &1 <= x /\ x <= n)`] THEN ANTS_TAC THENL
     [X_GEN_TAC `z:complex` THEN STRIP_TAC THEN COMPLEX_DIFF_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[GSYM REAL_OF_NUM_LE]) THEN
      REWRITE_TAC[GSYM CONJ_ASSOC] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(TAUT `(a ==> b) /\ a ==> a /\ b`) THEN CONJ_TAC THENL
       [SUBGOAL_THEN `~(z = Cx(&0))` MP_TAC THENL
         [ALL_TAC; CONV_TAC COMPLEX_FIELD] THEN
        REWRITE_TAC[COMPLEX_EQ; RE_CX; IM_CX] THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `&0 < Re z` ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM real]) THEN
      REWRITE_TAC[REAL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[GSYM CX_LOG; REAL_ARITH `&16 <= x ==> &0 < x`] THEN
      REWRITE_TAC[CX_INJ] THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
      MATCH_MP_TAC LOG_POS_LT THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:complex`
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC)) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM real]) THEN
    REWRITE_TAC[REAL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `&0 < Re z /\ &0 < &n /\ &0 < &n + &1` STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[GSYM REAL_OF_NUM_LE]) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM CX_LOG; GSYM CX_POW; GSYM CX_INV; GSYM CX_SUB;
                 GSYM CX_DIV; RE_CX; GSYM CX_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_SUB_LE] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD; REAL_ADD_SUB; REAL_MUL_RID] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[REAL_SUB_LE] THEN
    REWRITE_TAC[REAL_ARITH `x pow 2 <= x <=> x * x <= x * &1`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_LE_INV_EQ] THEN MATCH_MP_TAC LOG_POS THEN
      RULE_ASSUM_TAC(REWRITE_RULE[GSYM REAL_OF_NUM_LE]) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_INV_LE_1 THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&4 * log(&2)` THEN
    CONJ_TAC THENL [MP_TAC LOG_2_BOUNDS THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[GSYM LOG_POW; REAL_OF_NUM_LT; ARITH] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM REAL_OF_NUM_LE]) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_OF_NUM_ADD] THEN ONCE_REWRITE_TAC[SUM_PARTIAL_SUC] THEN
  MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC
   `\n. ((&n + &1) / log(&n + &1) * (log(&n) - log(&n + &1)) +
         sum(1..n) (\k. (&k + &1) / log(&k + &1) *
                        (log(&k + &1) - log(&k)))) / (&n / log(&n))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `1` THEN
    SIMP_TAC[REAL_OF_NUM_ADD; LOG_1; REAL_MUL_LZERO; REAL_SUB_RZERO] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_SEQ_OFFSET_REV THEN EXISTS_TAC `1` THEN
  REWRITE_TAC[GSYM ADD1; SUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC i`] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_SUC; GSYM REAL_OF_NUM_ADD] THEN
  REWRITE_TAC[REAL_ARITH `a * (x - y) + s + a * (y - x):real = s`] THEN
  MATCH_MP_TAC REALLIM_TRANSFORM THEN
  EXISTS_TAC
   `\n. sum(1..n) (\k. &1 / log(&k + &1) - &1 / log(&k + &1) pow 2) /
        ((&n + &1) / log(&n + &1))` THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `b /\ (b ==> a) ==> a /\ b`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC REALLIM_TRANSFORM_STRADDLE THEN
    EXISTS_TAC `\n. ((&n + &2) / log (&n + &2) +
                   (sum(1..15) (\k. &1 / log(&k + &1) - &1 / log(&k + &1) pow 2) -
                      &17 / log (&17))) / ((&n + &1) / log (&n + &1))` THEN
    EXISTS_TAC `\n.  ((&n + &1) / log(&n + &1) +
                (sum(1..15) (\k. &1 / log(&k + &1) - &1 / log(&k + &1) pow 2) -
                      &16 / log (&16))) / ((&n + &1) / log (&n + &1))` THEN
    MP_TAC(GEN `n:num` (ISPECL
     [`\z. Cx(&1) / clog(z + Cx(&1)) - Cx(&1) / (clog(z + Cx(&1))) pow 2`;
      `\z. (z + Cx(&1)) / clog(z + Cx(&1))`;
      `16`; `n:num`]
     SUM_INTEGRAL_BOUNDS_DECREASING)) THEN
    MATCH_MP_TAC(MESON[]
     `(!n. P n ==> Q n) /\ ((!n. P n ==> R n) ==> s)
      ==> (!n. P n /\ Q n ==> R n) ==> s`) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN DISCH_TAC THEN CONJ_TAC THENL
       [X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_SEGMENT_CX_GEN] THEN
        RULE_ASSUM_TAC(REWRITE_RULE[GSYM REAL_OF_NUM_LE]) THEN
        STRIP_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
        COMPLEX_DIFF_TAC THEN
        REWRITE_TAC[RE_ADD; RE_CX; GSYM CONJ_ASSOC] THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC(TAUT `(a ==> b) /\ a ==> a /\ b`) THEN CONJ_TAC THENL
         [SUBGOAL_THEN `~(z + Cx(&1) = Cx(&0))` MP_TAC THENL
           [ALL_TAC; CONV_TAC COMPLEX_FIELD] THEN
          DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN SIMP_TAC[RE_ADD; RE_CX] THEN
          ASM_REAL_ARITH_TAC;
          ALL_TAC] THEN
        FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM real]) THEN
        REWRITE_TAC[REAL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        ASM_SIMP_TAC[GSYM CX_ADD; GSYM CX_LOG; RE_CX; REAL_CX;
                     REAL_ARITH `&15 <= z ==> &0 < z + &1`; CX_INJ] THEN
        MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC LOG_POS_LT THEN
        ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `&15 <= y` ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[GSYM CX_ADD; GSYM CX_LOG; RE_CX;
                   REAL_ARITH `&15 <= x ==> &0 < x + &1`] THEN
      REWRITE_TAC[GSYM CX_DIV; GSYM CX_SUB; RE_CX; GSYM CX_POW] THEN
      REWRITE_TAC[real_div; REAL_MUL_LID; GSYM REAL_POW_INV] THEN
      REWRITE_TAC[REAL_ARITH
       `x - x pow 2 <= y - y pow 2 <=>
          (x + y) * (y - x) <= &1 * (y - x)`] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      MATCH_MP_TAC(REAL_ARITH
       `x <= inv(&2) /\ y <= x
        ==> y + x <= &1 /\ &0 <= x - y`) THEN
      CONJ_TAC THEN MATCH_MP_TAC REAL_LE_INV2 THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THENL
       [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&4 * log(&2)` THEN
        CONJ_TAC THENL [MP_TAC LOG_2_BOUNDS THEN REAL_ARITH_TAC; ALL_TAC] THEN
        SIMP_TAC[GSYM LOG_POW; REAL_OF_NUM_LT; ARITH] THEN
        MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC LOG_POS_LT THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    REPEAT STRIP_TAC THENL
     [REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `16` THEN
      X_GEN_TAC `n:num` THEN STRIP_TAC THEN REWRITE_TAC[real_div] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
       [REWRITE_TAC[GSYM real_div];
        REWRITE_TAC[REAL_LE_INV_EQ] THEN MATCH_MP_TAC REAL_LE_MUL THEN
        REWRITE_TAC[REAL_LE_INV_EQ] THEN
        CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC LOG_POS THEN REAL_ARITH_TAC] THEN
      SUBGOAL_THEN `1 <= 15 + 1 /\ 15 <= n` MP_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(fun th ->
        REWRITE_TAC[GSYM(MATCH_MP SUM_COMBINE_R th)]) THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o C MATCH_MP (ASSUME `16 <= n`)) THEN
      REWRITE_TAC[GSYM CX_ADD; REAL_ARITH `(n + &1) + &1 = n + &2`] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN
      ASM_SIMP_TAC[GSYM CX_LOG; REAL_OF_NUM_LT; ARITH;
                   REAL_ARITH `&0 < &n + &1 /\ &0 < &n + &2`] THEN
      REWRITE_TAC[GSYM CX_POW; GSYM CX_DIV; GSYM CX_SUB; RE_CX] THEN
      REAL_ARITH_TAC;
      REWRITE_TAC[real_div] THEN ONCE_REWRITE_TAC[REAL_ADD_RDISTRIB] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_ADD_RID] THEN
      MATCH_MP_TAC REALLIM_ADD THEN CONJ_TAC THENL
       [MP_TAC(CONJ REALLIM_LOG_OVER_LOG1 (SPEC `&1` REALLIM_NA_OVER_N)) THEN
        DISCH_THEN(MP_TAC o MATCH_MP REALLIM_MUL) THEN
        REWRITE_TAC[REAL_MUL_LID] THEN
        DISCH_THEN(MP_TAC o SPEC `1` o MATCH_MP REAL_SEQ_OFFSET) THEN
        REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_ADD_ASSOC] THEN
        CONV_TAC REAL_RAT_REDUCE_CONV THEN MATCH_MP_TAC EQ_IMP THEN
        AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        REWRITE_TAC[FUN_EQ_THM; real_div; REAL_INV_MUL; REAL_INV_INV] THEN
        REWRITE_TAC[REAL_MUL_AC];
        ALL_TAC] THEN
      MATCH_MP_TAC REALLIM_NULL_LMUL THEN
      REWRITE_TAC[GSYM real_div; REAL_INV_DIV] THEN
      MP_TAC(SPEC `1` (MATCH_MP REAL_SEQ_OFFSET REALLIM_LOG_OVER_N)) THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_ADD];
      REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `16` THEN
      X_GEN_TAC `n:num` THEN STRIP_TAC THEN REWRITE_TAC[real_div] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
       [REWRITE_TAC[GSYM real_div];
        REWRITE_TAC[REAL_LE_INV_EQ] THEN MATCH_MP_TAC REAL_LE_MUL THEN
        REWRITE_TAC[REAL_LE_INV_EQ] THEN
        CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC LOG_POS THEN REAL_ARITH_TAC] THEN
      SUBGOAL_THEN `1 <= 15 + 1 /\ 15 <= n` MP_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(fun th ->
        REWRITE_TAC[GSYM(MATCH_MP SUM_COMBINE_R th)]) THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT2 o C MATCH_MP (ASSUME `16 <= n`)) THEN
      REWRITE_TAC[GSYM CX_ADD; REAL_ARITH `(n + &1) + &1 = n + &2`] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN
      ASM_SIMP_TAC[GSYM CX_LOG; REAL_OF_NUM_LT; ARITH;
                   REAL_ARITH `&0 < &n + &1 /\ &0 < &n + &2`] THEN
      REWRITE_TAC[GSYM CX_POW; GSYM CX_DIV; GSYM CX_SUB; RE_CX] THEN
      REAL_ARITH_TAC;
      REWRITE_TAC[real_div] THEN ONCE_REWRITE_TAC[REAL_ADD_RDISTRIB] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_ADD_RID] THEN
      MATCH_MP_TAC REALLIM_ADD THEN CONJ_TAC THENL
       [MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
        EXISTS_TAC `\n:num. &1` THEN REWRITE_TAC[REALLIM_CONST] THEN
        REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `1` THEN
        REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN X_GEN_TAC `n:num` THEN
        REPEAT STRIP_TAC THEN
        SUBGOAL_THEN `&0 < log(&n + &1)` ASSUME_TAC THENL
         [ALL_TAC; POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD] THEN
        MATCH_MP_TAC LOG_POS_LT THEN POP_ASSUM MP_TAC THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC REALLIM_NULL_LMUL THEN
      REWRITE_TAC[GSYM real_div; REAL_INV_DIV] THEN
      MP_TAC(SPEC `1` (MATCH_MP REAL_SEQ_OFFSET REALLIM_LOG_OVER_N)) THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_ADD]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  REWRITE_TAC[real_div] THEN ONCE_REWRITE_TAC[GSYM REAL_SUB_RDISTRIB] THEN
  REWRITE_TAC[GSYM real_div] THEN REWRITE_TAC[GSYM SUM_SUB_NUMSEG] THEN
  MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
  EXISTS_TAC `\n. sum(1..n) (\k. &1 / log(&k + &1) pow 2 +
                                 &2 / (&k * log(&k + &1))) /
                  ((&n + &1) / log(&n + &1))` THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN CONJ_TAC THENL
   [EXISTS_TAC `1` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    REWRITE_TAC[real_div] THEN ONCE_REWRITE_TAC[REAL_ABS_MUL] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_ABS_POS] THEN
    REWRITE_TAC[GSYM real_div] THEN CONJ_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[REAL_INV_DIV; REAL_ARITH `abs x <= x <=> &0 <= x`] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
       [MATCH_MP_TAC LOG_POS; ALL_TAC] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[GSYM REAL_OF_NUM_LE]) THEN
      ASM_REAL_ARITH_TAC] THEN
    MATCH_MP_TAC SUM_ABS_LE THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `m:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= x /\ abs(a - b) <= y ==> abs(a - x - b) <= x + y`) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[real_div; REAL_MUL_LID; REAL_LE_INV_EQ] THEN
      MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC LOG_POS THEN
      REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH
     `&1 / l - m1 / l * x:real = --((m1 * x - &1) / l)`] THEN
    REWRITE_TAC[REAL_ABS_NEG; REAL_ABS_MUL; real_div; REAL_INV_MUL] THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[REAL_ABS_POS] THEN
    ASM_SIMP_TAC[GSYM real_div; ADHOC_BOUND_LEMMA] THEN
    REWRITE_TAC[REAL_ARITH `abs x <= x <=> &0 <= x`; REAL_LE_INV_EQ] THEN
    MATCH_MP_TAC LOG_POS THEN
    REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
  EXISTS_TAC `\n. sum(1..n) (\k. &3 / log(&k + &1) pow 2) /
                  ((&n + &1) / log(&n + &1))` THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN CONJ_TAC THENL
   [EXISTS_TAC `1` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    REWRITE_TAC[real_div] THEN ONCE_REWRITE_TAC[REAL_ABS_MUL] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_ABS_POS] THEN
    REWRITE_TAC[GSYM real_div] THEN CONJ_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[REAL_INV_DIV; REAL_ARITH `abs x <= x <=> &0 <= x`] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
       [MATCH_MP_TAC LOG_POS; ALL_TAC] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[GSYM REAL_OF_NUM_LE]) THEN
      ASM_REAL_ARITH_TAC] THEN
    MATCH_MP_TAC SUM_ABS_LE THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `m:num` THEN STRIP_TAC THEN REWRITE_TAC[real_div] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= y /\ y <= x
      ==> abs(&1 * x + &2 * y) <= &3 * x`) THEN
    SUBGOAL_THEN `&0 < log(&m + &1)` ASSUME_TAC THENL
     [MATCH_MP_TAC LOG_POS_LT THEN
      REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LE_MUL; REAL_POS; REAL_LT_IMP_LE] THEN
    REWRITE_TAC[REAL_POW_2; REAL_INV_MUL] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[REAL_ADD_SYM] THEN MATCH_MP_TAC LOG_LE THEN
    REWRITE_TAC[REAL_POS];
    ALL_TAC] THEN
  REWRITE_TAC[real_div; SUM_LMUL; GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REALLIM_NULL_LMUL THEN REWRITE_TAC[GSYM real_div] THEN
  MATCH_MP_TAC REALLIM_MUL_SERIES_LIM THEN
  MAP_EVERY EXISTS_TAC
   [`\n. &1 / log(&n + &1) - &1 / log(&n + &1) pow 2`; `&1`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `16` THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[real_div; REAL_MUL_LID; REAL_SUB_LT] THEN
    MATCH_MP_TAC REAL_LT_INV2 THEN
    SUBGOAL_THEN `&1 < log(&n + &1)`
     (fun th -> SIMP_TAC[th; REAL_ARITH `&1 < x ==> &0 < x`; REAL_SUB_LT;
             REAL_LT_MUL; REAL_ARITH `x < x pow 2 <=> &0 < x * (x - &1)`]) THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `&4 * log(&2)` THEN
    CONJ_TAC THENL [MP_TAC LOG_2_BOUNDS THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[GSYM LOG_POW; REAL_OF_NUM_LT; ARITH] THEN
    MATCH_MP_TAC LOG_MONO_LT_IMP THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM REAL_OF_NUM_LE]) THEN
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `1` THEN
    SIMP_TAC[REAL_LT_INV_EQ; LOG_POS_LT; REAL_POW_LT;
             REAL_ARITH `&1 <= x ==> &1 < x + &1`; REAL_OF_NUM_LE];
    REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `1` THEN
    SIMP_TAC[REAL_LT_INV_EQ; LOG_POS_LT; REAL_POW_LT;
             REAL_ARITH `&1 <= x ==> &1 < x + &1`; REAL_OF_NUM_LE;
             REAL_LT_DIV; REAL_ARITH `&0 < &n + &1`];
    MP_TAC(SPEC `1` (MATCH_MP REAL_SEQ_OFFSET REALLIM_LOG_OVER_N)) THEN
    REWRITE_TAC[REAL_INV_DIV; GSYM REAL_OF_NUM_ADD];
    ALL_TAC] THEN
  MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
  EXISTS_TAC `\n. &2 / log(&n + &1)` THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[real_div] THEN MATCH_MP_TAC REALLIM_NULL_LMUL THEN
    MP_TAC(SPEC `1` (MATCH_MP REAL_SEQ_OFFSET REALLIM_1_OVER_LOG)) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD]] THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `42` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&2 < log(&n + &1)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `&4 * log(&2)` THEN
    CONJ_TAC THENL [MP_TAC LOG_2_BOUNDS THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[GSYM LOG_POW; REAL_OF_NUM_LT; ARITH] THEN
    MATCH_MP_TAC LOG_MONO_LT_IMP THEN
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM REAL_OF_NUM_LE]) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ABS_INV; REAL_ABS_POW;
               REAL_ARITH `&2 < x ==> abs x = x`] THEN
  REWRITE_TAC[real_div] THEN ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
  ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ; REAL_POW_LT;
               REAL_ARITH `&2 < x ==> &0 < x`] THEN
  ASM_SIMP_TAC[REAL_FIELD
   `&2 < l ==> (inv(l) * &2) * l pow 2 = inv(inv(&2 * l))`] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN REWRITE_TAC[REAL_LT_INV_EQ] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_INV_MUL; real_div; GSYM REAL_POW_INV; REAL_MUL_LID] THEN
  MATCH_MP_TAC(REAL_ARITH
   `l pow 2 <= l / &2
    ==> inv(&2) * l <= abs(l - l pow 2)`) THEN
  REWRITE_TAC[REAL_ARITH `l pow 2 <= l / &2 <=> &0 <= (&1 / &2 - l) * l`] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_INV_EQ] THEN
  ASM_SIMP_TAC[real_div; REAL_MUL_LID; REAL_SUB_LE;
               ARITH_RULE `&2 < x ==> &0 <= x`] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Integer-only version of divstep with d = 2 * delta                        *)
(* ========================================================================= *)

needs "Divstep/divstep.ml";;

(* ------------------------------------------------------------------------- *)
(* A few ad-hoc results about integer 2x2 vectors and matrices.              *)
(* These are analogs of things in Multivariate/vectors.ml but for integers.  *)
(* ------------------------------------------------------------------------- *)

let FORALL_2 = Miz3_inline.prove
 (`!P. (!i. 1 <= i /\ i <= 2 ==> P i) <=> P 1 /\ P 2`,
  ("@binding:Divstep/idivstep.ml:12:4:FORALL_2:0", {miz|forall P. (forall i. 1 <= i /\ i <= 2 ==> P i) <=> P 1 /\ P 2 by MESON_TAC [ARITH_RULE `1 <= i /\ i <= 2 <=> i = 1 \/ i = 2`];
|miz}));;

let VECTOR_2 = Miz3_inline.prove
 (`(vector[x;y]:A^2)$1 = x /\
   (vector[x;y]:A^2)$2 = y`,
  ("@binding:Divstep/idivstep.ml:16:4:VECTOR_2:0", {miz|parameter x y be A;
(vector :(A)list->A^2) [x; y]$1 = x /\
(vector :(A)list->A^2) [x; y]$2 = y by (SIMP_TAC [vector; LAMBDA_BETA; DIMINDEX_2; ARITH; LENGTH; EL] THEN REWRITE_TAC [num_CONV `1`; HD; TL; EL]);
|miz}));;

let ISUM_2 = Miz3_inline.prove
 (`!t. isum(1..2) t = t(1) + t(2)`,
  ("@binding:Divstep/idivstep.ml:22:4:ISUM_2:0", {miz|forall t. isum (1..2) t = t 1 + t 2
proof
  forall t.
      (if 2 = 1 then t 1 + (&0 :int) else t 2 + t 1 + (&0 :int)) =
      t 1 + t 2 [sufficient3] by (CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC);
  forall t. isum {2, 1} t = t 1 + t 2 [sufficient2] by SIMP_TAC [ISUM_CLAUSES; FINITE_RULES; NOT_IN_EMPTY; IN_SING], sufficient3;
  forall t.
      isum (if 1 <= SUC 1 then {SUC 1, 1} else {1}) t = t 1 + t (SUC 1) [sufficient] by CONV_TAC NUM_REDUCE_CONV, sufficient2;
qed by REWRITE_TAC [num_CONV `2`; NUMSEG_CLAUSES; NUMSEG_SING], sufficient;
|miz}));;

let imat_I = define
  `imat_I:int^2^2 = lambda i j. if i = j then &1 else &0`;;

let imat_mul = define
  `(imat_mul:int^2^2->int^2^2->int^2^2) m n =
        lambda i j. isum(1..2) (\k. m$i$k * n$k$j)`;;

let imat_vmul = define
  `(imat_vmul:int^2^2->int^2->int^2) m v =
        lambda i. isum(1..2) (\j. m$i$j * v$j)`;;

let IMAT_I = Miz3_inline.prove
 (`imat_vmul imat_I = I`,
  ("@binding:Divstep/idivstep.ml:40:4:IMAT_I:0", {miz|imat_vmul imat_I = I
proof
  (((!) :(int^2->bool)->bool)
   (\(x :int^2).
    ((((=) :int^2->int^2->bool)
      (((lambda) :(num->int)->int^2)
       (\(i :num).
        (((isum :(num->bool)->(num->int)->int)
          ((((..) :num->num->num->bool)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
           ((NUMERAL :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
         (\(j :num).
          (((int_mul :int->int->int)
            (((($) :int^2->num->int)
              (((($) :int^2^2->num->int^2)
                (((lambda) :(num->int^2)->int^2^2)
                 (\(i :num).
                  (((lambda) :(num->int)->int^2)
                   (\(j :num).
                    ((((COND :bool->int->int->int)
                       ((((=) :num->num->bool) (i :num)) (j :num)))
                      ((int_of_num :num->int)
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                     ((int_of_num :num->int)
                      ((NUMERAL :num->num) (_0 :num))))))))) (i :num)))
             (j :num))) (((($) :int^2->num->int) (x :int^2)) (j :num))))))))
     (x :int^2)))) [sufficient] by (SIMP_TAC [CART_EQ; LAMBDA_BETA; DIMINDEX_2; ARITH; FORALL_2; ISUM_2] THEN INT_ARITH_TAC);
qed by REWRITE_TAC [FUN_EQ_THM; I_THM; imat_vmul; imat_I], sufficient;
|miz}));;

let IMAT_MUL = Miz3_inline.prove
 (`!m1 m2. imat_vmul (imat_mul m1 m2) = imat_vmul m1 o imat_vmul m2`,
  ("@binding:Divstep/idivstep.ml:46:4:IMAT_MUL:0", {miz|forall m1 m2. imat_vmul (imat_mul m1 m2) = imat_vmul m1 o imat_vmul m2
proof
  (((!) :(int^2^2->bool)->bool)
   (\(m1 :int^2^2).
    (((!) :(int^2^2->bool)->bool)
     (\(m2 :int^2^2).
      (((!) :(int^2->bool)->bool)
       (\(x :int^2).
        ((((=) :int^2->int^2->bool)
          (((lambda) :(num->int)->int^2)
           (\(i :num).
            (((isum :(num->bool)->(num->int)->int)
              ((((..) :num->num->num->bool)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
               ((NUMERAL :num->num)
                ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
             (\(j :num).
              (((int_mul :int->int->int)
                (((($) :int^2->num->int)
                  (((($) :int^2^2->num->int^2)
                    (((lambda) :(num->int^2)->int^2^2)
                     (\(i :num).
                      (((lambda) :(num->int)->int^2)
                       (\(j :num).
                        (((isum :(num->bool)->(num->int)->int)
                          ((((..) :num->num->num->bool)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num))))
                           ((NUMERAL :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         (\(k :num).
                          (((int_mul :int->int->int)
                            (((($) :int^2->num->int)
                              (((($) :int^2^2->num->int^2) (m1 :int^2^2))
                               (i :num))) (k :num)))
                           (((($) :int^2->num->int)
                             (((($) :int^2^2->num->int^2) (m2 :int^2^2))
                              (k :num))) (j :num)))))))))) (i :num)))
                 (j :num)))
               (((($) :int^2->num->int) (x :int^2)) (j :num))))))))
         (((lambda) :(num->int)->int^2)
          (\(i :num).
           (((isum :(num->bool)->(num->int)->int)
             ((((..) :num->num->num->bool)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              ((NUMERAL :num->num)
               ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
            (\(j :num).
             (((int_mul :int->int->int)
               (((($) :int^2->num->int)
                 (((($) :int^2^2->num->int^2) (m1 :int^2^2)) (i :num)))
                (j :num)))
              (((($) :int^2->num->int)
                (((lambda) :(num->int)->int^2)
                 (\(i :num).
                  (((isum :(num->bool)->(num->int)->int)
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                   (\(j :num).
                    (((int_mul :int->int->int)
                      (((($) :int^2->num->int)
                        (((($) :int^2^2->num->int^2) (m2 :int^2^2))
                         (i :num))) (j :num)))
                     (((($) :int^2->num->int) (x :int^2)) (j :num))))))))
               (j :num)))))))))))))) [sufficient] by (SIMP_TAC [CART_EQ; LAMBDA_BETA; DIMINDEX_2; ARITH; FORALL_2; ISUM_2] THEN INT_ARITH_TAC);
qed by REWRITE_TAC [FUN_EQ_THM; o_THM; imat_vmul; imat_mul], sufficient;
|miz}));;

let IMAT_MUL_LID = Miz3_inline.prove
 (`!m. imat_mul imat_I m = m`,
  ("@binding:Divstep/idivstep.ml:52:4:IMAT_MUL_LID:0", {miz|forall m. imat_mul imat_I m = m by (SIMP_TAC
  [CART_EQ;
  DIMINDEX_2;
  FORALL_2;
  imat_I;
  LAMBDA_BETA;
  imat_mul;
  ARITH;
  ISUM_2] THEN INT_ARITH_TAC);
|miz}));;

let IMAT_MUL_ASSOC = Miz3_inline.prove
 (`!m1 m2 m3. imat_mul m1 (imat_mul m2 m3) = imat_mul (imat_mul m1 m2) m3`,
  ("@binding:Divstep/idivstep.ml:58:4:IMAT_MUL_ASSOC:0", {miz|forall m1 m2 m3.
    imat_mul m1 (imat_mul m2 m3) = imat_mul (imat_mul m1 m2) m3 by (SIMP_TAC
  [CART_EQ;
  DIMINDEX_2;
  FORALL_2;
  imat_I;
  LAMBDA_BETA;
  imat_mul;
  ARITH;
  ISUM_2] THEN INT_ARITH_TAC);
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A integer-only divstep with d scaled up by a factor of 2. To maintain     *)
(* the connection with "divstep", the initial d should be odd, in which      *)
(* case it stays odd (so the d >= 0 versus d > 0 distinction makes no        *)
(* difference). In practice we assume the iterations start with d = 1,       *)
(* corresponding to the real delta = 1/2 in the canonical "divstep", which   *)
(* seems to give the best bounds.                                            *)
(* ------------------------------------------------------------------------- *)

let idivstep = new_definition
  `idivstep(d:int,f:int,g:int) =
        if d >= &0 /\ g rem &2 = &1
        then &2 - d, g, (g - f) div &2
        else &2 + d, f, (g + (g rem &2) * f) div &2`;;

let IDIVSTEP_STAYS_ODD = Miz3_inline.prove
 (`!d f g d' f' g'.
         d rem &2 = &1 /\ idivstep(d,f,g) = d',f',g' ==> d' rem &2 = &1`,
  ("@binding:Divstep/idivstep.ml:79:4:IDIVSTEP_STAYS_ODD:0", {miz|forall d f g d' f' g'.
    d rem &2 = &1 /\ idivstep (d,f,g) = d',f',g' ==> d' rem &2 = &1
proof
  let d f g d' f' g' be int;
  now [sufficient]
    assume d rem &2 = &1 [hyp];
    thus idivstep (d,f,g) = d',f',g' ==> d' rem &2 = &1
    proof
      (if d >= &0 /\ g rem &2 = &1
       then &2 - d,g,(g - f) div &2
       else &2 + d,f,(g + g rem &2 * f) div &2) =
      d',f',g'
      ==> d' rem &2 = &1 [sufficient2]
      proof
        cases;
        suppose d >= &0 /\ g rem &2 = &1 [case_hyp];
          (&2 rem &2 - d rem &2) rem &2 = &1 [sufficient5] by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), hyp, case_hyp;
          (&2 - d) rem &2 = &1 [sufficient4] by ONCE_REWRITE_TAC [GSYM INT_ADD_REM; GSYM INT_SUB_REM], sufficient5;
          &2 - d = d' /\ g = f' /\ (g - f) div &2 = g' ==> d' rem &2 = &1 [sufficient3] by DISCH_THEN (fun th -> REWRITE_TAC [GSYM th]), hyp, case_hyp, sufficient4;
          &2 - d,g,(g - f) div &2 = d',f',g' ==> d' rem &2 = &1 [reduced] by ASM_REWRITE_TAC [PAIR_EQ], hyp, case_hyp, sufficient3;
        qed by REWRITE_TAC, case_hyp, reduced;
        suppose ~(d >= &0 /\ g rem &2 = &1) [case_hyp2];
          (&2 rem &2 + d rem &2) rem &2 = &1 [sufficient8] by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), hyp, case_hyp2;
          (&2 + d) rem &2 = &1 [sufficient7] by ONCE_REWRITE_TAC [GSYM INT_ADD_REM; GSYM INT_SUB_REM], sufficient8;
          &2 + d = d' /\ f = f' /\ (g + g rem &2 * f) div &2 = g'
          ==> d' rem &2 = &1 [sufficient6] by DISCH_THEN (fun th -> REWRITE_TAC [GSYM th]), hyp, case_hyp2, sufficient7;
          &2 + d,f,(g + g rem &2 * f) div &2 = d',f',g' ==> d' rem &2 = &1 [reduced2] by ASM_REWRITE_TAC [PAIR_EQ], hyp, case_hyp2, sufficient6;
        qed by REWRITE_TAC, case_hyp2, reduced2;
      end;
    qed by REWRITE_TAC [idivstep], sufficient2;
  end;
qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), sufficient;
|miz}));;

let IDIVSTEP_STAYS_ZERO = Miz3_inline.prove
 (`!d f g d' f' g'.
         g = &0 /\ idivstep(d,f,g) = d',f',g' ==> g' = &0`,
  ("@binding:Divstep/idivstep.ml:88:4:IDIVSTEP_STAYS_ZERO:0", {miz|forall d f g d' f' g'.
    g = &0 /\ idivstep (d,f,g) = d',f',g' ==> g' = &0
proof
  let d f g d' f' g' be int;
  now [sufficient]
    assume g = &0 [hyp];
    thus idivstep (d,f,g) = d',f',g' ==> g' = &0
    proof
      &2 + d,f,(&0 + &0 * f) div &2 = d',f',g' ==> g' = &0 [sufficient3] by (REWRITE_TAC [PAIR_EQ; INT_MUL_LZERO] THEN INT_ARITH_TAC), hyp;
      (if d >= &0 /\ &0 rem &2 = &1
       then &2 - d,&0,(&0 - f) div &2
       else &2 + d,f,(&0 + &0 rem &2 * f) div &2) =
      d',f',g'
      ==> g' = &0 [sufficient2] by CONV_TAC INT_REDUCE_CONV, hyp, sufficient3;
    qed by ASM_REWRITE_TAC [idivstep], hyp, sufficient2;
  end;
qed by DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC), sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Iterated and componentwise versions of idivstep                           *)
(* ------------------------------------------------------------------------- *)

let divstep_d = define
 `divstep_d n t = FST(ITER n idivstep t)`;;

let divstep_f = define
 `divstep_f n t = FST(SND(ITER n idivstep t))`;;

let divstep_g = define
 `divstep_g n t = SND(SND(ITER n idivstep t))`;;

let DIVSTEP_DFG = Miz3_inline.prove
 (`(divstep_d n t,divstep_f n t,divstep_g n t) = ITER n idivstep t`,
  ("@binding:Divstep/idivstep.ml:108:4:DIVSTEP_DFG:0", {miz|parameter n be num;
parameter t be int#int#int;
divstep_d n t,divstep_f n t,divstep_g n t = ITER n idivstep t by REWRITE_TAC [divstep_d; divstep_f; divstep_g];
|miz}));;

let DIVSTEP_D = Miz3_inline.prove
 (`divstep_d 0 (d,f,g) = d /\
   divstep_d (SUC n) t =
   if divstep_d n t >= &0 /\ divstep_g n t rem &2 = &1
   then &2 - divstep_d n t else &2 + divstep_d n t`,
  ("@binding:Divstep/idivstep.ml:112:4:DIVSTEP_D:0", {miz|parameter f g d be int;
parameter n be num;
parameter t be int#int#int;
divstep_d 0 (d,f,g) = d /\
divstep_d (SUC n) t =
(if divstep_d n t >= &0 /\ divstep_g n t rem &2 = &1
 then &2 - divstep_d n t
 else &2 + divstep_d n t)
proof
  forall p1 p1' p2.
      FST
      (if p1 >= (&0 :int) /\ p2 rem &2 = &1
       then &2 - p1,p2,(p2 - p1') div &2
       else &2 + p1,p1',(p2 + p2 rem &2 * p1') div &2) =
      (if p1 >= (&0 :int) /\ p2 rem &2 = &1 then &2 - p1 else &2 + p1) [sufficient3]
  proof
    let p1 p1' p2 be int;
    cases;
    suppose p1 >= &0 /\ p2 rem &2 = &1 [case_hyp];
    qed by REWRITE_TAC, case_hyp;
    suppose ~(p1 >= &0 /\ p2 rem &2 = &1) [case_hyp2];
    qed by REWRITE_TAC, case_hyp2;
  end;
  forall p.
      FST (idivstep p) =
      (if FST p >= &0 /\ SND (SND p) rem &2 = &1
       then &2 - FST p
       else &2 + FST p) [sufficient2] by REWRITE_TAC [FORALL_PAIR_THM; idivstep], sufficient3;
  FST (idivstep (ITER n idivstep t)) =
  (if FST (ITER n idivstep t) >= &0 /\
      SND (SND (ITER n idivstep t)) rem &2 = &1
   then &2 - FST (ITER n idivstep t)
   else &2 + FST (ITER n idivstep t)) [sufficient] by SPEC_TAC (`ITER n idivstep t`, `p:int#int#int`), sufficient2;
qed by REWRITE_TAC [ITER; divstep_d; divstep_g], sufficient;
|miz}));;

let DIVSTEP_F = Miz3_inline.prove
 (`divstep_f 0 (d,f,g) = f /\
   divstep_f (SUC n) t =
   if divstep_d n t >= &0 /\ divstep_g n t rem &2 = &1
   then divstep_g n t else divstep_f n t`,
  ("@binding:Divstep/idivstep.ml:122:4:DIVSTEP_F:0", {miz|parameter d g f be int;
parameter n be num;
parameter t be int#int#int;
divstep_f 0 (d,f,g) = f /\
divstep_f (SUC n) t =
(if divstep_d n t >= &0 /\ divstep_g n t rem &2 = &1
 then divstep_g n t
 else divstep_f n t)
proof
  forall p1 p1' p2.
      FST
      (SND
      (if p1 >= (&0 :int) /\ p2 rem &2 = &1
       then &2 - p1,p2,(p2 - p1') div &2
       else &2 + p1,p1',(p2 + p2 rem &2 * p1') div &2)) =
      (if p1 >= (&0 :int) /\ p2 rem &2 = &1 then p2 else p1') [sufficient3]
  proof
    let p1 p1' p2 be int;
    cases;
    suppose p1 >= &0 /\ p2 rem &2 = &1 [case_hyp];
    qed by REWRITE_TAC, case_hyp;
    suppose ~(p1 >= &0 /\ p2 rem &2 = &1) [case_hyp2];
    qed by REWRITE_TAC, case_hyp2;
  end;
  forall p.
      FST (SND (idivstep p)) =
      (if FST p >= &0 /\ SND (SND p) rem &2 = &1
       then SND (SND p)
       else FST (SND p)) [sufficient2] by REWRITE_TAC [FORALL_PAIR_THM; idivstep], sufficient3;
  FST (SND (idivstep (ITER n idivstep t))) =
  (if FST (ITER n idivstep t) >= &0 /\
      SND (SND (ITER n idivstep t)) rem &2 = &1
   then SND (SND (ITER n idivstep t))
   else FST (SND (ITER n idivstep t))) [sufficient] by SPEC_TAC (`ITER n idivstep t`, `p:int#int#int`), sufficient2;
qed by REWRITE_TAC [ITER; divstep_d; divstep_f; divstep_g], sufficient;
|miz}));;

let DIVSTEP_G = Miz3_inline.prove
 (`divstep_g 0 (d,f,g) = g /\
   divstep_g (SUC n) t =
   if divstep_d n t >= &0 /\ divstep_g n t rem &2 = &1
   then (divstep_g n t - divstep_f n t) div &2
   else (divstep_g n t + divstep_g n t rem &2 * divstep_f n t) div &2`,
  ("@binding:Divstep/idivstep.ml:132:4:DIVSTEP_G:0", {miz|parameter d f g be int;
parameter n be num;
parameter t be int#int#int;
divstep_g 0 (d,f,g) = g /\
divstep_g (SUC n) t =
(if divstep_d n t >= &0 /\ divstep_g n t rem &2 = &1
 then (divstep_g n t - divstep_f n t) div &2
 else (divstep_g n t + divstep_g n t rem &2 * divstep_f n t) div &2)
proof
  forall p1 p1' p2.
      SND
      (SND
      (if p1 >= (&0 :int) /\ p2 rem &2 = &1
       then &2 - p1,p2,(p2 - p1') div &2
       else &2 + p1,p1',(p2 + p2 rem &2 * p1') div &2)) =
      (if p1 >= (&0 :int) /\ p2 rem &2 = &1
       then (p2 - p1') div &2
       else (p2 + p2 rem &2 * p1') div &2) [sufficient3]
  proof
    let p1 p1' p2 be int;
    cases;
    suppose p1 >= &0 /\ p2 rem &2 = &1 [case_hyp];
    qed by REWRITE_TAC, case_hyp;
    suppose ~(p1 >= &0 /\ p2 rem &2 = &1) [case_hyp2];
    qed by REWRITE_TAC, case_hyp2;
  end;
  forall p.
      SND (SND (idivstep p)) =
      (if FST p >= &0 /\ SND (SND p) rem &2 = &1
       then (SND (SND p) - FST (SND p)) div &2
       else (SND (SND p) + SND (SND p) rem &2 * FST (SND p)) div &2) [sufficient2] by REWRITE_TAC [FORALL_PAIR_THM; idivstep], sufficient3;
  SND (SND (idivstep (ITER n idivstep t))) =
  (if FST (ITER n idivstep t) >= &0 /\
      SND (SND (ITER n idivstep t)) rem &2 = &1
   then (SND (SND (ITER n idivstep t)) - FST (SND (ITER n idivstep t))) div
        &2
   else (SND (SND (ITER n idivstep t)) +
         SND (SND (ITER n idivstep t)) rem &2 *
         FST (SND (ITER n idivstep t))) div
        &2) [sufficient] by SPEC_TAC (`ITER n idivstep t`, `p:int#int#int`), sufficient2;
qed by REWRITE_TAC [ITER; divstep_d; divstep_f; divstep_g], sufficient;
|miz}));;

let DIVSTEP_DFG_ADD = Miz3_inline.prove
 (`divstep_d (m + n) t =
   divstep_d m (divstep_d n t,divstep_f n t,divstep_g n t) /\
   divstep_f (m + n) t =
   divstep_f m (divstep_d n t,divstep_f n t,divstep_g n t) /\
   divstep_g (m + n) t =
   divstep_g m (divstep_d n t,divstep_f n t,divstep_g n t)`,
  ("@binding:Divstep/idivstep.ml:143:4:DIVSTEP_DFG_ADD:0", {miz|parameter m n be num;
parameter t be int#int#int;
divstep_d (m + n) t =
divstep_d m (divstep_d n t,divstep_f n t,divstep_g n t) /\
divstep_f (m + n) t =
divstep_f m (divstep_d n t,divstep_f n t,divstep_g n t) /\
divstep_g (m + n) t =
divstep_g m (divstep_d n t,divstep_f n t,divstep_g n t) by REWRITE_TAC [divstep_d; divstep_f; divstep_g; GSYM PAIR_EQ; ITER_ADD];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The basic invariance and bound properties, often similar to pure divstep. *)
(* ------------------------------------------------------------------------- *)

let DIVSTEP_D_PARITY = Miz3_inline.prove
 (`!n d f g. divstep_d n (d,f,g) rem &2 = d rem &2`,
  ("@binding:Divstep/idivstep.ml:157:4:DIVSTEP_D_PARITY:0", {miz|forall n d f g. divstep_d n (d,f,g) rem &2 = d rem &2
proof
  forall d f g. &2 divides divstep_d 0 (d,f,g) <=> &2 divides d [base] by REWRITE_TAC [DIVSTEP_D];
  now [step]
    let n be num;
    assume forall d f g. &2 divides divstep_d n (d,f,g) <=> &2 divides d [hyp];
    thus forall d f g. &2 divides divstep_d (SUC n) (d,f,g) <=> &2 divides d
    proof
      forall d f g.
          &2 divides
          (if divstep_d n (d,f,g) >= &0 /\ divstep_g n (d,f,g) rem &2 = &1
           then &2 - divstep_d n (d,f,g)
           else &2 + divstep_d n (d,f,g)) <=>
          &2 divides d [sufficient2]
      proof
        let d f g be int;
        cases;
        suppose divstep_d n (d,f,g) >= &0 /\ divstep_g n (d,f,g) rem &2 = &1 [case_hyp];
          &2 divides &2 - divstep_d n (d,f,g) <=> &2 divides d [reduced] by (REWRITE_TAC
            [INTEGER_RULE `p divides (p - x:int) <=> p divides x`] THEN ASM_REWRITE_TAC []), hyp, case_hyp;
        qed by REWRITE_TAC, case_hyp, reduced;
        suppose ~(divstep_d n (d,f,g) >= &0 /\ divstep_g n (d,f,g) rem &2 = &1) [case_hyp2];
          &2 divides divstep_d n (d,f,g) <=> &2 divides d [sufficient3] by ASM_REWRITE_TAC [], hyp;
          &2 divides &2 + divstep_d n (d,f,g) <=> &2 divides d [reduced2] by REWRITE_TAC
            [INTEGER_RULE `p divides (p + x:int) <=> p divides x`], sufficient3;
        qed by REWRITE_TAC, case_hyp2, reduced2;
      end;
    qed by REWRITE_TAC [DIVSTEP_D], sufficient2;
  end;
  forall n d f g. &2 divides divstep_d n (d,f,g) <=> &2 divides d [sufficient] by INDUCT_TAC, base, step;
qed by REWRITE_TAC
  [MESON [INT_REM_2_DIVIDES; INT_REDUCE_CONV `&1:int = &0`]
     `x rem &2 = y rem &2 <=> (&2 divides x <=> &2 divides y)`], sufficient;
|miz}));;

let DIVSTEP_D_BOUND = Miz3_inline.prove
 (`!n d f g. abs(abs(divstep_d n (d,f,g)) - abs(d)) <= &2 * &n`,
  ("@binding:Divstep/idivstep.ml:167:4:DIVSTEP_D_BOUND:0", {miz|forall n d f g. abs (abs (divstep_d n (d,f,g)) - abs d) <= &2 * &n
proof
  now [sufficient]
    let f g d be int;
    thus forall n. abs (abs (divstep_d n (d,f,g)) - abs d) <= &2 * &n
    proof
      abs (abs (divstep_d 0 (d,f,g)) - abs d) <= &2 * &0 [base]
      proof
        abs (abs d - abs d) <= &2 * &0 [sufficient2] by ASM_INT_ARITH_TAC;
      qed by ASM_REWRITE_TAC [DIVSTEP_D; GSYM INT_OF_NUM_SUC], sufficient2;
      now [step]
        let n be num;
        assume abs (abs (divstep_d n (d,f,g)) - abs d) <= &2 * &n [hyp];
        thus abs (abs (divstep_d (SUC n) (d,f,g)) - abs d) <= &2 * &(SUC n) by (ASM_REWRITE_TAC [DIVSTEP_D; GSYM INT_OF_NUM_SUC] THEN ASM_INT_ARITH_TAC), hyp;
      end;
    qed by INDUCT_TAC, base, step;
  end;
qed by REPLICATE_TAC 3 (then_ (GEN_REWRITE_TAC I [SWAP_FORALL_THM]) GEN_TAC), sufficient;
|miz}));;

let DIVSTEP_F_ODD = Miz3_inline.prove
 (`!n d f g. f rem &2 = &1 ==> divstep_f n (d,f,g) rem &2 = &1`,
  ("@binding:Divstep/idivstep.ml:173:4:DIVSTEP_F_ODD:0", {miz|forall n d f g. f rem &2 = &1 ==> divstep_f n (d,f,g) rem &2 = &1
proof
  forall d f g. f rem &2 = &1 ==> divstep_f 0 (d,f,g) rem &2 = &1 [base] by REWRITE_TAC [DIVSTEP_F];
  now [step]
    let n be num;
    assume forall d f g. f rem &2 = &1 ==> divstep_f n (d,f,g) rem &2 = &1 [hyp];
    thus forall d f g. f rem &2 = &1 ==> divstep_f (SUC n) (d,f,g) rem &2 = &1
    proof
      forall d f g.
          f rem &2 = &1
          ==> (if divstep_d n (d,f,g) >= &0 /\
                  divstep_g n (d,f,g) rem &2 = &1
               then divstep_g n (d,f,g)
               else divstep_f n (d,f,g)) rem
              &2 =
              &1 [sufficient]
      proof
        let d f g be int;
        assume f rem &2 = &1 [hyp2];
        cases;
        suppose divstep_d n (d,f,g) >= &0 /\ divstep_g n (d,f,g) rem &2 = &1 [case_hyp];
        qed by REWRITE_TAC, case_hyp;
        suppose ~(divstep_d n (d,f,g) >= &0 /\ divstep_g n (d,f,g) rem &2 = &1) [case_hyp2];
        qed by ASM_SIMP_TAC [], hyp, hyp2, case_hyp2;
      end;
    qed by REWRITE_TAC [DIVSTEP_F], sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let DIVSTEP_G_ZERO = Miz3_inline.prove
 (`!n d f g. g = &0 ==> divstep_g n (d,f,g) = &0`,
  ("@binding:Divstep/idivstep.ml:178:4:DIVSTEP_G_ZERO:0", {miz|forall n d f g. g = &0 ==> divstep_g n (d,f,g) = &0
proof
  forall d f g. g = &0 ==> divstep_g 0 (d,f,g) = &0 [base] by REWRITE_TAC [DIVSTEP_G];
  now [step]
    let n be num;
    assume forall d f g. g = &0 ==> divstep_g n (d,f,g) = &0 [hyp];
    thus forall d f g. g = &0 ==> divstep_g (SUC n) (d,f,g) = &0
    proof
      forall d f g.
          g = &0
          ==> (if divstep_d n (d,f,g) >= &0 /\
                  divstep_g n (d,f,g) rem &2 = &1
               then (divstep_g n (d,f,g) - divstep_f n (d,f,g)) div &2
               else (divstep_g n (d,f,g) +
                     divstep_g n (d,f,g) rem &2 * divstep_f n (d,f,g)) div
                    &2) =
              &0 [sufficient]
      proof
        let d f g be int;
        assume g = &0 [hyp2];
        &0 div &2 = &0 [sufficient4] by CONV_TAC INT_REDUCE_CONV, hyp, hyp2;
        (&0 + &0 * divstep_f n (d,f,&0)) div &2 = &0 [sufficient3] by ASM_SIMP_TAC [INT_MUL_LZERO; INT_ADD_RID], hyp, hyp2, sufficient4;
        (if divstep_d n (d,f,&0) >= &0 /\ &0 rem &2 = &1
         then (&0 - divstep_f n (d,f,&0)) div &2
         else (&0 + &0 rem &2 * divstep_f n (d,f,&0)) div &2) =
        &0 [sufficient2] by CONV_TAC INT_REDUCE_CONV, hyp, hyp2, sufficient3;
      qed by ASM_SIMP_TAC [], hyp, hyp2, sufficient2;
    qed by REWRITE_TAC [DIVSTEP_G], sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let DIVSTEP_FG_GCD = Miz3_inline.prove
 (`!n d f g.
        f rem &2 = &1
        ==> gcd(divstep_f n (d,f,g),divstep_g n (d,f,g)) = gcd(f,g)`,
  ("@binding:Divstep/idivstep.ml:186:4:DIVSTEP_FG_GCD:0", {miz|!(n:num) (d:int) (f:int) (g:int).
    (f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
    ==> (int_gcd:int#int->int)
        ((divstep_f:num->int#int#int->int) (n:num)
         ((d:int),(f:int),(g:int)),
         (divstep_g:num->int#int#int->int) (n:num)
         ((d:int),(f:int),(g:int))) =
        (int_gcd:int#int->int) ((f:int),(g:int)) [1]
proof
  !(d:int) (f:int) (g:int) (n:num).
      (f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
      ==> (int_gcd:int#int->int)
          ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)),
           (divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) =
          (int_gcd:int#int->int) ((f:int),(g:int)) [2]
  proof
    let d f g be int;
    (f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
    ==> (!(n:num).
             (int_gcd:int#int->int)
             ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)),
              (divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))) =
             (int_gcd:int#int->int) ((f:int),(g:int))) [3]
    proof
      assume (f:int) rem (int_of_num:num->int)2 =
             (int_of_num:num->int)1 [4];
      (int_gcd:int#int->int)
      ((divstep_f:num->int#int#int->int) 0 ((d:int),(f:int),(g:int)),
       (divstep_g:num->int#int#int->int) 0 ((d:int),(f:int),(g:int))) =
      (int_gcd:int#int->int) ((f:int),(g:int)) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [DIVSTEP_F; DIVSTEP_G]),4;
      !(n:num).
          (int_gcd:int#int->int)
          ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)),
           (divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) =
          (int_gcd:int#int->int) ((f:int),(g:int))
          ==> (int_gcd:int#int->int)
              ((divstep_f:num->int#int#int->int)
               ((SUC:num->num) (n:num))
               ((d:int),(f:int),(g:int)),
               (divstep_g:num->int#int#int->int)
               ((SUC:num->num) (n:num))
               ((d:int),(f:int),(g:int))) =
              (int_gcd:int#int->int) ((f:int),(g:int)) [6]
      proof
        let n be num;
        assume (int_gcd:int#int->int)
               ((divstep_f:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)),
                (divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int))) =
               (int_gcd:int#int->int) ((f:int),(g:int)) [7];
        (divstep_g:num->int#int#int->int) (n:num)
        ((d:int),(f:int),(g:int)) rem
        (int_of_num:num->int)2 =
        (int_of_num:num->int)0
        ==> (int_gcd:int#int->int)
            ((if (int_ge:int->int->bool)
                 ((divstep_d:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_of_num:num->int)0) /\
                 (divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)) rem
                 (int_of_num:num->int)2 =
                 (int_of_num:num->int)1
              then (divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int))
              else (divstep_f:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int))),
             (if (int_ge:int->int->bool)
                 ((divstep_d:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_of_num:num->int)0) /\
                 (divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)) rem
                 (int_of_num:num->int)2 =
                 (int_of_num:num->int)1
              then (int_sub:int->int->int)
                   ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)))
                   ((divstep_f:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int))) div
                   (int_of_num:num->int)2
              else (int_add:int->int->int)
                   ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)))
                   ((int_mul:int->int->int)
                    ((divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int)) rem
                     (int_of_num:num->int)2)
                   ((divstep_f:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)))) div
                   (int_of_num:num->int)2)) =
            (int_gcd:int#int->int) ((f:int),(g:int)) [8]
        proof
          assume (divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)) rem
                 (int_of_num:num->int)2 =
                 (int_of_num:num->int)0 [9];
          !(d':int).
              ((int_divides:int->int->bool) (d':int)
               ((divstep_f:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int))) /\
               (int_divides:int->int->bool) (d':int)
               ((int_add:int->int->int)
                ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)))
               ((int_of_num:num->int)0))) =
              ((int_divides:int->int->bool) (d':int)
               ((divstep_f:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int))) /\
               (int_divides:int->int->bool) (d':int)
               ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))) [10]
            by MIZ3_HOL_CONTEXT [""; ""] (CONV_TAC INTEGER_RULE),4,9;
          (int_gcd:int#int->int)
          ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)),
           (int_add:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((int_of_num:num->int)0)) =
          (int_gcd:int#int->int)
          ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)),
           (divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) [11]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC INT_GCD_EQ),4,9,10;
          (int_gcd:int#int->int)
          ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)),
           (int_add:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((int_of_num:num->int)0)) =
          (int_gcd:int#int->int) ((f:int),(g:int)) [12]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM (fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th])),4,7,9,11;
          (int_gcd:int#int->int)
          ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)),
           (int_add:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((int_of_num:num->int)0) div
           (int_of_num:num->int)2) =
          (int_gcd:int#int->int)
          ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)),
           (int_add:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((int_of_num:num->int)0))
          ==> (int_gcd:int#int->int)
              ((divstep_f:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)),
               (int_add:int->int->int)
               ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))
               ((int_of_num:num->int)0) div
               (int_of_num:num->int)2) =
              (int_gcd:int#int->int) ((f:int),(g:int)) [13]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),4,7,9,12;
          ((int_add:int->int->int) ((int_of_num:num->int)0)
           ((int_of_num:num->int)0 rem (int_of_num:num->int)2) rem
           (int_of_num:num->int)2 =
           (int_of_num:num->int)0
           ==> (int_gcd:int#int->int)
               ((divstep_f:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)),
                (int_add:int->int->int)
                ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)))
                ((int_of_num:num->int)0) div
                (int_of_num:num->int)2) =
               (int_gcd:int#int->int)
               ((divstep_f:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)),
                (int_add:int->int->int)
                ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)))
                ((int_of_num:num->int)0)))
          ==> (int_gcd:int#int->int)
              ((divstep_f:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)),
               (int_add:int->int->int)
               ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))
               ((int_of_num:num->int)0) div
               (int_of_num:num->int)2) =
              (int_gcd:int#int->int) ((f:int),(g:int)) [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC INT_REDUCE_CONV),4,7,9,13;
          ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)) rem
           (int_of_num:num->int)2 =
           (int_of_num:num->int)1 /\
           (int_add:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2)
           ((int_mul:int->int->int) ((int_of_num:num->int)0)
            ((divstep_f:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))) rem
            (int_of_num:num->int)2) rem
           (int_of_num:num->int)2 =
           (int_of_num:num->int)0
           ==> (int_gcd:int#int->int)
               ((divstep_f:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)),
                (int_add:int->int->int)
                ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)))
                ((int_mul:int->int->int) ((int_of_num:num->int)0)
                ((divstep_f:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)))) div
                (int_of_num:num->int)2) =
               (int_gcd:int#int->int)
               ((divstep_f:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)),
                (int_add:int->int->int)
                ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)))
                ((int_mul:int->int->int) ((int_of_num:num->int)0)
                ((divstep_f:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int))))))
          ==> (int_gcd:int#int->int)
              ((divstep_f:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)),
               (int_add:int->int->int)
               ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))
               ((int_mul:int->int->int) ((int_of_num:num->int)0)
               ((divstep_f:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))) div
               (int_of_num:num->int)2) =
              (int_gcd:int#int->int) ((f:int),(g:int)) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [DIVSTEP_F_ODD; INT_MUL_LID; INT_MUL_LZERO]),4,7,9,14;
          ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)) rem
           (int_of_num:num->int)2 =
           (int_of_num:num->int)1 /\
           (int_add:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((int_mul:int->int->int) ((int_of_num:num->int)0)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) rem
           (int_of_num:num->int)2 =
           (int_of_num:num->int)0
           ==> (int_gcd:int#int->int)
               ((divstep_f:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)),
                (int_add:int->int->int)
                ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)))
                ((int_mul:int->int->int) ((int_of_num:num->int)0)
                ((divstep_f:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)))) div
                (int_of_num:num->int)2) =
               (int_gcd:int#int->int)
               ((divstep_f:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)),
                (int_add:int->int->int)
                ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)))
                ((int_mul:int->int->int) ((int_of_num:num->int)0)
                ((divstep_f:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int))))))
          ==> (int_gcd:int#int->int)
              ((divstep_f:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)),
               (int_add:int->int->int)
               ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))
               ((int_mul:int->int->int) ((int_of_num:num->int)0)
               ((divstep_f:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))) div
               (int_of_num:num->int)2) =
              (int_gcd:int#int->int) ((f:int),(g:int)) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM INT_SUB_REM; GSYM INT_ADD_REM]),4,7,9,15;
          (int_gcd:int#int->int)
          ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)),
           (int_add:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((int_mul:int->int->int) ((int_of_num:num->int)0)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) div
           (int_of_num:num->int)2) =
          (int_gcd:int#int->int) ((f:int),(g:int)) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"!m n. m rem &2 = &1 /\\\\ n rem &2 = &0 ==> gcd(m,n div &2) = gcd(m,n)\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (then_\n                           (then_\n                              (then_\n                                 (then_ (REPEAT STRIP_TAC)\n                                    (FIRST_X_ASSUM\n                                       ((o) MP_TAC\n                                          (GEN_REWRITE_RULE I [INT_REM_EQ_0]))))\n                                 (REWRITE_TAC\n                                    [GSYM (CONJUNCT1 INT_MUL_DIV_EQ)]))\n                              (DISCH_THEN\n                                 (fun th ->\n                                    GEN_REWRITE_TAC (funpow 3 RAND_CONV)\n                                      [SYM th]))) (MATCH_MP_TAC INT_GCD_EQ))\n                        GEN_TAC)\n                     (MATCH_MP_TAC\n                        (INTEGER_RULE\n                           (parse_term\n                              \"coprime(k:int,m)\\n      ==> (d divides m /\\\\ d divides p <=>\\n           d divides m /\\\\ d divides (k * p))\"))))\n                  (MP_TAC\n                     (SPECL [parse_term \"m:int\"; parse_term \"&2:int\"]\n                        INT_DIVISION_SIMP))) (ASM_REWRITE_TAC []))\n            (SPEC_TAC ((parse_term \"&2:int\"), (parse_term \"p:int\"))))\n         (CONV_TAC INTEGER_RULE))) in\nW ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) lhand rand) lemma)) lhand) snd)"),4,7,9,16;
          (int_gcd:int#int->int)
          ((if (int_ge:int->int->bool)
               ((divstep_d:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))
               ((int_of_num:num->int)0) /\
               (int_of_num:num->int)0 = (int_of_num:num->int)1
            then (divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))
            else (divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))),
           (if (int_ge:int->int->bool)
               ((divstep_d:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))
               ((int_of_num:num->int)0) /\
               (int_of_num:num->int)0 = (int_of_num:num->int)1
            then (int_sub:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) div
                 (int_of_num:num->int)2
            else (int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int) ((int_of_num:num->int)0)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2)) =
          (int_gcd:int#int->int) ((f:int),(g:int)) [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC INT_REDUCE_CONV),4,7,9,17;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,7,9,18;
        (divstep_g:num->int#int#int->int) (n:num)
        ((d:int),(f:int),(g:int)) rem
        (int_of_num:num->int)2 =
        (int_of_num:num->int)1
        ==> (int_gcd:int#int->int)
            ((if (int_ge:int->int->bool)
                 ((divstep_d:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_of_num:num->int)0) /\
                 (divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)) rem
                 (int_of_num:num->int)2 =
                 (int_of_num:num->int)1
              then (divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int))
              else (divstep_f:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int))),
             (if (int_ge:int->int->bool)
                 ((divstep_d:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_of_num:num->int)0) /\
                 (divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)) rem
                 (int_of_num:num->int)2 =
                 (int_of_num:num->int)1
              then (int_sub:int->int->int)
                   ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)))
                   ((divstep_f:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int))) div
                   (int_of_num:num->int)2
              else (int_add:int->int->int)
                   ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)))
                   ((int_mul:int->int->int)
                    ((divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int)) rem
                     (int_of_num:num->int)2)
                   ((divstep_f:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)))) div
                   (int_of_num:num->int)2)) =
            (int_gcd:int#int->int) ((f:int),(g:int)) [19]
        proof
          assume (divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)) rem
                 (int_of_num:num->int)2 =
                 (int_of_num:num->int)1 [20];
          (int_ge:int->int->bool)
          ((divstep_d:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int)))
          ((int_of_num:num->int)0)
          ==> (int_gcd:int#int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)),
               (int_sub:int->int->int)
               ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))
               ((divstep_f:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int))) div
               (int_of_num:num->int)2) =
              (int_gcd:int#int->int) ((f:int),(g:int)) [21]
          proof
            assume (int_ge:int->int->bool)
                   ((divstep_d:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)))
                   ((int_of_num:num->int)0) [22];
            !(d':int).
                ((int_divides:int->int->bool) (d':int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) /\
                 (int_divides:int->int->bool) (d':int)
                 ((int_sub:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))))) =
                ((int_divides:int->int->bool) (d':int)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) /\
                 (int_divides:int->int->bool) (d':int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) [23]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC INTEGER_RULE),4,20,22;
            (int_gcd:int#int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)),
             (int_sub:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
             ((divstep_f:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))) =
            (int_gcd:int#int->int)
            ((divstep_f:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)),
             (divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int))) [24]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC INT_GCD_EQ),4,20,22,23;
            (int_gcd:int#int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)),
             (int_sub:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
             ((divstep_f:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))) =
            (int_gcd:int#int->int) ((f:int),(g:int)) [25]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM (fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th])),4,7,20,22,24;
            (int_gcd:int#int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)),
             (int_sub:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
             ((divstep_f:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int))) div
             (int_of_num:num->int)2) =
            (int_gcd:int#int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)),
             (int_sub:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
             ((divstep_f:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int))))
            ==> (int_gcd:int#int->int)
                ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)),
                 (int_sub:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) div
                 (int_of_num:num->int)2) =
                (int_gcd:int#int->int) ((f:int),(g:int)) [26]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),4,7,20,22,25;
            ((int_sub:int->int->int) ((int_of_num:num->int)1)
             ((int_of_num:num->int)1) rem
             (int_of_num:num->int)2 =
             (int_of_num:num->int)0
             ==> (int_gcd:int#int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)),
                  (int_sub:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))) div
                  (int_of_num:num->int)2) =
                 (int_gcd:int#int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)),
                  (int_sub:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))))
            ==> (int_gcd:int#int->int)
                ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)),
                 (int_sub:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) div
                 (int_of_num:num->int)2) =
                (int_gcd:int#int->int) ((f:int),(g:int)) [27]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (CONV_TAC INT_REDUCE_CONV),4,7,20,22,26;
            ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)) rem
             (int_of_num:num->int)2 =
             (int_of_num:num->int)1 /\
             (int_sub:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)) rem
              (int_of_num:num->int)2)
             ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)) rem
              (int_of_num:num->int)2) rem
             (int_of_num:num->int)2 =
             (int_of_num:num->int)0
             ==> (int_gcd:int#int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)),
                  (int_sub:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))) div
                  (int_of_num:num->int)2) =
                 (int_gcd:int#int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)),
                  (int_sub:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))))
            ==> (int_gcd:int#int->int)
                ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)),
                 (int_sub:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) div
                 (int_of_num:num->int)2) =
                (int_gcd:int#int->int) ((f:int),(g:int)) [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [DIVSTEP_F_ODD; INT_MUL_LID; INT_MUL_LZERO]),4,7,20,22,27;
            ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)) rem
             (int_of_num:num->int)2 =
             (int_of_num:num->int)1 /\
             (int_sub:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
             ((divstep_f:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int))) rem
             (int_of_num:num->int)2 =
             (int_of_num:num->int)0
             ==> (int_gcd:int#int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)),
                  (int_sub:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))) div
                  (int_of_num:num->int)2) =
                 (int_gcd:int#int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)),
                  (int_sub:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))))
            ==> (int_gcd:int#int->int)
                ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)),
                 (int_sub:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) div
                 (int_of_num:num->int)2) =
                (int_gcd:int#int->int) ((f:int),(g:int)) [29]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM INT_SUB_REM; GSYM INT_ADD_REM]),4,7,20,22,28;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"!m n. m rem &2 = &1 /\\\\ n rem &2 = &0 ==> gcd(m,n div &2) = gcd(m,n)\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (then_\n                           (then_\n                              (then_\n                                 (then_ (REPEAT STRIP_TAC)\n                                    (FIRST_X_ASSUM\n                                       ((o) MP_TAC\n                                          (GEN_REWRITE_RULE I [INT_REM_EQ_0]))))\n                                 (REWRITE_TAC\n                                    [GSYM (CONJUNCT1 INT_MUL_DIV_EQ)]))\n                              (DISCH_THEN\n                                 (fun th ->\n                                    GEN_REWRITE_TAC (funpow 3 RAND_CONV)\n                                      [SYM th]))) (MATCH_MP_TAC INT_GCD_EQ))\n                        GEN_TAC)\n                     (MATCH_MP_TAC\n                        (INTEGER_RULE\n                           (parse_term\n                              \"coprime(k:int,m)\\n      ==> (d divides m /\\\\ d divides p <=>\\n           d divides m /\\\\ d divides (k * p))\"))))\n                  (MP_TAC\n                     (SPECL [parse_term \"m:int\"; parse_term \"&2:int\"]\n                        INT_DIVISION_SIMP))) (ASM_REWRITE_TAC []))\n            (SPEC_TAC ((parse_term \"&2:int\"), (parse_term \"p:int\"))))\n         (CONV_TAC INTEGER_RULE))) in\nW ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) lhand rand) lemma)) lhand) snd)"),4,7,20,22,29;
          ~(int_ge:int->int->bool)
           ((divstep_d:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((int_of_num:num->int)0)
          ==> (int_gcd:int#int->int)
              ((divstep_f:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)),
               (int_add:int->int->int)
               ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))
               ((int_mul:int->int->int) ((int_of_num:num->int)1)
               ((divstep_f:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))) div
               (int_of_num:num->int)2) =
              (int_gcd:int#int->int) ((f:int),(g:int)) [30]
          proof
            assume ~(int_ge:int->int->bool)
                    ((divstep_d:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
                    ((int_of_num:num->int)0) [31];
            !(d':int).
                ((int_divides:int->int->bool) (d':int)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) /\
                 (int_divides:int->int->bool) (d':int)
                 ((int_add:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))))) =
                ((int_divides:int->int->bool) (d':int)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) /\
                 (int_divides:int->int->bool) (d':int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) [32]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC INTEGER_RULE),4,20,31;
            (int_gcd:int#int->int)
            ((divstep_f:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)),
             (int_add:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
             ((divstep_f:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))) =
            (int_gcd:int#int->int)
            ((divstep_f:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)),
             (divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int))) [33]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC INT_GCD_EQ),4,20,31,32;
            (int_gcd:int#int->int)
            ((divstep_f:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)),
             (int_add:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
             ((divstep_f:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))) =
            (int_gcd:int#int->int) ((f:int),(g:int)) [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM (fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th])),4,7,20,31,33;
            (int_gcd:int#int->int)
            ((divstep_f:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)),
             (int_add:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
             ((divstep_f:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int))) div
             (int_of_num:num->int)2) =
            (int_gcd:int#int->int)
            ((divstep_f:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)),
             (int_add:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
             ((divstep_f:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int))))
            ==> (int_gcd:int#int->int)
                ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)),
                 (int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) div
                 (int_of_num:num->int)2) =
                (int_gcd:int#int->int) ((f:int),(g:int)) [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),4,7,20,31,34;
            ((int_add:int->int->int) ((int_of_num:num->int)1)
             ((int_of_num:num->int)1) rem
             (int_of_num:num->int)2 =
             (int_of_num:num->int)0
             ==> (int_gcd:int#int->int)
                 ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)),
                  (int_add:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))) div
                  (int_of_num:num->int)2) =
                 (int_gcd:int#int->int)
                 ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)),
                  (int_add:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))))
            ==> (int_gcd:int#int->int)
                ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)),
                 (int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) div
                 (int_of_num:num->int)2) =
                (int_gcd:int#int->int) ((f:int),(g:int)) [36]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (CONV_TAC INT_REDUCE_CONV),4,7,20,31,35;
            ((divstep_f:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)) rem
             (int_of_num:num->int)2 =
             (int_of_num:num->int)1 /\
             (int_add:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)) rem
              (int_of_num:num->int)2)
             ((int_mul:int->int->int) ((int_of_num:num->int)1)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))) rem
              (int_of_num:num->int)2) rem
             (int_of_num:num->int)2 =
             (int_of_num:num->int)0
             ==> (int_gcd:int#int->int)
                 ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)),
                  (int_add:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))
                  ((int_mul:int->int->int) ((int_of_num:num->int)1)
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))) div
                  (int_of_num:num->int)2) =
                 (int_gcd:int#int->int)
                 ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)),
                  (int_add:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))
                  ((int_mul:int->int->int) ((int_of_num:num->int)1)
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))))))
            ==> (int_gcd:int#int->int)
                ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)),
                 (int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int) ((int_of_num:num->int)1)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2) =
                (int_gcd:int#int->int) ((f:int),(g:int)) [37]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [DIVSTEP_F_ODD; INT_MUL_LID; INT_MUL_LZERO]),4,7,20,31,36;
            ((divstep_f:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)) rem
             (int_of_num:num->int)2 =
             (int_of_num:num->int)1 /\
             (int_add:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
             ((int_mul:int->int->int) ((int_of_num:num->int)1)
             ((divstep_f:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))) rem
             (int_of_num:num->int)2 =
             (int_of_num:num->int)0
             ==> (int_gcd:int#int->int)
                 ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)),
                  (int_add:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))
                  ((int_mul:int->int->int) ((int_of_num:num->int)1)
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))) div
                  (int_of_num:num->int)2) =
                 (int_gcd:int#int->int)
                 ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)),
                  (int_add:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))
                  ((int_mul:int->int->int) ((int_of_num:num->int)1)
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))))))
            ==> (int_gcd:int#int->int)
                ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)),
                 (int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int) ((int_of_num:num->int)1)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2) =
                (int_gcd:int#int->int) ((f:int),(g:int)) [38]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM INT_SUB_REM; GSYM INT_ADD_REM]),4,7,20,31,37;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"!m n. m rem &2 = &1 /\\\\ n rem &2 = &0 ==> gcd(m,n div &2) = gcd(m,n)\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (then_\n                           (then_\n                              (then_\n                                 (then_ (REPEAT STRIP_TAC)\n                                    (FIRST_X_ASSUM\n                                       ((o) MP_TAC\n                                          (GEN_REWRITE_RULE I [INT_REM_EQ_0]))))\n                                 (REWRITE_TAC\n                                    [GSYM (CONJUNCT1 INT_MUL_DIV_EQ)]))\n                              (DISCH_THEN\n                                 (fun th ->\n                                    GEN_REWRITE_TAC (funpow 3 RAND_CONV)\n                                      [SYM th]))) (MATCH_MP_TAC INT_GCD_EQ))\n                        GEN_TAC)\n                     (MATCH_MP_TAC\n                        (INTEGER_RULE\n                           (parse_term\n                              \"coprime(k:int,m)\\n      ==> (d divides m /\\\\ d divides p <=>\\n           d divides m /\\\\ d divides (k * p))\"))))\n                  (MP_TAC\n                     (SPECL [parse_term \"m:int\"; parse_term \"&2:int\"]\n                        INT_DIVISION_SIMP))) (ASM_REWRITE_TAC []))\n            (SPEC_TAC ((parse_term \"&2:int\"), (parse_term \"p:int\"))))\n         (CONV_TAC INTEGER_RULE))) in\nW ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) lhand rand) lemma)) lhand) snd)"),4,7,20,31,38;
          (int_gcd:int#int->int)
          ((if (int_ge:int->int->bool)
               ((divstep_d:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))
               ((int_of_num:num->int)0)
            then (divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))
            else (divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))),
           (if (int_ge:int->int->bool)
               ((divstep_d:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))
               ((int_of_num:num->int)0)
            then (int_sub:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) div
                 (int_of_num:num->int)2
            else (int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int) ((int_of_num:num->int)1)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2)) =
          (int_gcd:int#int->int) ((f:int),(g:int)) [39]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (TRY (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),4,7,20,21,30;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,7,20,39;
        (int_gcd:int#int->int)
        ((if (int_ge:int->int->bool)
             ((divstep_d:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
             ((int_of_num:num->int)0) /\
             (divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)) rem
             (int_of_num:num->int)2 =
             (int_of_num:num->int)1
          then (divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int))
          else (divstep_f:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int))),
         (if (int_ge:int->int->bool)
             ((divstep_d:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
             ((int_of_num:num->int)0) /\
             (divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)) rem
             (int_of_num:num->int)2 =
             (int_of_num:num->int)1
          then (int_sub:int->int->int)
               ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))
               ((divstep_f:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int))) div
               (int_of_num:num->int)2
          else (int_add:int->int->int)
               ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))
               ((int_mul:int->int->int)
                ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)) rem
                 (int_of_num:num->int)2)
               ((divstep_f:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))) div
               (int_of_num:num->int)2)) =
        (int_gcd:int#int->int) ((f:int),(g:int)) [40]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (DISJ_CASES_TAC (SPEC (parse_term "divstep_g n (d,f,g)") INT_REM_2_CASES)),4,7,8,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [DIVSTEP_F; DIVSTEP_G]),4,7,40;
    qed by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),4,5,6;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REPLICATE_TAC 3 (then_ (GEN_REWRITE_TAC I [SWAP_FORALL_THM]) GEN_TAC)),2;
|miz}));;

let DIVSTEP_F_BOUNDS,DIVSTEP_G_BOUNDS = ((Miz3_inline.theorem "@binding:Divstep/idivstep.ml:216:4:DIVSTEP_F_BOUNDS:0" {miz|!(B:int) (n:num) (d:int) (f:int) (g:int).
    (int_le:int->int->bool) ((int_neg:int->int) (B:int)) (f:int) /\
    (int_lt:int->int->bool) (f:int) (B:int) /\
    (int_le:int->int->bool) ((int_neg:int->int) (B:int)) (g:int) /\
    (int_lt:int->int->bool) (g:int) (B:int)
    ==> (int_le:int->int->bool) ((int_neg:int->int) (B:int))
        ((divstep_f:num->int#int#int->int) (n:num)
        ((d:int),(f:int),(g:int))) /\
        (int_lt:int->int->bool)
        ((divstep_f:num->int#int#int->int) (n:num)
        ((d:int),(f:int),(g:int)))
        (B:int) [1]
proof
  !(B:int) (n:num) (d:int) (f:int) (g:int).
      (int_le:int->int->bool) ((int_neg:int->int) (B:int)) (f:int) /\
      (int_lt:int->int->bool) (f:int) (B:int) /\
      (int_le:int->int->bool) ((int_neg:int->int) (B:int)) (g:int) /\
      (int_lt:int->int->bool) (g:int) (B:int)
      ==> ((int_le:int->int->bool) ((int_neg:int->int) (B:int))
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) /\
           (int_lt:int->int->bool)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           (B:int)) /\
          (int_le:int->int->bool) ((int_neg:int->int) (B:int))
          ((divstep_g:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int))) /\
          (int_lt:int->int->bool)
          ((divstep_g:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int)))
          (B:int) [2]
  proof
    let B be int;
    !(d:int) (f:int) (g:int) (n:num).
        (int_le:int->int->bool) ((int_neg:int->int) (B:int)) (f:int) /\
        (int_lt:int->int->bool) (f:int) (B:int) /\
        (int_le:int->int->bool) ((int_neg:int->int) (B:int)) (g:int) /\
        (int_lt:int->int->bool) (g:int) (B:int)
        ==> ((int_le:int->int->bool) ((int_neg:int->int) (B:int))
             ((divstep_f:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int))) /\
             (int_lt:int->int->bool)
             ((divstep_f:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
             (B:int)) /\
            (int_le:int->int->bool) ((int_neg:int->int) (B:int))
            ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))) /\
            (int_lt:int->int->bool)
            ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            (B:int) [3]
    proof
      let d f g be int;
      (int_le:int->int->bool) ((int_neg:int->int) (B:int)) (f:int) /\
      (int_lt:int->int->bool) (f:int) (B:int) /\
      (int_le:int->int->bool) ((int_neg:int->int) (B:int)) (g:int) /\
      (int_lt:int->int->bool) (g:int) (B:int)
      ==> (!(n:num).
               ((int_le:int->int->bool) ((int_neg:int->int) (B:int))
                ((divstep_f:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int))) /\
                (int_lt:int->int->bool)
                ((divstep_f:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)))
                (B:int)) /\
               (int_le:int->int->bool) ((int_neg:int->int) (B:int))
               ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int))) /\
               (int_lt:int->int->bool)
               ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))
               (B:int)) [4]
      proof
        assume (int_le:int->int->bool) ((int_neg:int->int) (B:int))
               (f:int) /\
               (int_lt:int->int->bool) (f:int) (B:int) /\
               (int_le:int->int->bool) ((int_neg:int->int) (B:int))
               (g:int) /\
               (int_lt:int->int->bool) (g:int) (B:int) [5];
        ((int_le:int->int->bool) ((int_neg:int->int) (B:int))
         ((divstep_f:num->int#int#int->int) 0
         ((d:int),(f:int),(g:int))) /\
         (int_lt:int->int->bool)
         ((divstep_f:num->int#int#int->int) 0
         ((d:int),(f:int),(g:int)))
         (B:int)) /\
        (int_le:int->int->bool) ((int_neg:int->int) (B:int))
        ((divstep_g:num->int#int#int->int) 0 ((d:int),(f:int),(g:int))) /\
        (int_lt:int->int->bool)
        ((divstep_g:num->int#int#int->int) 0 ((d:int),(f:int),(g:int)))
        (B:int) [6]
          by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [DIVSTEP_F; DIVSTEP_G]),5;
        !(n:num).
            ((int_le:int->int->bool) ((int_neg:int->int) (B:int))
             ((divstep_f:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int))) /\
             (int_lt:int->int->bool)
             ((divstep_f:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
             (B:int)) /\
            (int_le:int->int->bool) ((int_neg:int->int) (B:int))
            ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))) /\
            (int_lt:int->int->bool)
            ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            (B:int)
            ==> ((int_le:int->int->bool) ((int_neg:int->int) (B:int))
                 ((divstep_f:num->int#int#int->int)
                  ((SUC:num->num) (n:num))
                 ((d:int),(f:int),(g:int))) /\
                 (int_lt:int->int->bool)
                 ((divstep_f:num->int#int#int->int)
                  ((SUC:num->num) (n:num))
                 ((d:int),(f:int),(g:int)))
                 (B:int)) /\
                (int_le:int->int->bool) ((int_neg:int->int) (B:int))
                ((divstep_g:num->int#int#int->int)
                 ((SUC:num->num) (n:num))
                ((d:int),(f:int),(g:int))) /\
                (int_lt:int->int->bool)
                ((divstep_g:num->int#int#int->int)
                 ((SUC:num->num) (n:num))
                ((d:int),(f:int),(g:int)))
                (B:int) [7]
        proof
          let n be num;
          assume ((int_le:int->int->bool) ((int_neg:int->int) (B:int))
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))) /\
                  (int_lt:int->int->bool)
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))
                  (B:int)) /\
                 (int_le:int->int->bool) ((int_neg:int->int) (B:int))
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) /\
                 (int_lt:int->int->bool)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 (B:int) [8];
          (int_ge:int->int->bool)
          ((divstep_d:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int)))
          ((int_of_num:num->int)0) /\
          (divstep_g:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int)) rem
          (int_of_num:num->int)2 =
          (int_of_num:num->int)1
          ==> ((int_le:int->int->bool) ((int_neg:int->int) (B:int))
               ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int))) /\
               (int_lt:int->int->bool)
               ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))
               (B:int)) /\
              (int_le:int->int->bool) ((int_neg:int->int) (B:int))
              (if (T:bool)
               then (int_sub:int->int->int)
                    ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
                    ((divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int))) div
                    (int_of_num:num->int)2
               else (int_add:int->int->int)
                    ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
                    ((int_mul:int->int->int)
                     ((divstep_g:num->int#int#int->int) (n:num)
                      ((d:int),(f:int),(g:int)) rem
                      (int_of_num:num->int)2)
                    ((divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))) div
                    (int_of_num:num->int)2) /\
              (int_lt:int->int->bool)
              (if (T:bool)
               then (int_sub:int->int->int)
                    ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
                    ((divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int))) div
                    (int_of_num:num->int)2
               else (int_add:int->int->int)
                    ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
                    ((int_mul:int->int->int)
                     ((divstep_g:num->int#int#int->int) (n:num)
                      ((d:int),(f:int),(g:int)) rem
                      (int_of_num:num->int)2)
                    ((divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))) div
                    (int_of_num:num->int)2)
              (B:int) [9]
          proof
            assume (int_ge:int->int->bool)
                   ((divstep_d:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)))
                   ((int_of_num:num->int)0) /\
                   (divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2 =
                   (int_of_num:num->int)1 [10];
            (int_le:int->int->bool)
            ((int_mul:int->int->int) ((int_of_num:num->int)2)
            ((int_neg:int->int) (B:int)))
            ((int_sub:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
            ((divstep_f:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))) /\
            (int_lt:int->int->bool)
            ((int_sub:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
            ((divstep_f:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))))
            ((int_mul:int->int->int) ((int_of_num:num->int)2) (B:int)) [11]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_INT_ARITH_TAC),5,8,10;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC
  [INT_DIV_LT_EQ; INT_LE_DIV_EQ; INT_ARITH (parse_term "&0:int < &2")]),5,8,10,11;
          ~((int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1)
          ==> ((int_le:int->int->bool) ((int_neg:int->int) (B:int))
               ((divstep_f:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int))) /\
               (int_lt:int->int->bool)
               ((divstep_f:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))
               (B:int)) /\
              (int_le:int->int->bool) ((int_neg:int->int) (B:int))
              (if (F:bool)
               then (int_sub:int->int->int)
                    ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
                    ((divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int))) div
                    (int_of_num:num->int)2
               else (int_add:int->int->int)
                    ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
                    ((int_mul:int->int->int)
                     ((divstep_g:num->int#int#int->int) (n:num)
                      ((d:int),(f:int),(g:int)) rem
                      (int_of_num:num->int)2)
                    ((divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))) div
                    (int_of_num:num->int)2) /\
              (int_lt:int->int->bool)
              (if (F:bool)
               then (int_sub:int->int->int)
                    ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
                    ((divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int))) div
                    (int_of_num:num->int)2
               else (int_add:int->int->int)
                    ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
                    ((int_mul:int->int->int)
                     ((divstep_g:num->int#int#int->int) (n:num)
                      ((d:int),(f:int),(g:int)) rem
                      (int_of_num:num->int)2)
                    ((divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))) div
                    (int_of_num:num->int)2)
              (B:int) [12]
          proof
            assume ~((int_ge:int->int->bool)
                     ((divstep_d:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int)))
                     ((int_of_num:num->int)0) /\
                     (divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int)) rem
                     (int_of_num:num->int)2 =
                     (int_of_num:num->int)1) [13];
            (int_le:int->int->bool)
            ((int_mul:int->int->int) ((int_of_num:num->int)2)
            ((int_neg:int->int) (B:int)))
            ((int_add:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
            ((int_mul:int->int->int) ((int_of_num:num->int)0)
            ((divstep_f:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))))) /\
            (int_lt:int->int->bool)
            ((int_add:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
            ((int_mul:int->int->int) ((int_of_num:num->int)0)
            ((divstep_f:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))))
            ((int_mul:int->int->int) ((int_of_num:num->int)2) (B:int)) [14]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_INT_ARITH_TAC),5,8,13;
            (int_le:int->int->bool)
            ((int_mul:int->int->int) ((int_of_num:num->int)2)
            ((int_neg:int->int) (B:int)))
            ((int_add:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
            ((int_mul:int->int->int) ((int_of_num:num->int)1)
            ((divstep_f:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))))) /\
            (int_lt:int->int->bool)
            ((int_add:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
            ((int_mul:int->int->int) ((int_of_num:num->int)1)
            ((divstep_f:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))))
            ((int_mul:int->int->int) ((int_of_num:num->int)2) (B:int)) [15]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_INT_ARITH_TAC),5,8,13;
            (int_le:int->int->bool)
            ((int_mul:int->int->int) ((int_of_num:num->int)2)
            ((int_neg:int->int) (B:int)))
            ((int_add:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
            ((int_mul:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)) rem
              (int_of_num:num->int)2)
            ((divstep_f:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))))) /\
            (int_lt:int->int->bool)
            ((int_add:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
            ((int_mul:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)) rem
              (int_of_num:num->int)2)
            ((divstep_f:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))))
            ((int_mul:int->int->int) ((int_of_num:num->int)2) (B:int)) [16]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (DISJ_CASES_THEN SUBST1_TAC
  (SPEC (parse_term "divstep_g n (d,f,g)") INT_REM_2_CASES)),5,8,13,14,15;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC
  [INT_DIV_LT_EQ; INT_LE_DIV_EQ; INT_ARITH (parse_term "&0:int < &2")]),5,8,13,16;
          ((int_le:int->int->bool) ((int_neg:int->int) (B:int))
           (if (int_ge:int->int->bool)
               ((divstep_d:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))
               ((int_of_num:num->int)0) /\
               (divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)) rem
               (int_of_num:num->int)2 =
               (int_of_num:num->int)1
            then (divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))
            else (divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) /\
           (int_lt:int->int->bool)
           (if (int_ge:int->int->bool)
               ((divstep_d:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))
               ((int_of_num:num->int)0) /\
               (divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)) rem
               (int_of_num:num->int)2 =
               (int_of_num:num->int)1
            then (divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))
            else (divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
           (B:int)) /\
          (int_le:int->int->bool) ((int_neg:int->int) (B:int))
          (if (int_ge:int->int->bool)
              ((divstep_d:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
              ((int_of_num:num->int)0) /\
              (divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)) rem
              (int_of_num:num->int)2 =
              (int_of_num:num->int)1
           then (int_sub:int->int->int)
                ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)))
                ((divstep_f:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int))) div
                (int_of_num:num->int)2
           else (int_add:int->int->int)
                ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)))
                ((int_mul:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)) rem
                  (int_of_num:num->int)2)
                ((divstep_f:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)))) div
                (int_of_num:num->int)2) /\
          (int_lt:int->int->bool)
          (if (int_ge:int->int->bool)
              ((divstep_d:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
              ((int_of_num:num->int)0) /\
              (divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)) rem
              (int_of_num:num->int)2 =
              (int_of_num:num->int)1
           then (int_sub:int->int->int)
                ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)))
                ((divstep_f:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int))) div
                (int_of_num:num->int)2
           else (int_add:int->int->int)
                ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)))
                ((int_mul:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)) rem
                  (int_of_num:num->int)2)
                ((divstep_f:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)))) div
                (int_of_num:num->int)2)
          (B:int) [17]
            by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),5,8,9,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [DIVSTEP_F; DIVSTEP_G]),5,8,17;
      qed by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),5,6,7;
    qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),4;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REPLICATE_TAC 3 (then_ (GEN_REWRITE_TAC I [SWAP_FORALL_THM]) GEN_TAC)),3;
  (!(B:int) (n:num) (d:int) (f:int) (g:int).
       (int_le:int->int->bool) ((int_neg:int->int) (B:int)) (f:int) /\
       (int_lt:int->int->bool) (f:int) (B:int) /\
       (int_le:int->int->bool) ((int_neg:int->int) (B:int)) (g:int) /\
       (int_lt:int->int->bool) (g:int) (B:int)
       ==> (int_le:int->int->bool) ((int_neg:int->int) (B:int))
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) /\
           (int_lt:int->int->bool)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           (B:int)) /\
  (!(B:int) (n:num) (d:int) (f:int) (g:int).
       (int_le:int->int->bool) ((int_neg:int->int) (B:int)) (f:int) /\
       (int_lt:int->int->bool) (f:int) (B:int) /\
       (int_le:int->int->bool) ((int_neg:int->int) (B:int)) (g:int) /\
       (int_lt:int->int->bool) (g:int) (B:int)
       ==> (int_le:int->int->bool) ((int_neg:int->int) (B:int))
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) /\
           (int_lt:int->int->bool)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           (B:int)) [18] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [AND_FORALL_THM;
  TAUT (parse_term "(p ==> q) /\\ (p ==> r) <=> p ==> q /\\ r")]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!B n d f g.\n        --B <= f /\\ f < B /\\ --B <= g /\\ g < B\n        ==> --B <= divstep_f n (d,f,g) /\\ divstep_f n (d,f,g) < B) /\\\n   (!B n d f g.\n        --B <= f /\\ f < B /\\ --B <= g /\\ g < B\n        ==> --B <= divstep_g n (d,f,g) /\\ divstep_g n (d,f,g) < B)") (ACCEPT_TAC o CONJUNCT1)),18;
|miz}),(Miz3_inline.theorem "@binding:Divstep/idivstep.ml:216:21:DIVSTEP_G_BOUNDS:0" {miz|!(B:int) (n:num) (d:int) (f:int) (g:int).
    (int_le:int->int->bool) ((int_neg:int->int) (B:int)) (f:int) /\
    (int_lt:int->int->bool) (f:int) (B:int) /\
    (int_le:int->int->bool) ((int_neg:int->int) (B:int)) (g:int) /\
    (int_lt:int->int->bool) (g:int) (B:int)
    ==> (int_le:int->int->bool) ((int_neg:int->int) (B:int))
        ((divstep_g:num->int#int#int->int) (n:num)
        ((d:int),(f:int),(g:int))) /\
        (int_lt:int->int->bool)
        ((divstep_g:num->int#int#int->int) (n:num)
        ((d:int),(f:int),(g:int)))
        (B:int) [1]
proof
  !(B:int) (n:num) (d:int) (f:int) (g:int).
      (int_le:int->int->bool) ((int_neg:int->int) (B:int)) (f:int) /\
      (int_lt:int->int->bool) (f:int) (B:int) /\
      (int_le:int->int->bool) ((int_neg:int->int) (B:int)) (g:int) /\
      (int_lt:int->int->bool) (g:int) (B:int)
      ==> ((int_le:int->int->bool) ((int_neg:int->int) (B:int))
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) /\
           (int_lt:int->int->bool)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           (B:int)) /\
          (int_le:int->int->bool) ((int_neg:int->int) (B:int))
          ((divstep_g:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int))) /\
          (int_lt:int->int->bool)
          ((divstep_g:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int)))
          (B:int) [2]
  proof
    let B be int;
    !(d:int) (f:int) (g:int) (n:num).
        (int_le:int->int->bool) ((int_neg:int->int) (B:int)) (f:int) /\
        (int_lt:int->int->bool) (f:int) (B:int) /\
        (int_le:int->int->bool) ((int_neg:int->int) (B:int)) (g:int) /\
        (int_lt:int->int->bool) (g:int) (B:int)
        ==> ((int_le:int->int->bool) ((int_neg:int->int) (B:int))
             ((divstep_f:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int))) /\
             (int_lt:int->int->bool)
             ((divstep_f:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
             (B:int)) /\
            (int_le:int->int->bool) ((int_neg:int->int) (B:int))
            ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))) /\
            (int_lt:int->int->bool)
            ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            (B:int) [3]
    proof
      let d f g be int;
      (int_le:int->int->bool) ((int_neg:int->int) (B:int)) (f:int) /\
      (int_lt:int->int->bool) (f:int) (B:int) /\
      (int_le:int->int->bool) ((int_neg:int->int) (B:int)) (g:int) /\
      (int_lt:int->int->bool) (g:int) (B:int)
      ==> (!(n:num).
               ((int_le:int->int->bool) ((int_neg:int->int) (B:int))
                ((divstep_f:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int))) /\
                (int_lt:int->int->bool)
                ((divstep_f:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)))
                (B:int)) /\
               (int_le:int->int->bool) ((int_neg:int->int) (B:int))
               ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int))) /\
               (int_lt:int->int->bool)
               ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))
               (B:int)) [4]
      proof
        assume (int_le:int->int->bool) ((int_neg:int->int) (B:int))
               (f:int) /\
               (int_lt:int->int->bool) (f:int) (B:int) /\
               (int_le:int->int->bool) ((int_neg:int->int) (B:int))
               (g:int) /\
               (int_lt:int->int->bool) (g:int) (B:int) [5];
        ((int_le:int->int->bool) ((int_neg:int->int) (B:int))
         ((divstep_f:num->int#int#int->int) 0
         ((d:int),(f:int),(g:int))) /\
         (int_lt:int->int->bool)
         ((divstep_f:num->int#int#int->int) 0
         ((d:int),(f:int),(g:int)))
         (B:int)) /\
        (int_le:int->int->bool) ((int_neg:int->int) (B:int))
        ((divstep_g:num->int#int#int->int) 0 ((d:int),(f:int),(g:int))) /\
        (int_lt:int->int->bool)
        ((divstep_g:num->int#int#int->int) 0 ((d:int),(f:int),(g:int)))
        (B:int) [6]
          by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [DIVSTEP_F; DIVSTEP_G]),5;
        !(n:num).
            ((int_le:int->int->bool) ((int_neg:int->int) (B:int))
             ((divstep_f:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int))) /\
             (int_lt:int->int->bool)
             ((divstep_f:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
             (B:int)) /\
            (int_le:int->int->bool) ((int_neg:int->int) (B:int))
            ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))) /\
            (int_lt:int->int->bool)
            ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            (B:int)
            ==> ((int_le:int->int->bool) ((int_neg:int->int) (B:int))
                 ((divstep_f:num->int#int#int->int)
                  ((SUC:num->num) (n:num))
                 ((d:int),(f:int),(g:int))) /\
                 (int_lt:int->int->bool)
                 ((divstep_f:num->int#int#int->int)
                  ((SUC:num->num) (n:num))
                 ((d:int),(f:int),(g:int)))
                 (B:int)) /\
                (int_le:int->int->bool) ((int_neg:int->int) (B:int))
                ((divstep_g:num->int#int#int->int)
                 ((SUC:num->num) (n:num))
                ((d:int),(f:int),(g:int))) /\
                (int_lt:int->int->bool)
                ((divstep_g:num->int#int#int->int)
                 ((SUC:num->num) (n:num))
                ((d:int),(f:int),(g:int)))
                (B:int) [7]
        proof
          let n be num;
          assume ((int_le:int->int->bool) ((int_neg:int->int) (B:int))
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))) /\
                  (int_lt:int->int->bool)
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))
                  (B:int)) /\
                 (int_le:int->int->bool) ((int_neg:int->int) (B:int))
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) /\
                 (int_lt:int->int->bool)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 (B:int) [8];
          (int_ge:int->int->bool)
          ((divstep_d:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int)))
          ((int_of_num:num->int)0) /\
          (divstep_g:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int)) rem
          (int_of_num:num->int)2 =
          (int_of_num:num->int)1
          ==> ((int_le:int->int->bool) ((int_neg:int->int) (B:int))
               ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int))) /\
               (int_lt:int->int->bool)
               ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))
               (B:int)) /\
              (int_le:int->int->bool) ((int_neg:int->int) (B:int))
              (if (T:bool)
               then (int_sub:int->int->int)
                    ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
                    ((divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int))) div
                    (int_of_num:num->int)2
               else (int_add:int->int->int)
                    ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
                    ((int_mul:int->int->int)
                     ((divstep_g:num->int#int#int->int) (n:num)
                      ((d:int),(f:int),(g:int)) rem
                      (int_of_num:num->int)2)
                    ((divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))) div
                    (int_of_num:num->int)2) /\
              (int_lt:int->int->bool)
              (if (T:bool)
               then (int_sub:int->int->int)
                    ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
                    ((divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int))) div
                    (int_of_num:num->int)2
               else (int_add:int->int->int)
                    ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
                    ((int_mul:int->int->int)
                     ((divstep_g:num->int#int#int->int) (n:num)
                      ((d:int),(f:int),(g:int)) rem
                      (int_of_num:num->int)2)
                    ((divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))) div
                    (int_of_num:num->int)2)
              (B:int) [9]
          proof
            assume (int_ge:int->int->bool)
                   ((divstep_d:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)))
                   ((int_of_num:num->int)0) /\
                   (divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2 =
                   (int_of_num:num->int)1 [10];
            (int_le:int->int->bool)
            ((int_mul:int->int->int) ((int_of_num:num->int)2)
            ((int_neg:int->int) (B:int)))
            ((int_sub:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
            ((divstep_f:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))) /\
            (int_lt:int->int->bool)
            ((int_sub:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
            ((divstep_f:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))))
            ((int_mul:int->int->int) ((int_of_num:num->int)2) (B:int)) [11]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_INT_ARITH_TAC),5,8,10;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC
  [INT_DIV_LT_EQ; INT_LE_DIV_EQ; INT_ARITH (parse_term "&0:int < &2")]),5,8,10,11;
          ~((int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1)
          ==> ((int_le:int->int->bool) ((int_neg:int->int) (B:int))
               ((divstep_f:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int))) /\
               (int_lt:int->int->bool)
               ((divstep_f:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))
               (B:int)) /\
              (int_le:int->int->bool) ((int_neg:int->int) (B:int))
              (if (F:bool)
               then (int_sub:int->int->int)
                    ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
                    ((divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int))) div
                    (int_of_num:num->int)2
               else (int_add:int->int->int)
                    ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
                    ((int_mul:int->int->int)
                     ((divstep_g:num->int#int#int->int) (n:num)
                      ((d:int),(f:int),(g:int)) rem
                      (int_of_num:num->int)2)
                    ((divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))) div
                    (int_of_num:num->int)2) /\
              (int_lt:int->int->bool)
              (if (F:bool)
               then (int_sub:int->int->int)
                    ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
                    ((divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int))) div
                    (int_of_num:num->int)2
               else (int_add:int->int->int)
                    ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
                    ((int_mul:int->int->int)
                     ((divstep_g:num->int#int#int->int) (n:num)
                      ((d:int),(f:int),(g:int)) rem
                      (int_of_num:num->int)2)
                    ((divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))) div
                    (int_of_num:num->int)2)
              (B:int) [12]
          proof
            assume ~((int_ge:int->int->bool)
                     ((divstep_d:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int)))
                     ((int_of_num:num->int)0) /\
                     (divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int)) rem
                     (int_of_num:num->int)2 =
                     (int_of_num:num->int)1) [13];
            (int_le:int->int->bool)
            ((int_mul:int->int->int) ((int_of_num:num->int)2)
            ((int_neg:int->int) (B:int)))
            ((int_add:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
            ((int_mul:int->int->int) ((int_of_num:num->int)0)
            ((divstep_f:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))))) /\
            (int_lt:int->int->bool)
            ((int_add:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
            ((int_mul:int->int->int) ((int_of_num:num->int)0)
            ((divstep_f:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))))
            ((int_mul:int->int->int) ((int_of_num:num->int)2) (B:int)) [14]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_INT_ARITH_TAC),5,8,13;
            (int_le:int->int->bool)
            ((int_mul:int->int->int) ((int_of_num:num->int)2)
            ((int_neg:int->int) (B:int)))
            ((int_add:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
            ((int_mul:int->int->int) ((int_of_num:num->int)1)
            ((divstep_f:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))))) /\
            (int_lt:int->int->bool)
            ((int_add:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
            ((int_mul:int->int->int) ((int_of_num:num->int)1)
            ((divstep_f:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))))
            ((int_mul:int->int->int) ((int_of_num:num->int)2) (B:int)) [15]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_INT_ARITH_TAC),5,8,13;
            (int_le:int->int->bool)
            ((int_mul:int->int->int) ((int_of_num:num->int)2)
            ((int_neg:int->int) (B:int)))
            ((int_add:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
            ((int_mul:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)) rem
              (int_of_num:num->int)2)
            ((divstep_f:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))))) /\
            (int_lt:int->int->bool)
            ((int_add:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
            ((int_mul:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)) rem
              (int_of_num:num->int)2)
            ((divstep_f:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))))
            ((int_mul:int->int->int) ((int_of_num:num->int)2) (B:int)) [16]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (DISJ_CASES_THEN SUBST1_TAC
  (SPEC (parse_term "divstep_g n (d,f,g)") INT_REM_2_CASES)),5,8,13,14,15;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC
  [INT_DIV_LT_EQ; INT_LE_DIV_EQ; INT_ARITH (parse_term "&0:int < &2")]),5,8,13,16;
          ((int_le:int->int->bool) ((int_neg:int->int) (B:int))
           (if (int_ge:int->int->bool)
               ((divstep_d:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))
               ((int_of_num:num->int)0) /\
               (divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)) rem
               (int_of_num:num->int)2 =
               (int_of_num:num->int)1
            then (divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))
            else (divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) /\
           (int_lt:int->int->bool)
           (if (int_ge:int->int->bool)
               ((divstep_d:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))
               ((int_of_num:num->int)0) /\
               (divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)) rem
               (int_of_num:num->int)2 =
               (int_of_num:num->int)1
            then (divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))
            else (divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
           (B:int)) /\
          (int_le:int->int->bool) ((int_neg:int->int) (B:int))
          (if (int_ge:int->int->bool)
              ((divstep_d:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
              ((int_of_num:num->int)0) /\
              (divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)) rem
              (int_of_num:num->int)2 =
              (int_of_num:num->int)1
           then (int_sub:int->int->int)
                ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)))
                ((divstep_f:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int))) div
                (int_of_num:num->int)2
           else (int_add:int->int->int)
                ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)))
                ((int_mul:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)) rem
                  (int_of_num:num->int)2)
                ((divstep_f:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)))) div
                (int_of_num:num->int)2) /\
          (int_lt:int->int->bool)
          (if (int_ge:int->int->bool)
              ((divstep_d:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
              ((int_of_num:num->int)0) /\
              (divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)) rem
              (int_of_num:num->int)2 =
              (int_of_num:num->int)1
           then (int_sub:int->int->int)
                ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)))
                ((divstep_f:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int))) div
                (int_of_num:num->int)2
           else (int_add:int->int->int)
                ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)))
                ((int_mul:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)) rem
                  (int_of_num:num->int)2)
                ((divstep_f:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)))) div
                (int_of_num:num->int)2)
          (B:int) [17]
            by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),5,8,9,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [DIVSTEP_F; DIVSTEP_G]),5,8,17;
      qed by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),5,6,7;
    qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),4;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REPLICATE_TAC 3 (then_ (GEN_REWRITE_TAC I [SWAP_FORALL_THM]) GEN_TAC)),3;
  (!(B:int) (n:num) (d:int) (f:int) (g:int).
       (int_le:int->int->bool) ((int_neg:int->int) (B:int)) (f:int) /\
       (int_lt:int->int->bool) (f:int) (B:int) /\
       (int_le:int->int->bool) ((int_neg:int->int) (B:int)) (g:int) /\
       (int_lt:int->int->bool) (g:int) (B:int)
       ==> (int_le:int->int->bool) ((int_neg:int->int) (B:int))
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) /\
           (int_lt:int->int->bool)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           (B:int)) /\
  (!(B:int) (n:num) (d:int) (f:int) (g:int).
       (int_le:int->int->bool) ((int_neg:int->int) (B:int)) (f:int) /\
       (int_lt:int->int->bool) (f:int) (B:int) /\
       (int_le:int->int->bool) ((int_neg:int->int) (B:int)) (g:int) /\
       (int_lt:int->int->bool) (g:int) (B:int)
       ==> (int_le:int->int->bool) ((int_neg:int->int) (B:int))
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) /\
           (int_lt:int->int->bool)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           (B:int)) [18] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [AND_FORALL_THM;
  TAUT (parse_term "(p ==> q) /\\ (p ==> r) <=> p ==> q /\\ r")]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!B n d f g.\n        --B <= f /\\ f < B /\\ --B <= g /\\ g < B\n        ==> --B <= divstep_f n (d,f,g) /\\ divstep_f n (d,f,g) < B) /\\\n   (!B n d f g.\n        --B <= f /\\ f < B /\\ --B <= g /\\ g < B\n        ==> --B <= divstep_g n (d,f,g) /\\ divstep_g n (d,f,g) < B)") (ACCEPT_TAC o CONJUNCT2)),18;
|miz}));;

let DIVSTEP_F_BOUNDS_LT,DIVSTEP_G_BOUNDS_LT = ((Miz3_inline.theorem "@binding:Divstep/idivstep.ml:234:4:DIVSTEP_F_BOUNDS_LT:0" {miz|!(B:int) (n:num) (d:int) (f:int) (g:int).
    (int_lt:int->int->bool) ((int_neg:int->int) (B:int)) (f:int) /\
    (int_lt:int->int->bool) (f:int) (B:int) /\
    (int_lt:int->int->bool) ((int_neg:int->int) (B:int)) (g:int) /\
    (int_lt:int->int->bool) (g:int) (B:int)
    ==> (int_lt:int->int->bool) ((int_neg:int->int) (B:int))
        ((divstep_f:num->int#int#int->int) (n:num)
        ((d:int),(f:int),(g:int))) /\
        (int_lt:int->int->bool)
        ((divstep_f:num->int#int#int->int) (n:num)
        ((d:int),(f:int),(g:int)))
        (B:int) [1]
proof
  !(B:int) (n:num) (d:int) (f:int) (g:int).
      (int_lt:int->int->bool) ((int_neg:int->int) (B:int)) (f:int) /\
      (int_lt:int->int->bool) (f:int) (B:int) /\
      (int_lt:int->int->bool) ((int_neg:int->int) (B:int)) (g:int) /\
      (int_lt:int->int->bool) (g:int) (B:int)
      ==> ((int_lt:int->int->bool) ((int_neg:int->int) (B:int))
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) /\
           (int_lt:int->int->bool)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           (B:int)) /\
          (int_lt:int->int->bool) ((int_neg:int->int) (B:int))
          ((divstep_g:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int))) /\
          (int_lt:int->int->bool)
          ((divstep_g:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int)))
          (B:int) [2]
  proof
    let B be int;
    !(d:int) (f:int) (g:int) (n:num).
        (int_lt:int->int->bool) ((int_neg:int->int) (B:int)) (f:int) /\
        (int_lt:int->int->bool) (f:int) (B:int) /\
        (int_lt:int->int->bool) ((int_neg:int->int) (B:int)) (g:int) /\
        (int_lt:int->int->bool) (g:int) (B:int)
        ==> ((int_lt:int->int->bool) ((int_neg:int->int) (B:int))
             ((divstep_f:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int))) /\
             (int_lt:int->int->bool)
             ((divstep_f:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
             (B:int)) /\
            (int_lt:int->int->bool) ((int_neg:int->int) (B:int))
            ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))) /\
            (int_lt:int->int->bool)
            ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            (B:int) [3]
    proof
      let d f g be int;
      (int_lt:int->int->bool) ((int_neg:int->int) (B:int)) (f:int) /\
      (int_lt:int->int->bool) (f:int) (B:int) /\
      (int_lt:int->int->bool) ((int_neg:int->int) (B:int)) (g:int) /\
      (int_lt:int->int->bool) (g:int) (B:int)
      ==> (!(n:num).
               ((int_lt:int->int->bool) ((int_neg:int->int) (B:int))
                ((divstep_f:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int))) /\
                (int_lt:int->int->bool)
                ((divstep_f:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)))
                (B:int)) /\
               (int_lt:int->int->bool) ((int_neg:int->int) (B:int))
               ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int))) /\
               (int_lt:int->int->bool)
               ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))
               (B:int)) [4]
      proof
        assume (int_lt:int->int->bool) ((int_neg:int->int) (B:int))
               (f:int) /\
               (int_lt:int->int->bool) (f:int) (B:int) /\
               (int_lt:int->int->bool) ((int_neg:int->int) (B:int))
               (g:int) /\
               (int_lt:int->int->bool) (g:int) (B:int) [5];
        ((int_lt:int->int->bool) ((int_neg:int->int) (B:int))
         ((divstep_f:num->int#int#int->int) 0
         ((d:int),(f:int),(g:int))) /\
         (int_lt:int->int->bool)
         ((divstep_f:num->int#int#int->int) 0
         ((d:int),(f:int),(g:int)))
         (B:int)) /\
        (int_lt:int->int->bool) ((int_neg:int->int) (B:int))
        ((divstep_g:num->int#int#int->int) 0 ((d:int),(f:int),(g:int))) /\
        (int_lt:int->int->bool)
        ((divstep_g:num->int#int#int->int) 0 ((d:int),(f:int),(g:int)))
        (B:int) [6]
          by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [DIVSTEP_F; DIVSTEP_G]),5;
        !(n:num).
            ((int_lt:int->int->bool) ((int_neg:int->int) (B:int))
             ((divstep_f:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int))) /\
             (int_lt:int->int->bool)
             ((divstep_f:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
             (B:int)) /\
            (int_lt:int->int->bool) ((int_neg:int->int) (B:int))
            ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))) /\
            (int_lt:int->int->bool)
            ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            (B:int)
            ==> ((int_lt:int->int->bool) ((int_neg:int->int) (B:int))
                 ((divstep_f:num->int#int#int->int)
                  ((SUC:num->num) (n:num))
                 ((d:int),(f:int),(g:int))) /\
                 (int_lt:int->int->bool)
                 ((divstep_f:num->int#int#int->int)
                  ((SUC:num->num) (n:num))
                 ((d:int),(f:int),(g:int)))
                 (B:int)) /\
                (int_lt:int->int->bool) ((int_neg:int->int) (B:int))
                ((divstep_g:num->int#int#int->int)
                 ((SUC:num->num) (n:num))
                ((d:int),(f:int),(g:int))) /\
                (int_lt:int->int->bool)
                ((divstep_g:num->int#int#int->int)
                 ((SUC:num->num) (n:num))
                ((d:int),(f:int),(g:int)))
                (B:int) [7]
        proof
          let n be num;
          assume ((int_lt:int->int->bool) ((int_neg:int->int) (B:int))
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))) /\
                  (int_lt:int->int->bool)
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))
                  (B:int)) /\
                 (int_lt:int->int->bool) ((int_neg:int->int) (B:int))
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) /\
                 (int_lt:int->int->bool)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 (B:int) [8];
          (int_ge:int->int->bool)
          ((divstep_d:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int)))
          ((int_of_num:num->int)0) /\
          (divstep_g:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int)) rem
          (int_of_num:num->int)2 =
          (int_of_num:num->int)1
          ==> ((int_lt:int->int->bool) ((int_neg:int->int) (B:int))
               ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int))) /\
               (int_lt:int->int->bool)
               ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))
               (B:int)) /\
              (int_lt:int->int->bool) ((int_neg:int->int) (B:int))
              (if (T:bool)
               then (int_sub:int->int->int)
                    ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
                    ((divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int))) div
                    (int_of_num:num->int)2
               else (int_add:int->int->int)
                    ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
                    ((int_mul:int->int->int)
                     ((divstep_g:num->int#int#int->int) (n:num)
                      ((d:int),(f:int),(g:int)) rem
                      (int_of_num:num->int)2)
                    ((divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))) div
                    (int_of_num:num->int)2) /\
              (int_lt:int->int->bool)
              (if (T:bool)
               then (int_sub:int->int->int)
                    ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
                    ((divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int))) div
                    (int_of_num:num->int)2
               else (int_add:int->int->int)
                    ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
                    ((int_mul:int->int->int)
                     ((divstep_g:num->int#int#int->int) (n:num)
                      ((d:int),(f:int),(g:int)) rem
                      (int_of_num:num->int)2)
                    ((divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))) div
                    (int_of_num:num->int)2)
              (B:int) [9]
          proof
            assume (int_ge:int->int->bool)
                   ((divstep_d:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)))
                   ((int_of_num:num->int)0) /\
                   (divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2 =
                   (int_of_num:num->int)1 [10];
            (int_le:int->int->bool)
            ((int_mul:int->int->int) ((int_of_num:num->int)2)
            ((int_add:int->int->int) ((int_neg:int->int) (B:int))
            ((int_of_num:num->int)1)))
            ((int_sub:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
            ((divstep_f:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))) /\
            (int_lt:int->int->bool)
            ((int_sub:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
            ((divstep_f:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))))
            ((int_mul:int->int->int) ((int_of_num:num->int)2) (B:int)) [11]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_INT_ARITH_TAC),5,8,10;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC
  [INT_DIV_LT_EQ; INT_LT_DIV_EQ; INT_ARITH (parse_term "&0:int < &2")]),5,8,10,11;
          ~((int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1)
          ==> ((int_lt:int->int->bool) ((int_neg:int->int) (B:int))
               ((divstep_f:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int))) /\
               (int_lt:int->int->bool)
               ((divstep_f:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))
               (B:int)) /\
              (int_lt:int->int->bool) ((int_neg:int->int) (B:int))
              (if (F:bool)
               then (int_sub:int->int->int)
                    ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
                    ((divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int))) div
                    (int_of_num:num->int)2
               else (int_add:int->int->int)
                    ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
                    ((int_mul:int->int->int)
                     ((divstep_g:num->int#int#int->int) (n:num)
                      ((d:int),(f:int),(g:int)) rem
                      (int_of_num:num->int)2)
                    ((divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))) div
                    (int_of_num:num->int)2) /\
              (int_lt:int->int->bool)
              (if (F:bool)
               then (int_sub:int->int->int)
                    ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
                    ((divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int))) div
                    (int_of_num:num->int)2
               else (int_add:int->int->int)
                    ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
                    ((int_mul:int->int->int)
                     ((divstep_g:num->int#int#int->int) (n:num)
                      ((d:int),(f:int),(g:int)) rem
                      (int_of_num:num->int)2)
                    ((divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))) div
                    (int_of_num:num->int)2)
              (B:int) [12]
          proof
            assume ~((int_ge:int->int->bool)
                     ((divstep_d:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int)))
                     ((int_of_num:num->int)0) /\
                     (divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int)) rem
                     (int_of_num:num->int)2 =
                     (int_of_num:num->int)1) [13];
            (int_le:int->int->bool)
            ((int_mul:int->int->int) ((int_of_num:num->int)2)
            ((int_add:int->int->int) ((int_neg:int->int) (B:int))
            ((int_of_num:num->int)1)))
            ((int_add:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
            ((int_mul:int->int->int) ((int_of_num:num->int)0)
            ((divstep_f:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))))) /\
            (int_lt:int->int->bool)
            ((int_add:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
            ((int_mul:int->int->int) ((int_of_num:num->int)0)
            ((divstep_f:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))))
            ((int_mul:int->int->int) ((int_of_num:num->int)2) (B:int)) [14]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_INT_ARITH_TAC),5,8,13;
            (int_le:int->int->bool)
            ((int_mul:int->int->int) ((int_of_num:num->int)2)
            ((int_add:int->int->int) ((int_neg:int->int) (B:int))
            ((int_of_num:num->int)1)))
            ((int_add:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
            ((int_mul:int->int->int) ((int_of_num:num->int)1)
            ((divstep_f:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))))) /\
            (int_lt:int->int->bool)
            ((int_add:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
            ((int_mul:int->int->int) ((int_of_num:num->int)1)
            ((divstep_f:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))))
            ((int_mul:int->int->int) ((int_of_num:num->int)2) (B:int)) [15]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_INT_ARITH_TAC),5,8,13;
            (int_le:int->int->bool)
            ((int_mul:int->int->int) ((int_of_num:num->int)2)
            ((int_add:int->int->int) ((int_neg:int->int) (B:int))
            ((int_of_num:num->int)1)))
            ((int_add:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
            ((int_mul:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)) rem
              (int_of_num:num->int)2)
            ((divstep_f:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))))) /\
            (int_lt:int->int->bool)
            ((int_add:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
            ((int_mul:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)) rem
              (int_of_num:num->int)2)
            ((divstep_f:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))))
            ((int_mul:int->int->int) ((int_of_num:num->int)2) (B:int)) [16]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (DISJ_CASES_THEN SUBST1_TAC
  (SPEC (parse_term "divstep_g n (d,f,g)") INT_REM_2_CASES)),5,8,13,14,15;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC
  [INT_DIV_LT_EQ; INT_LT_DIV_EQ; INT_ARITH (parse_term "&0:int < &2")]),5,8,13,16;
          ((int_lt:int->int->bool) ((int_neg:int->int) (B:int))
           (if (int_ge:int->int->bool)
               ((divstep_d:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))
               ((int_of_num:num->int)0) /\
               (divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)) rem
               (int_of_num:num->int)2 =
               (int_of_num:num->int)1
            then (divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))
            else (divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) /\
           (int_lt:int->int->bool)
           (if (int_ge:int->int->bool)
               ((divstep_d:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))
               ((int_of_num:num->int)0) /\
               (divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)) rem
               (int_of_num:num->int)2 =
               (int_of_num:num->int)1
            then (divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))
            else (divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
           (B:int)) /\
          (int_lt:int->int->bool) ((int_neg:int->int) (B:int))
          (if (int_ge:int->int->bool)
              ((divstep_d:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
              ((int_of_num:num->int)0) /\
              (divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)) rem
              (int_of_num:num->int)2 =
              (int_of_num:num->int)1
           then (int_sub:int->int->int)
                ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)))
                ((divstep_f:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int))) div
                (int_of_num:num->int)2
           else (int_add:int->int->int)
                ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)))
                ((int_mul:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)) rem
                  (int_of_num:num->int)2)
                ((divstep_f:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)))) div
                (int_of_num:num->int)2) /\
          (int_lt:int->int->bool)
          (if (int_ge:int->int->bool)
              ((divstep_d:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
              ((int_of_num:num->int)0) /\
              (divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)) rem
              (int_of_num:num->int)2 =
              (int_of_num:num->int)1
           then (int_sub:int->int->int)
                ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)))
                ((divstep_f:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int))) div
                (int_of_num:num->int)2
           else (int_add:int->int->int)
                ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)))
                ((int_mul:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)) rem
                  (int_of_num:num->int)2)
                ((divstep_f:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)))) div
                (int_of_num:num->int)2)
          (B:int) [17]
            by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),5,8,9,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [DIVSTEP_F; DIVSTEP_G]),5,8,17;
      qed by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),5,6,7;
    qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),4;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REPLICATE_TAC 3 (then_ (GEN_REWRITE_TAC I [SWAP_FORALL_THM]) GEN_TAC)),3;
  (!(B:int) (n:num) (d:int) (f:int) (g:int).
       (int_lt:int->int->bool) ((int_neg:int->int) (B:int)) (f:int) /\
       (int_lt:int->int->bool) (f:int) (B:int) /\
       (int_lt:int->int->bool) ((int_neg:int->int) (B:int)) (g:int) /\
       (int_lt:int->int->bool) (g:int) (B:int)
       ==> (int_lt:int->int->bool) ((int_neg:int->int) (B:int))
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) /\
           (int_lt:int->int->bool)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           (B:int)) /\
  (!(B:int) (n:num) (d:int) (f:int) (g:int).
       (int_lt:int->int->bool) ((int_neg:int->int) (B:int)) (f:int) /\
       (int_lt:int->int->bool) (f:int) (B:int) /\
       (int_lt:int->int->bool) ((int_neg:int->int) (B:int)) (g:int) /\
       (int_lt:int->int->bool) (g:int) (B:int)
       ==> (int_lt:int->int->bool) ((int_neg:int->int) (B:int))
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) /\
           (int_lt:int->int->bool)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           (B:int)) [18] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [AND_FORALL_THM;
  TAUT (parse_term "(p ==> q) /\\ (p ==> r) <=> p ==> q /\\ r")]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!B n d f g.\n        --B < f /\\ f < B /\\ --B < g /\\ g < B\n        ==> --B < divstep_f n (d,f,g) /\\ divstep_f n (d,f,g) < B) /\\\n   (!B n d f g.\n        --B < f /\\ f < B /\\ --B < g /\\ g < B\n        ==> --B < divstep_g n (d,f,g) /\\ divstep_g n (d,f,g) < B)") (ACCEPT_TAC o CONJUNCT1)),18;
|miz}),(Miz3_inline.theorem "@binding:Divstep/idivstep.ml:234:24:DIVSTEP_G_BOUNDS_LT:0" {miz|!(B:int) (n:num) (d:int) (f:int) (g:int).
    (int_lt:int->int->bool) ((int_neg:int->int) (B:int)) (f:int) /\
    (int_lt:int->int->bool) (f:int) (B:int) /\
    (int_lt:int->int->bool) ((int_neg:int->int) (B:int)) (g:int) /\
    (int_lt:int->int->bool) (g:int) (B:int)
    ==> (int_lt:int->int->bool) ((int_neg:int->int) (B:int))
        ((divstep_g:num->int#int#int->int) (n:num)
        ((d:int),(f:int),(g:int))) /\
        (int_lt:int->int->bool)
        ((divstep_g:num->int#int#int->int) (n:num)
        ((d:int),(f:int),(g:int)))
        (B:int) [1]
proof
  !(B:int) (n:num) (d:int) (f:int) (g:int).
      (int_lt:int->int->bool) ((int_neg:int->int) (B:int)) (f:int) /\
      (int_lt:int->int->bool) (f:int) (B:int) /\
      (int_lt:int->int->bool) ((int_neg:int->int) (B:int)) (g:int) /\
      (int_lt:int->int->bool) (g:int) (B:int)
      ==> ((int_lt:int->int->bool) ((int_neg:int->int) (B:int))
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) /\
           (int_lt:int->int->bool)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           (B:int)) /\
          (int_lt:int->int->bool) ((int_neg:int->int) (B:int))
          ((divstep_g:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int))) /\
          (int_lt:int->int->bool)
          ((divstep_g:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int)))
          (B:int) [2]
  proof
    let B be int;
    !(d:int) (f:int) (g:int) (n:num).
        (int_lt:int->int->bool) ((int_neg:int->int) (B:int)) (f:int) /\
        (int_lt:int->int->bool) (f:int) (B:int) /\
        (int_lt:int->int->bool) ((int_neg:int->int) (B:int)) (g:int) /\
        (int_lt:int->int->bool) (g:int) (B:int)
        ==> ((int_lt:int->int->bool) ((int_neg:int->int) (B:int))
             ((divstep_f:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int))) /\
             (int_lt:int->int->bool)
             ((divstep_f:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
             (B:int)) /\
            (int_lt:int->int->bool) ((int_neg:int->int) (B:int))
            ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))) /\
            (int_lt:int->int->bool)
            ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            (B:int) [3]
    proof
      let d f g be int;
      (int_lt:int->int->bool) ((int_neg:int->int) (B:int)) (f:int) /\
      (int_lt:int->int->bool) (f:int) (B:int) /\
      (int_lt:int->int->bool) ((int_neg:int->int) (B:int)) (g:int) /\
      (int_lt:int->int->bool) (g:int) (B:int)
      ==> (!(n:num).
               ((int_lt:int->int->bool) ((int_neg:int->int) (B:int))
                ((divstep_f:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int))) /\
                (int_lt:int->int->bool)
                ((divstep_f:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)))
                (B:int)) /\
               (int_lt:int->int->bool) ((int_neg:int->int) (B:int))
               ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int))) /\
               (int_lt:int->int->bool)
               ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))
               (B:int)) [4]
      proof
        assume (int_lt:int->int->bool) ((int_neg:int->int) (B:int))
               (f:int) /\
               (int_lt:int->int->bool) (f:int) (B:int) /\
               (int_lt:int->int->bool) ((int_neg:int->int) (B:int))
               (g:int) /\
               (int_lt:int->int->bool) (g:int) (B:int) [5];
        ((int_lt:int->int->bool) ((int_neg:int->int) (B:int))
         ((divstep_f:num->int#int#int->int) 0
         ((d:int),(f:int),(g:int))) /\
         (int_lt:int->int->bool)
         ((divstep_f:num->int#int#int->int) 0
         ((d:int),(f:int),(g:int)))
         (B:int)) /\
        (int_lt:int->int->bool) ((int_neg:int->int) (B:int))
        ((divstep_g:num->int#int#int->int) 0 ((d:int),(f:int),(g:int))) /\
        (int_lt:int->int->bool)
        ((divstep_g:num->int#int#int->int) 0 ((d:int),(f:int),(g:int)))
        (B:int) [6]
          by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [DIVSTEP_F; DIVSTEP_G]),5;
        !(n:num).
            ((int_lt:int->int->bool) ((int_neg:int->int) (B:int))
             ((divstep_f:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int))) /\
             (int_lt:int->int->bool)
             ((divstep_f:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
             (B:int)) /\
            (int_lt:int->int->bool) ((int_neg:int->int) (B:int))
            ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))) /\
            (int_lt:int->int->bool)
            ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            (B:int)
            ==> ((int_lt:int->int->bool) ((int_neg:int->int) (B:int))
                 ((divstep_f:num->int#int#int->int)
                  ((SUC:num->num) (n:num))
                 ((d:int),(f:int),(g:int))) /\
                 (int_lt:int->int->bool)
                 ((divstep_f:num->int#int#int->int)
                  ((SUC:num->num) (n:num))
                 ((d:int),(f:int),(g:int)))
                 (B:int)) /\
                (int_lt:int->int->bool) ((int_neg:int->int) (B:int))
                ((divstep_g:num->int#int#int->int)
                 ((SUC:num->num) (n:num))
                ((d:int),(f:int),(g:int))) /\
                (int_lt:int->int->bool)
                ((divstep_g:num->int#int#int->int)
                 ((SUC:num->num) (n:num))
                ((d:int),(f:int),(g:int)))
                (B:int) [7]
        proof
          let n be num;
          assume ((int_lt:int->int->bool) ((int_neg:int->int) (B:int))
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))) /\
                  (int_lt:int->int->bool)
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))
                  (B:int)) /\
                 (int_lt:int->int->bool) ((int_neg:int->int) (B:int))
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) /\
                 (int_lt:int->int->bool)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 (B:int) [8];
          (int_ge:int->int->bool)
          ((divstep_d:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int)))
          ((int_of_num:num->int)0) /\
          (divstep_g:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int)) rem
          (int_of_num:num->int)2 =
          (int_of_num:num->int)1
          ==> ((int_lt:int->int->bool) ((int_neg:int->int) (B:int))
               ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int))) /\
               (int_lt:int->int->bool)
               ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))
               (B:int)) /\
              (int_lt:int->int->bool) ((int_neg:int->int) (B:int))
              (if (T:bool)
               then (int_sub:int->int->int)
                    ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
                    ((divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int))) div
                    (int_of_num:num->int)2
               else (int_add:int->int->int)
                    ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
                    ((int_mul:int->int->int)
                     ((divstep_g:num->int#int#int->int) (n:num)
                      ((d:int),(f:int),(g:int)) rem
                      (int_of_num:num->int)2)
                    ((divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))) div
                    (int_of_num:num->int)2) /\
              (int_lt:int->int->bool)
              (if (T:bool)
               then (int_sub:int->int->int)
                    ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
                    ((divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int))) div
                    (int_of_num:num->int)2
               else (int_add:int->int->int)
                    ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
                    ((int_mul:int->int->int)
                     ((divstep_g:num->int#int#int->int) (n:num)
                      ((d:int),(f:int),(g:int)) rem
                      (int_of_num:num->int)2)
                    ((divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))) div
                    (int_of_num:num->int)2)
              (B:int) [9]
          proof
            assume (int_ge:int->int->bool)
                   ((divstep_d:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)))
                   ((int_of_num:num->int)0) /\
                   (divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2 =
                   (int_of_num:num->int)1 [10];
            (int_le:int->int->bool)
            ((int_mul:int->int->int) ((int_of_num:num->int)2)
            ((int_add:int->int->int) ((int_neg:int->int) (B:int))
            ((int_of_num:num->int)1)))
            ((int_sub:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
            ((divstep_f:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))) /\
            (int_lt:int->int->bool)
            ((int_sub:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
            ((divstep_f:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))))
            ((int_mul:int->int->int) ((int_of_num:num->int)2) (B:int)) [11]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_INT_ARITH_TAC),5,8,10;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC
  [INT_DIV_LT_EQ; INT_LT_DIV_EQ; INT_ARITH (parse_term "&0:int < &2")]),5,8,10,11;
          ~((int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1)
          ==> ((int_lt:int->int->bool) ((int_neg:int->int) (B:int))
               ((divstep_f:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int))) /\
               (int_lt:int->int->bool)
               ((divstep_f:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))
               (B:int)) /\
              (int_lt:int->int->bool) ((int_neg:int->int) (B:int))
              (if (F:bool)
               then (int_sub:int->int->int)
                    ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
                    ((divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int))) div
                    (int_of_num:num->int)2
               else (int_add:int->int->int)
                    ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
                    ((int_mul:int->int->int)
                     ((divstep_g:num->int#int#int->int) (n:num)
                      ((d:int),(f:int),(g:int)) rem
                      (int_of_num:num->int)2)
                    ((divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))) div
                    (int_of_num:num->int)2) /\
              (int_lt:int->int->bool)
              (if (F:bool)
               then (int_sub:int->int->int)
                    ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
                    ((divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int))) div
                    (int_of_num:num->int)2
               else (int_add:int->int->int)
                    ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
                    ((int_mul:int->int->int)
                     ((divstep_g:num->int#int#int->int) (n:num)
                      ((d:int),(f:int),(g:int)) rem
                      (int_of_num:num->int)2)
                    ((divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))) div
                    (int_of_num:num->int)2)
              (B:int) [12]
          proof
            assume ~((int_ge:int->int->bool)
                     ((divstep_d:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int)))
                     ((int_of_num:num->int)0) /\
                     (divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int)) rem
                     (int_of_num:num->int)2 =
                     (int_of_num:num->int)1) [13];
            (int_le:int->int->bool)
            ((int_mul:int->int->int) ((int_of_num:num->int)2)
            ((int_add:int->int->int) ((int_neg:int->int) (B:int))
            ((int_of_num:num->int)1)))
            ((int_add:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
            ((int_mul:int->int->int) ((int_of_num:num->int)0)
            ((divstep_f:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))))) /\
            (int_lt:int->int->bool)
            ((int_add:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
            ((int_mul:int->int->int) ((int_of_num:num->int)0)
            ((divstep_f:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))))
            ((int_mul:int->int->int) ((int_of_num:num->int)2) (B:int)) [14]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_INT_ARITH_TAC),5,8,13;
            (int_le:int->int->bool)
            ((int_mul:int->int->int) ((int_of_num:num->int)2)
            ((int_add:int->int->int) ((int_neg:int->int) (B:int))
            ((int_of_num:num->int)1)))
            ((int_add:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
            ((int_mul:int->int->int) ((int_of_num:num->int)1)
            ((divstep_f:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))))) /\
            (int_lt:int->int->bool)
            ((int_add:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
            ((int_mul:int->int->int) ((int_of_num:num->int)1)
            ((divstep_f:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))))
            ((int_mul:int->int->int) ((int_of_num:num->int)2) (B:int)) [15]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_INT_ARITH_TAC),5,8,13;
            (int_le:int->int->bool)
            ((int_mul:int->int->int) ((int_of_num:num->int)2)
            ((int_add:int->int->int) ((int_neg:int->int) (B:int))
            ((int_of_num:num->int)1)))
            ((int_add:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
            ((int_mul:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)) rem
              (int_of_num:num->int)2)
            ((divstep_f:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))))) /\
            (int_lt:int->int->bool)
            ((int_add:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)))
            ((int_mul:int->int->int)
             ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)) rem
              (int_of_num:num->int)2)
            ((divstep_f:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))))
            ((int_mul:int->int->int) ((int_of_num:num->int)2) (B:int)) [16]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (DISJ_CASES_THEN SUBST1_TAC
  (SPEC (parse_term "divstep_g n (d,f,g)") INT_REM_2_CASES)),5,8,13,14,15;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC
  [INT_DIV_LT_EQ; INT_LT_DIV_EQ; INT_ARITH (parse_term "&0:int < &2")]),5,8,13,16;
          ((int_lt:int->int->bool) ((int_neg:int->int) (B:int))
           (if (int_ge:int->int->bool)
               ((divstep_d:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))
               ((int_of_num:num->int)0) /\
               (divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)) rem
               (int_of_num:num->int)2 =
               (int_of_num:num->int)1
            then (divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))
            else (divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) /\
           (int_lt:int->int->bool)
           (if (int_ge:int->int->bool)
               ((divstep_d:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))
               ((int_of_num:num->int)0) /\
               (divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)) rem
               (int_of_num:num->int)2 =
               (int_of_num:num->int)1
            then (divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))
            else (divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
           (B:int)) /\
          (int_lt:int->int->bool) ((int_neg:int->int) (B:int))
          (if (int_ge:int->int->bool)
              ((divstep_d:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
              ((int_of_num:num->int)0) /\
              (divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)) rem
              (int_of_num:num->int)2 =
              (int_of_num:num->int)1
           then (int_sub:int->int->int)
                ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)))
                ((divstep_f:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int))) div
                (int_of_num:num->int)2
           else (int_add:int->int->int)
                ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)))
                ((int_mul:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)) rem
                  (int_of_num:num->int)2)
                ((divstep_f:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)))) div
                (int_of_num:num->int)2) /\
          (int_lt:int->int->bool)
          (if (int_ge:int->int->bool)
              ((divstep_d:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
              ((int_of_num:num->int)0) /\
              (divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)) rem
              (int_of_num:num->int)2 =
              (int_of_num:num->int)1
           then (int_sub:int->int->int)
                ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)))
                ((divstep_f:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int))) div
                (int_of_num:num->int)2
           else (int_add:int->int->int)
                ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)))
                ((int_mul:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)) rem
                  (int_of_num:num->int)2)
                ((divstep_f:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)))) div
                (int_of_num:num->int)2)
          (B:int) [17]
            by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),5,8,9,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [DIVSTEP_F; DIVSTEP_G]),5,8,17;
      qed by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),5,6,7;
    qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),4;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REPLICATE_TAC 3 (then_ (GEN_REWRITE_TAC I [SWAP_FORALL_THM]) GEN_TAC)),3;
  (!(B:int) (n:num) (d:int) (f:int) (g:int).
       (int_lt:int->int->bool) ((int_neg:int->int) (B:int)) (f:int) /\
       (int_lt:int->int->bool) (f:int) (B:int) /\
       (int_lt:int->int->bool) ((int_neg:int->int) (B:int)) (g:int) /\
       (int_lt:int->int->bool) (g:int) (B:int)
       ==> (int_lt:int->int->bool) ((int_neg:int->int) (B:int))
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) /\
           (int_lt:int->int->bool)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           (B:int)) /\
  (!(B:int) (n:num) (d:int) (f:int) (g:int).
       (int_lt:int->int->bool) ((int_neg:int->int) (B:int)) (f:int) /\
       (int_lt:int->int->bool) (f:int) (B:int) /\
       (int_lt:int->int->bool) ((int_neg:int->int) (B:int)) (g:int) /\
       (int_lt:int->int->bool) (g:int) (B:int)
       ==> (int_lt:int->int->bool) ((int_neg:int->int) (B:int))
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) /\
           (int_lt:int->int->bool)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           (B:int)) [18] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [AND_FORALL_THM;
  TAUT (parse_term "(p ==> q) /\\ (p ==> r) <=> p ==> q /\\ r")]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!B n d f g.\n        --B < f /\\ f < B /\\ --B < g /\\ g < B\n        ==> --B < divstep_f n (d,f,g) /\\ divstep_f n (d,f,g) < B) /\\\n   (!B n d f g.\n        --B < f /\\ f < B /\\ --B < g /\\ g < B\n        ==> --B < divstep_g n (d,f,g) /\\ divstep_g n (d,f,g) < B)") (ACCEPT_TAC o CONJUNCT2)),18;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The precise connection with with divstep, when starting at delta = 1/2.   *)
(* ------------------------------------------------------------------------- *)

let ITER_DIVSTEP_INTEGER = Miz3_inline.prove
 (`!f g n.
        ITER n divstep (&1 / &2,f,g) =
        (real_of_int(divstep_d n (&1,f,g)) / &2,
         divstep_f n (&1,f,g),
         divstep_g n (&1,f,g))`,
  ("@binding:Divstep/idivstep.ml:256:4:ITER_DIVSTEP_INTEGER:0", {miz|!f g n. (ITER n divstep (&1 / &2,f,g) =
real_of_int (divstep_d n (&1,f,g)) / &2,
divstep_f n (&1,f,g),
divstep_g n (&1,f,g))
proof
  let f be int;
  let g be int;
  ITER 0 divstep (&1 / &2,f,g) =
  real_of_int (divstep_d 0 (&1,f,g)) / &2,
  divstep_f 0 (&1,f,g),
  divstep_g 0 (&1,f,g) [base] by (REWRITE_TAC [divstep; ITER; DIVSTEP_D; DIVSTEP_F; DIVSTEP_G] THEN ASM_REWRITE_TAC [int_of_num_th; divstep]);
  now [step]
    let n be num;
    assume ITER n divstep (&1 / &2,f,g) =
    real_of_int (divstep_d n (&1,f,g)) / &2,
    divstep_f n (&1,f,g),
    divstep_g n (&1,f,g) [hyp];
    thus ITER (SUC n) divstep (&1 / &2,f,g) =
    real_of_int (divstep_d (SUC n) (&1,f,g)) / &2,
    divstep_f (SUC n) (&1,f,g),
    divstep_g (SUC n) (&1,f,g)
    proof
      divstep_d n (&1,f,g) rem &2 = &1 rem &2
      ==> (if (~(divstep_d n (&1,f,g) = &0) /\ divstep_d n (&1,f,g) >= &0) /\
              divstep_g n (&1,f,g) rem &2 = &1
           then real_of_int (&2 - divstep_d n (&1,f,g)) / real_of_int (&2),
                divstep_g n (&1,f,g),
                (divstep_g n (&1,f,g) - divstep_f n (&1,f,g)) div &2
           else real_of_int (&2 + divstep_d n (&1,f,g)) / real_of_int (&2),
                divstep_f n (&1,f,g),
                (divstep_g n (&1,f,g) +
                 divstep_g n (&1,f,g) rem &2 * divstep_f n (&1,f,g)) div
                &2) =
          real_of_int
          (if divstep_d n (&1,f,g) >= &0 /\ divstep_g n (&1,f,g) rem &2 = &1
           then &2 - divstep_d n (&1,f,g)
           else &2 + divstep_d n (&1,f,g)) /
          real_of_int (&2),
          (if divstep_d n (&1,f,g) >= &0 /\ divstep_g n (&1,f,g) rem &2 = &1
           then divstep_g n (&1,f,g)
           else divstep_f n (&1,f,g)),
          (if divstep_d n (&1,f,g) >= &0 /\ divstep_g n (&1,f,g) rem &2 = &1
           then (divstep_g n (&1,f,g) - divstep_f n (&1,f,g)) div &2
           else (divstep_g n (&1,f,g) +
                 divstep_g n (&1,f,g) rem &2 * divstep_f n (&1,f,g)) div
                &2) [sufficient8]
      proof
        cases;
        suppose divstep_d n (&1,f,g) = &0 [case_hyp];
        qed by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), hyp, case_hyp;
        suppose ~(divstep_d n (&1,f,g) = &0) [case_hyp2];
          (if divstep_d n (&1,f,g) >= &0 /\ divstep_g n (&1,f,g) rem &2 = &1
           then real_of_int (&2 - divstep_d n (&1,f,g)) / real_of_int (&2),
                divstep_g n (&1,f,g),
                (divstep_g n (&1,f,g) - divstep_f n (&1,f,g)) div &2
           else real_of_int (&2 + divstep_d n (&1,f,g)) / real_of_int (&2),
                divstep_f n (&1,f,g),
                (divstep_g n (&1,f,g) +
                 divstep_g n (&1,f,g) rem &2 * divstep_f n (&1,f,g)) div
                &2) =
          real_of_int
          (if divstep_d n (&1,f,g) >= &0 /\ divstep_g n (&1,f,g) rem &2 = &1
           then &2 - divstep_d n (&1,f,g)
           else &2 + divstep_d n (&1,f,g)) /
          real_of_int (&2),
          (if divstep_d n (&1,f,g) >= &0 /\ divstep_g n (&1,f,g) rem &2 = &1
           then divstep_g n (&1,f,g)
           else divstep_f n (&1,f,g)),
          (if divstep_d n (&1,f,g) >= &0 /\ divstep_g n (&1,f,g) rem &2 = &1
           then (divstep_g n (&1,f,g) - divstep_f n (&1,f,g)) div &2
           else (divstep_g n (&1,f,g) +
                 divstep_g n (&1,f,g) rem &2 * divstep_f n (&1,f,g)) div
                &2) [sufficient11]
          proof
            cases;
            suppose divstep_d n (&1,f,g) >= &0 /\ divstep_g n (&1,f,g) rem &2 = &1 [case_hyp3];
            qed by REWRITE_TAC, case_hyp3;
            suppose ~(divstep_d n (&1,f,g) >= &0 /\ divstep_g n (&1,f,g) rem &2 = &1) [case_hyp4];
            qed by REWRITE_TAC, case_hyp4;
          end;
          divstep_d n (&1,f,g) rem &2 = &1
          ==> (if divstep_d n (&1,f,g) >= &0 /\ divstep_g n (&1,f,g) rem &2 = &1
               then real_of_int (&2 - divstep_d n (&1,f,g)) / real_of_int (&2),
                    divstep_g n (&1,f,g),
                    (divstep_g n (&1,f,g) - divstep_f n (&1,f,g)) div &2
               else real_of_int (&2 + divstep_d n (&1,f,g)) / real_of_int (&2),
                    divstep_f n (&1,f,g),
                    (divstep_g n (&1,f,g) +
                     divstep_g n (&1,f,g) rem &2 * divstep_f n (&1,f,g)) div
                    &2) =
              real_of_int
              (if divstep_d n (&1,f,g) >= &0 /\ divstep_g n (&1,f,g) rem &2 = &1
               then &2 - divstep_d n (&1,f,g)
               else &2 + divstep_d n (&1,f,g)) /
              real_of_int (&2),
              (if divstep_d n (&1,f,g) >= &0 /\ divstep_g n (&1,f,g) rem &2 = &1
               then divstep_g n (&1,f,g)
               else divstep_f n (&1,f,g)),
              (if divstep_d n (&1,f,g) >= &0 /\ divstep_g n (&1,f,g) rem &2 = &1
               then (divstep_g n (&1,f,g) - divstep_f n (&1,f,g)) div &2
               else (divstep_g n (&1,f,g) +
                     divstep_g n (&1,f,g) rem &2 * divstep_f n (&1,f,g)) div
                    &2) [sufficient10] by DISCH_THEN (K ALL_TAC), hyp, case_hyp2, sufficient11;
          divstep_d n (&1,f,g) rem &2 = &1 rem &2
          ==> (if divstep_d n (&1,f,g) >= &0 /\ divstep_g n (&1,f,g) rem &2 = &1
               then real_of_int (&2 - divstep_d n (&1,f,g)) / real_of_int (&2),
                    divstep_g n (&1,f,g),
                    (divstep_g n (&1,f,g) - divstep_f n (&1,f,g)) div &2
               else real_of_int (&2 + divstep_d n (&1,f,g)) / real_of_int (&2),
                    divstep_f n (&1,f,g),
                    (divstep_g n (&1,f,g) +
                     divstep_g n (&1,f,g) rem &2 * divstep_f n (&1,f,g)) div
                    &2) =
              real_of_int
              (if divstep_d n (&1,f,g) >= &0 /\ divstep_g n (&1,f,g) rem &2 = &1
               then &2 - divstep_d n (&1,f,g)
               else &2 + divstep_d n (&1,f,g)) /
              real_of_int (&2),
              (if divstep_d n (&1,f,g) >= &0 /\ divstep_g n (&1,f,g) rem &2 = &1
               then divstep_g n (&1,f,g)
               else divstep_f n (&1,f,g)),
              (if divstep_d n (&1,f,g) >= &0 /\ divstep_g n (&1,f,g) rem &2 = &1
               then (divstep_g n (&1,f,g) - divstep_f n (&1,f,g)) div &2
               else (divstep_g n (&1,f,g) +
                     divstep_g n (&1,f,g) rem &2 * divstep_f n (&1,f,g)) div
                    &2) [sufficient9] by CONV_TAC INT_REDUCE_CONV, hyp, case_hyp2, sufficient10;
        qed by ASM_REWRITE_TAC [], hyp, case_hyp2, sufficient9;
      end;
      (if (~(divstep_d n (&1,f,g) = &0) /\ divstep_d n (&1,f,g) >= &0) /\
          divstep_g n (&1,f,g) rem &2 = &1
       then real_of_int (&2 - divstep_d n (&1,f,g)) / real_of_int (&2),
            divstep_g n (&1,f,g),
            (divstep_g n (&1,f,g) - divstep_f n (&1,f,g)) div &2
       else real_of_int (&2 + divstep_d n (&1,f,g)) / real_of_int (&2),
            divstep_f n (&1,f,g),
            (divstep_g n (&1,f,g) +
             divstep_g n (&1,f,g) rem &2 * divstep_f n (&1,f,g)) div
            &2) =
      real_of_int
      (if divstep_d n (&1,f,g) >= &0 /\ divstep_g n (&1,f,g) rem &2 = &1
       then &2 - divstep_d n (&1,f,g)
       else &2 + divstep_d n (&1,f,g)) /
      real_of_int (&2),
      (if divstep_d n (&1,f,g) >= &0 /\ divstep_g n (&1,f,g) rem &2 = &1
       then divstep_g n (&1,f,g)
       else divstep_f n (&1,f,g)),
      (if divstep_d n (&1,f,g) >= &0 /\ divstep_g n (&1,f,g) rem &2 = &1
       then (divstep_g n (&1,f,g) - divstep_f n (&1,f,g)) div &2
       else (divstep_g n (&1,f,g) +
             divstep_g n (&1,f,g) rem &2 * divstep_f n (&1,f,g)) div
            &2) [sufficient7] by MP_TAC
        (SPECL
           [`n:num`;
           `&1:int`;
           `f:int`;
           `g:int`] DIVSTEP_D_PARITY), hyp, sufficient8;
      (if divstep_d n (&1,f,g) > &0 /\ divstep_g n (&1,f,g) rem &2 = &1
       then real_of_int (&2 - divstep_d n (&1,f,g)) / real_of_int (&2),
            divstep_g n (&1,f,g),
            (divstep_g n (&1,f,g) - divstep_f n (&1,f,g)) div &2
       else real_of_int (&2 + divstep_d n (&1,f,g)) / real_of_int (&2),
            divstep_f n (&1,f,g),
            (divstep_g n (&1,f,g) +
             divstep_g n (&1,f,g) rem &2 * divstep_f n (&1,f,g)) div
            &2) =
      real_of_int
      (if divstep_d n (&1,f,g) >= &0 /\ divstep_g n (&1,f,g) rem &2 = &1
       then &2 - divstep_d n (&1,f,g)
       else &2 + divstep_d n (&1,f,g)) /
      real_of_int (&2),
      (if divstep_d n (&1,f,g) >= &0 /\ divstep_g n (&1,f,g) rem &2 = &1
       then divstep_g n (&1,f,g)
       else divstep_f n (&1,f,g)),
      (if divstep_d n (&1,f,g) >= &0 /\ divstep_g n (&1,f,g) rem &2 = &1
       then (divstep_g n (&1,f,g) - divstep_f n (&1,f,g)) div &2
       else (divstep_g n (&1,f,g) +
             divstep_g n (&1,f,g) rem &2 * divstep_f n (&1,f,g)) div
            &2) [sufficient6] by REWRITE_TAC [INT_ARITH `(x:int > &0) <=> ~(x = &0) /\ x >= &0`], sufficient7;
      (if real_of_int (divstep_d n (&1,f,g)) > &0 /\
          divstep_g n (&1,f,g) rem &2 = &1
       then (&2 - real_of_int (divstep_d n (&1,f,g))) / &2,
            divstep_g n (&1,f,g),
            (divstep_g n (&1,f,g) - divstep_f n (&1,f,g)) div &2
       else (&2 + real_of_int (divstep_d n (&1,f,g))) / &2,
            divstep_f n (&1,f,g),
            (divstep_g n (&1,f,g) +
             divstep_g n (&1,f,g) rem &2 * divstep_f n (&1,f,g)) div
            &2) =
      real_of_int
      (if divstep_d n (&1,f,g) >= &0 /\ divstep_g n (&1,f,g) rem &2 = &1
       then &2 - divstep_d n (&1,f,g)
       else &2 + divstep_d n (&1,f,g)) /
      &2,
      (if divstep_d n (&1,f,g) >= &0 /\ divstep_g n (&1,f,g) rem &2 = &1
       then divstep_g n (&1,f,g)
       else divstep_f n (&1,f,g)),
      (if divstep_d n (&1,f,g) >= &0 /\ divstep_g n (&1,f,g) rem &2 = &1
       then (divstep_g n (&1,f,g) - divstep_f n (&1,f,g)) div &2
       else (divstep_g n (&1,f,g) +
             divstep_g n (&1,f,g) rem &2 * divstep_f n (&1,f,g)) div
            &2) [sufficient5] by REWRITE_TAC [REAL_OF_INT_CLAUSES], sufficient6;
      (if real_of_int (divstep_d n (&1,f,g)) > &0 /\
          divstep_g n (&1,f,g) rem &2 = &1
       then (&2 - real_of_int (divstep_d n (&1,f,g))) / &2,
            divstep_g n (&1,f,g),
            (divstep_g n (&1,f,g) - divstep_f n (&1,f,g)) div &2
       else &1 + real_of_int (divstep_d n (&1,f,g)) / &2,
            divstep_f n (&1,f,g),
            (divstep_g n (&1,f,g) +
             divstep_g n (&1,f,g) rem &2 * divstep_f n (&1,f,g)) div
            &2) =
      real_of_int
      (if divstep_d n (&1,f,g) >= &0 /\ divstep_g n (&1,f,g) rem &2 = &1
       then &2 - divstep_d n (&1,f,g)
       else &2 + divstep_d n (&1,f,g)) /
      &2,
      (if divstep_d n (&1,f,g) >= &0 /\ divstep_g n (&1,f,g) rem &2 = &1
       then divstep_g n (&1,f,g)
       else divstep_f n (&1,f,g)),
      (if divstep_d n (&1,f,g) >= &0 /\ divstep_g n (&1,f,g) rem &2 = &1
       then (divstep_g n (&1,f,g) - divstep_f n (&1,f,g)) div &2
       else (divstep_g n (&1,f,g) +
             divstep_g n (&1,f,g) rem &2 * divstep_f n (&1,f,g)) div
            &2) [sufficient4] by REWRITE_TAC [REAL_ARITH `&1 + x / &2 = (&2 + x) / &2`], sufficient5;
      (if real_of_int (divstep_d n (&1,f,g)) > &0 /\
          divstep_g n (&1,f,g) rem &2 = &1
       then &1 - real_of_int (divstep_d n (&1,f,g)) / &2,
            divstep_g n (&1,f,g),
            (divstep_g n (&1,f,g) - divstep_f n (&1,f,g)) div &2
       else &1 + real_of_int (divstep_d n (&1,f,g)) / &2,
            divstep_f n (&1,f,g),
            (divstep_g n (&1,f,g) +
             divstep_g n (&1,f,g) rem &2 * divstep_f n (&1,f,g)) div
            &2) =
      real_of_int
      (if divstep_d n (&1,f,g) >= &0 /\ divstep_g n (&1,f,g) rem &2 = &1
       then &2 - divstep_d n (&1,f,g)
       else &2 + divstep_d n (&1,f,g)) /
      &2,
      (if divstep_d n (&1,f,g) >= &0 /\ divstep_g n (&1,f,g) rem &2 = &1
       then divstep_g n (&1,f,g)
       else divstep_f n (&1,f,g)),
      (if divstep_d n (&1,f,g) >= &0 /\ divstep_g n (&1,f,g) rem &2 = &1
       then (divstep_g n (&1,f,g) - divstep_f n (&1,f,g)) div &2
       else (divstep_g n (&1,f,g) +
             divstep_g n (&1,f,g) rem &2 * divstep_f n (&1,f,g)) div
            &2) [sufficient3] by REWRITE_TAC [REAL_ARITH `&1 - x / &2 = (&2 - x) / &2`], sufficient4;
      (if real_of_int (divstep_d n (&1,f,g)) / &2 > &0 /\
          divstep_g n (&1,f,g) rem &2 = &1
       then &1 - real_of_int (divstep_d n (&1,f,g)) / &2,
            divstep_g n (&1,f,g),
            (divstep_g n (&1,f,g) - divstep_f n (&1,f,g)) div &2
       else &1 + real_of_int (divstep_d n (&1,f,g)) / &2,
            divstep_f n (&1,f,g),
            (divstep_g n (&1,f,g) +
             divstep_g n (&1,f,g) rem &2 * divstep_f n (&1,f,g)) div
            &2) =
      real_of_int
      (if divstep_d n (&1,f,g) >= &0 /\ divstep_g n (&1,f,g) rem &2 = &1
       then &2 - divstep_d n (&1,f,g)
       else &2 + divstep_d n (&1,f,g)) /
      &2,
      (if divstep_d n (&1,f,g) >= &0 /\ divstep_g n (&1,f,g) rem &2 = &1
       then divstep_g n (&1,f,g)
       else divstep_f n (&1,f,g)),
      (if divstep_d n (&1,f,g) >= &0 /\ divstep_g n (&1,f,g) rem &2 = &1
       then (divstep_g n (&1,f,g) - divstep_f n (&1,f,g)) div &2
       else (divstep_g n (&1,f,g) +
             divstep_g n (&1,f,g) rem &2 * divstep_f n (&1,f,g)) div
            &2) [sufficient2] by REWRITE_TAC [REAL_ARITH `x / &2 > &0 <=> x > &0`], sufficient3;
      divstep (ITER n divstep (&1 / &2,f,g)) =
      real_of_int
      (if divstep_d n (&1,f,g) >= &0 /\ divstep_g n (&1,f,g) rem &2 = &1
       then &2 - divstep_d n (&1,f,g)
       else &2 + divstep_d n (&1,f,g)) /
      &2,
      (if divstep_d n (&1,f,g) >= &0 /\ divstep_g n (&1,f,g) rem &2 = &1
       then divstep_g n (&1,f,g)
       else divstep_f n (&1,f,g)),
      (if divstep_d n (&1,f,g) >= &0 /\ divstep_g n (&1,f,g) rem &2 = &1
       then (divstep_g n (&1,f,g) - divstep_f n (&1,f,g)) div &2
       else (divstep_g n (&1,f,g) +
             divstep_g n (&1,f,g) rem &2 * divstep_f n (&1,f,g)) div
            &2) [sufficient] by ASM_REWRITE_TAC [int_of_num_th; divstep], hyp, sufficient2;
    qed by REWRITE_TAC [divstep; ITER; DIVSTEP_D; DIVSTEP_F; DIVSTEP_G], sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Extended version of divstep with matrix updates                           *)
(* ------------------------------------------------------------------------- *)

let divstep_mat = define
 `divstep_mat 0 t = imat_I /\
  divstep_mat (SUC n) t =
    imat_mul
     (if divstep_d n t >= &0 /\ divstep_g n t rem &2 = &1
      then vector[vector[&0; &2]; vector[-- &1; &1]]
      else vector[vector[&2; &0];vector[divstep_g n t rem &2; &1]])
     (divstep_mat n t)`;;

let DIVSTEP_MAT = Miz3_inline.prove
 (`!d f g n.
        f rem &2 = &1
        ==> imat_vmul (divstep_mat n (d,f,g)) (vector[f;g]) =
            vector[&2 pow n * divstep_f n (d,f,g);
                   &2 pow n * divstep_g n (d,f,g)]`,
  ("@binding:Divstep/idivstep.ml:289:4:DIVSTEP_MAT:0", {miz|(forall d f g n.
    f rem &2 = &1
    ==> imat_vmul (divstep_mat n (d,f,g)) (vector [f; g]) =
        vector
        [&2 pow n * divstep_f n (d,f,g); &2 pow n * divstep_g n (d,f,g)])
proof
  let d f g be int;
  f rem &2 = &1
  ==> (forall n.
           imat_vmul (divstep_mat n (d,f,g)) (vector [f; g]) =
           vector
           [&2 pow n * divstep_f n (d,f,g);
            &2 pow n * divstep_g n (d,f,g)]) [sufficient]
  proof
    assume f rem &2 = &1 [hyp];
    (imat_vmul (divstep_mat 0 (d,f,g)) (vector [f; g]) =
    vector [&2 pow 0 * divstep_f 0 (d,f,g); &2 pow 0 * divstep_g 0 (d,f,g)]) [base] by ASM_REWRITE_TAC
      [divstep_mat; DIVSTEP_F; DIVSTEP_G; IMAT_I; I_THM; INT_POW; INT_MUL_LID];
    now [step]
      let n be num;
      assume (imat_vmul (divstep_mat n (d,f,g)) (vector [f; g]) =
      vector [&2 pow n * divstep_f n (d,f,g); &2 pow n * divstep_g n (d,f,g)]) [hyp2];
      thus (imat_vmul (divstep_mat (SUC n) (d,f,g)) (vector [f; g]) =
      vector
      [&2 pow SUC n * divstep_f (SUC n) (d,f,g);
       &2 pow SUC n * divstep_g (SUC n) (d,f,g)])
      proof
        (imat_vmul
        (imat_mul
         (if divstep_d n (d,f,g) >= &0 /\ divstep_g n (d,f,g) rem &2 = &1
          then vector [vector [&0; &2]; vector [-- &1; &1]]
          else vector
               [vector [&2; &0]; vector [divstep_g n (d,f,g) rem &2; &1]])
        (divstep_mat n (d,f,g)))
        (vector [f; g]) =
        vector
        [(&2 * &2 pow n) *
         (if divstep_d n (d,f,g) >= &0 /\ divstep_g n (d,f,g) rem &2 = &1
          then divstep_g n (d,f,g)
          else divstep_f n (d,f,g));
         (&2 * &2 pow n) *
         (if divstep_d n (d,f,g) >= &0 /\ divstep_g n (d,f,g) rem &2 = &1
          then (divstep_g n (d,f,g) - divstep_f n (d,f,g)) div &2
          else (divstep_g n (d,f,g) +
                divstep_g n (d,f,g) rem &2 * divstep_f n (d,f,g)) div
               &2)]) [sufficient2]
        proof
          cases;
          suppose divstep_d n (d,f,g) >= &0 /\ divstep_g n (d,f,g) rem &2 = &1 [case_hyp];
            &2 divides divstep_g n (d,f,g) <=> &2 divides divstep_f n (d,f,g) [sufficient13] by (REWRITE_TAC [GSYM (CONJUNCT1 INT_REM_2_DIVIDES)] THEN ASM_SIMP_TAC [DIVSTEP_F_ODD; INT_REM_REM]), hyp, hyp2, case_hyp;
            &2 divides divstep_g n (d,f,g) - divstep_f n (d,f,g) [sufficient12] by REWRITE_TAC [INT_2_DIVIDES_ADD; INT_2_DIVIDES_SUB; INT_2_DIVIDES_MUL], sufficient13;
            &2 * (divstep_g n (d,f,g) - divstep_f n (d,f,g)) div &2 =
            divstep_g n (d,f,g) - divstep_f n (d,f,g) [sufficient11] by REWRITE_TAC [INT_MUL_DIV_EQ], sufficient12;
            divstep_g n (d,f,g) - divstep_f n (d,f,g) =
            &2 * (divstep_g n (d,f,g) - divstep_f n (d,f,g)) div &2 [sufficient10] by CONV_TAC SYM_CONV, hyp, hyp2, case_hyp, sufficient11;
            -- &1 * divstep_f n (d,f,g) + &1 * divstep_g n (d,f,g) =
            &2 * (divstep_g n (d,f,g) - divstep_f n (d,f,g)) div &2 [sufficient9] by REWRITE_TAC [INT_ARITH `-- &1 * x + &1 * y:int = y - x`], sufficient10;
            &2 pow n * (-- &1 * divstep_f n (d,f,g) + &1 * divstep_g n (d,f,g)) =
            &2 pow n * &2 * (divstep_g n (d,f,g) - divstep_f n (d,f,g)) div &2 [sufficient8] by AP_TERM_TAC, sufficient9;
            &2 pow n * -- &1 * divstep_f n (d,f,g) +
            &2 pow n * &1 * divstep_g n (d,f,g) =
            &2 pow n * &2 * (divstep_g n (d,f,g) - divstep_f n (d,f,g)) div &2 [sufficient7] by REWRITE_TAC [GSYM INT_ADD_LDISTRIB; GSYM INT_SUB_LDISTRIB], sufficient8;
            -- &1 * &2 pow n * divstep_f n (d,f,g) +
            &1 * &2 pow n * divstep_g n (d,f,g) =
            &2 * &2 pow n * (divstep_g n (d,f,g) - divstep_f n (d,f,g)) div &2 [sufficient6] by REWRITE_TAC
              [INT_ARITH `(a:int) * x pow n * b = x pow n * a * b`], sufficient7;
            -- &1 * &2 pow n * divstep_f n (d,f,g) +
            &1 * &2 pow n * divstep_g n (d,f,g) =
            (&2 * &2 pow n) * (divstep_g n (d,f,g) - divstep_f n (d,f,g)) div &2 [sufficient5] by REWRITE_TAC [GSYM INT_MUL_ASSOC], sufficient6;
            &0 * &2 pow n * divstep_f n (d,f,g) +
            &2 * &2 pow n * divstep_g n (d,f,g) =
            (&2 * &2 pow n) * divstep_g n (d,f,g) /\
            -- &1 * &2 pow n * divstep_f n (d,f,g) +
            &1 * &2 pow n * divstep_g n (d,f,g) =
            (&2 * &2 pow n) * (divstep_g n (d,f,g) - divstep_f n (d,f,g)) div &2 [sufficient4] by thenl_ CONJ_TAC [INT_ARITH_TAC; ALL_TAC], hyp, hyp2, case_hyp, sufficient5;
            (imat_vmul (vector [vector [&0; &2]; vector [-- &1; &1]])
            (vector
            [&2 pow n * divstep_f n (d,f,g); &2 pow n * divstep_g n (d,f,g)]) =
            vector
            [(&2 * &2 pow n) * divstep_g n (d,f,g);
             (&2 * &2 pow n) * (divstep_g n (d,f,g) - divstep_f n (d,f,g)) div &2]) [sufficient3] by SIMP_TAC
              [imat_vmul; ISUM_2; FORALL_2; VECTOR_2; LAMBDA_BETA; DIMINDEX_2; CART_EQ], hyp, hyp2, case_hyp, sufficient4;
            (imat_vmul
            (imat_mul (vector [vector [&0; &2]; vector [-- &1; &1]])
            (divstep_mat n (d,f,g)))
            (vector [f; g]) =
            vector
            [(&2 * &2 pow n) *
             (if true then divstep_g n (d,f,g) else divstep_f n (d,f,g));
             (&2 * &2 pow n) *
             (if true
              then (divstep_g n (d,f,g) - divstep_f n (d,f,g)) div &2
              else (divstep_g n (d,f,g) +
                    divstep_g n (d,f,g) rem &2 * divstep_f n (d,f,g)) div
                   &2)]) [reduced] by ASM_REWRITE_TAC [IMAT_MUL; o_THM], hyp, hyp2, case_hyp, sufficient3;
          qed by REWRITE_TAC, case_hyp, reduced;
          suppose ~(divstep_d n (d,f,g) >= &0 /\ divstep_g n (d,f,g) rem &2 = &1) [case_hyp2];
            divstep_g n (d,f,g) rem &2 = &0 <=>
            divstep_g n (d,f,g) rem &2 rem &2 = &0 \/
            divstep_f n (d,f,g) rem &2 = &0 [sufficient25] by (ASM_SIMP_TAC [DIVSTEP_F_ODD; INT_REM_REM] THEN INT_ARITH_TAC), hyp, hyp2, case_hyp2;
            &2 divides divstep_g n (d,f,g) <=>
            &2 divides divstep_g n (d,f,g) rem &2 \/ &2 divides divstep_f n (d,f,g) [sufficient24] by REWRITE_TAC [GSYM (CONJUNCT1 INT_REM_2_DIVIDES)], sufficient25;
            &2 divides
            divstep_g n (d,f,g) + divstep_g n (d,f,g) rem &2 * divstep_f n (d,f,g) [sufficient23] by REWRITE_TAC [INT_2_DIVIDES_ADD; INT_2_DIVIDES_SUB; INT_2_DIVIDES_MUL], sufficient24;
            &2 *
            (divstep_g n (d,f,g) +
             divstep_g n (d,f,g) rem &2 * divstep_f n (d,f,g)) div
            &2 =
            divstep_g n (d,f,g) + divstep_g n (d,f,g) rem &2 * divstep_f n (d,f,g) [sufficient22] by REWRITE_TAC [INT_MUL_DIV_EQ], sufficient23;
            divstep_g n (d,f,g) + divstep_g n (d,f,g) rem &2 * divstep_f n (d,f,g) =
            &2 *
            (divstep_g n (d,f,g) +
             divstep_g n (d,f,g) rem &2 * divstep_f n (d,f,g)) div
            &2 [sufficient21] by CONV_TAC SYM_CONV, hyp, hyp2, case_hyp2, sufficient22;
            divstep_g n (d,f,g) rem &2 * divstep_f n (d,f,g) +
            &1 * divstep_g n (d,f,g) =
            &2 *
            (divstep_g n (d,f,g) +
             divstep_g n (d,f,g) rem &2 * divstep_f n (d,f,g)) div
            &2 [sufficient20] by REWRITE_TAC [INT_ARITH `x + &1 * y:int = y + x`], sufficient21;
            &2 pow n *
            (divstep_g n (d,f,g) rem &2 * divstep_f n (d,f,g) +
             &1 * divstep_g n (d,f,g)) =
            &2 pow n *
            &2 *
            (divstep_g n (d,f,g) +
             divstep_g n (d,f,g) rem &2 * divstep_f n (d,f,g)) div
            &2 [sufficient19] by AP_TERM_TAC, sufficient20;
            &2 pow n * divstep_g n (d,f,g) rem &2 * divstep_f n (d,f,g) +
            &2 pow n * &1 * divstep_g n (d,f,g) =
            &2 pow n *
            &2 *
            (divstep_g n (d,f,g) +
             divstep_g n (d,f,g) rem &2 * divstep_f n (d,f,g)) div
            &2 [sufficient18] by REWRITE_TAC [GSYM INT_ADD_LDISTRIB; GSYM INT_SUB_LDISTRIB], sufficient19;
            divstep_g n (d,f,g) rem &2 * &2 pow n * divstep_f n (d,f,g) +
            &1 * &2 pow n * divstep_g n (d,f,g) =
            &2 *
            &2 pow n *
            (divstep_g n (d,f,g) +
             divstep_g n (d,f,g) rem &2 * divstep_f n (d,f,g)) div
            &2 [sufficient17] by REWRITE_TAC
              [INT_ARITH `(a:int) * x pow n * b = x pow n * a * b`], sufficient18;
            divstep_g n (d,f,g) rem &2 * &2 pow n * divstep_f n (d,f,g) +
            &1 * &2 pow n * divstep_g n (d,f,g) =
            (&2 * &2 pow n) *
            (divstep_g n (d,f,g) +
             divstep_g n (d,f,g) rem &2 * divstep_f n (d,f,g)) div
            &2 [sufficient16] by REWRITE_TAC [GSYM INT_MUL_ASSOC], sufficient17;
            &2 * &2 pow n * divstep_f n (d,f,g) +
            &0 * &2 pow n * divstep_g n (d,f,g) =
            (&2 * &2 pow n) * divstep_f n (d,f,g) /\
            divstep_g n (d,f,g) rem &2 * &2 pow n * divstep_f n (d,f,g) +
            &1 * &2 pow n * divstep_g n (d,f,g) =
            (&2 * &2 pow n) *
            (divstep_g n (d,f,g) +
             divstep_g n (d,f,g) rem &2 * divstep_f n (d,f,g)) div
            &2 [sufficient15] by thenl_ CONJ_TAC [INT_ARITH_TAC; ALL_TAC], hyp, hyp2, case_hyp2, sufficient16;
            (imat_vmul
            (vector [vector [&2; &0]; vector [divstep_g n (d,f,g) rem &2; &1]])
            (vector
            [&2 pow n * divstep_f n (d,f,g); &2 pow n * divstep_g n (d,f,g)]) =
            vector
            [(&2 * &2 pow n) * divstep_f n (d,f,g);
             (&2 * &2 pow n) *
             (divstep_g n (d,f,g) +
              divstep_g n (d,f,g) rem &2 * divstep_f n (d,f,g)) div
             &2]) [sufficient14] by SIMP_TAC
              [imat_vmul; ISUM_2; FORALL_2; VECTOR_2; LAMBDA_BETA; DIMINDEX_2; CART_EQ], hyp, hyp2, case_hyp2, sufficient15;
            (imat_vmul
            (imat_mul
             (vector [vector [&2; &0]; vector [divstep_g n (d,f,g) rem &2; &1]])
            (divstep_mat n (d,f,g)))
            (vector [f; g]) =
            vector
            [(&2 * &2 pow n) *
             (if false then divstep_g n (d,f,g) else divstep_f n (d,f,g));
             (&2 * &2 pow n) *
             (if false
              then (divstep_g n (d,f,g) - divstep_f n (d,f,g)) div &2
              else (divstep_g n (d,f,g) +
                    divstep_g n (d,f,g) rem &2 * divstep_f n (d,f,g)) div
                   &2)]) [reduced2] by ASM_REWRITE_TAC [IMAT_MUL; o_THM], hyp, hyp2, case_hyp2, sufficient14;
          qed by REWRITE_TAC, case_hyp2, reduced2;
        end;
      qed by ASM_REWRITE_TAC
        [divstep_mat; DIVSTEP_F; DIVSTEP_G; IMAT_I; I_THM; INT_POW; INT_MUL_LID], hyp, hyp2, sufficient2;
    end;
  qed by INDUCT_TAC, base, step;
qed by REWRITE_TAC [RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

let DIVSTEP_MAT_BOUNDS = Miz3_inline.prove
 (`!n t.
    --(&2 pow n) < divstep_mat n t$1$1 /\ divstep_mat n t$1$1 <= &2 pow n /\
    --(&2 pow n) < divstep_mat n t$1$2 /\ divstep_mat n t$1$2 <= &2 pow n /\
    --(&2 pow n) < divstep_mat n t$2$1 /\ divstep_mat n t$2$1 <= &2 pow n /\
    --(&2 pow n) < divstep_mat n t$2$2 /\ divstep_mat n t$2$2 <= &2 pow n`,
  ("@binding:Divstep/idivstep.ml:315:4:DIVSTEP_MAT_BOUNDS:0", {miz|!n t. (--(&2 pow n) < divstep_mat n t$1$1 /\
divstep_mat n t$1$1 <= &2 pow n /\
--(&2 pow n) < divstep_mat n t$1$2 /\
divstep_mat n t$1$2 <= &2 pow n /\
--(&2 pow n) < divstep_mat n t$2$1 /\
divstep_mat n t$2$1 <= &2 pow n /\
--(&2 pow n) < divstep_mat n t$2$2 /\
divstep_mat n t$2$2 <= &2 pow n)
proof
  forall t n.
      --(&2 pow n) < divstep_mat n t$1$1 /\
      divstep_mat n t$1$1 <= &2 pow n /\
      --(&2 pow n) < divstep_mat n t$1$2 /\
      divstep_mat n t$1$2 <= &2 pow n /\
      --(&2 pow n) < divstep_mat n t$2$1 /\
      divstep_mat n t$2$1 <= &2 pow n /\
      --(&2 pow n) < divstep_mat n t$2$2 /\
      divstep_mat n t$2$2 <= &2 pow n [sufficient]
  proof
    let t be int#int#int;
    --(&2 pow 0) < divstep_mat 0 t$1$1 /\
    divstep_mat 0 t$1$1 <= &2 pow 0 /\
    --(&2 pow 0) < divstep_mat 0 t$1$2 /\
    divstep_mat 0 t$1$2 <= &2 pow 0 /\
    --(&2 pow 0) < divstep_mat 0 t$2$1 /\
    divstep_mat 0 t$2$1 <= &2 pow 0 /\
    --(&2 pow 0) < divstep_mat 0 t$2$2 /\
    divstep_mat 0 t$2$2 <= &2 pow 0 [base]
    proof
      ((((/\) :bool->bool->bool)
        (((int_lt :int->int->bool)
          ((int_neg :int->int)
           (((int_pow :int->num->int)
             ((int_of_num :num->int)
              ((NUMERAL :num->num)
               ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
            ((NUMERAL :num->num) (_0 :num)))))
         (((($) :int^2->num->int)
           (((($) :int^2^2->num->int^2)
             (((lambda) :(num->int^2)->int^2^2)
              (\(i :num).
               (((lambda) :(num->int)->int^2)
                (\(j :num).
                 ((((COND :bool->int->int->int)
                    ((((=) :num->num->bool) (i :num)) (j :num)))
                   ((int_of_num :num->int)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                  ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num)))))))))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
       ((((/\) :bool->bool->bool)
         (((int_le :int->int->bool)
           (((($) :int^2->num->int)
             (((($) :int^2^2->num->int^2)
               (((lambda) :(num->int^2)->int^2^2)
                (\(i :num).
                 (((lambda) :(num->int)->int^2)
                  (\(j :num).
                   ((((COND :bool->int->int->int)
                      ((((=) :num->num->bool) (i :num)) (j :num)))
                     ((int_of_num :num->int)
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                    ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num)))))))))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          (((int_pow :int->num->int)
            ((int_of_num :num->int)
             ((NUMERAL :num->num)
              ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((NUMERAL :num->num) (_0 :num)))))
        ((((/\) :bool->bool->bool)
          (((int_lt :int->int->bool)
            ((int_neg :int->int)
             (((int_pow :int->num->int)
               ((int_of_num :num->int)
                ((NUMERAL :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((NUMERAL :num->num) (_0 :num)))))
           (((($) :int^2->num->int)
             (((($) :int^2^2->num->int^2)
               (((lambda) :(num->int^2)->int^2^2)
                (\(i :num).
                 (((lambda) :(num->int)->int^2)
                  (\(j :num).
                   ((((COND :bool->int->int->int)
                      ((((=) :num->num->bool) (i :num)) (j :num)))
                     ((int_of_num :num->int)
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                    ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num)))))))))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
            ((NUMERAL :num->num)
             ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
         ((((/\) :bool->bool->bool)
           (((int_le :int->int->bool)
             (((($) :int^2->num->int)
               (((($) :int^2^2->num->int^2)
                 (((lambda) :(num->int^2)->int^2^2)
                  (\(i :num).
                   (((lambda) :(num->int)->int^2)
                    (\(j :num).
                     ((((COND :bool->int->int->int)
                        ((((=) :num->num->bool) (i :num)) (j :num)))
                       ((int_of_num :num->int)
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                      ((int_of_num :num->int)
                       ((NUMERAL :num->num) (_0 :num)))))))))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
              ((NUMERAL :num->num)
               ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
            (((int_pow :int->num->int)
              ((int_of_num :num->int)
               ((NUMERAL :num->num)
                ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
             ((NUMERAL :num->num) (_0 :num)))))
          ((((/\) :bool->bool->bool)
            (((int_lt :int->int->bool)
              ((int_neg :int->int)
               (((int_pow :int->num->int)
                 ((int_of_num :num->int)
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                ((NUMERAL :num->num) (_0 :num)))))
             (((($) :int^2->num->int)
               (((($) :int^2^2->num->int^2)
                 (((lambda) :(num->int^2)->int^2^2)
                  (\(i :num).
                   (((lambda) :(num->int)->int^2)
                    (\(j :num).
                     ((((COND :bool->int->int->int)
                        ((((=) :num->num->bool) (i :num)) (j :num)))
                       ((int_of_num :num->int)
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                      ((int_of_num :num->int)
                       ((NUMERAL :num->num) (_0 :num)))))))))
                ((NUMERAL :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((((/\) :bool->bool->bool)
             (((int_le :int->int->bool)
               (((($) :int^2->num->int)
                 (((($) :int^2^2->num->int^2)
                   (((lambda) :(num->int^2)->int^2^2)
                    (\(i :num).
                     (((lambda) :(num->int)->int^2)
                      (\(j :num).
                       ((((COND :bool->int->int->int)
                          ((((=) :num->num->bool) (i :num)) (j :num)))
                         ((int_of_num :num->int)
                          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                        ((int_of_num :num->int)
                         ((NUMERAL :num->num) (_0 :num)))))))))
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
              (((int_pow :int->num->int)
                ((int_of_num :num->int)
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((NUMERAL :num->num) (_0 :num)))))
            ((((/\) :bool->bool->bool)
              (((int_lt :int->int->bool)
                ((int_neg :int->int)
                 (((int_pow :int->num->int)
                   ((int_of_num :num->int)
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((NUMERAL :num->num) (_0 :num)))))
               (((($) :int^2->num->int)
                 (((($) :int^2^2->num->int^2)
                   (((lambda) :(num->int^2)->int^2^2)
                    (\(i :num).
                     (((lambda) :(num->int)->int^2)
                      (\(j :num).
                       ((((COND :bool->int->int->int)
                          ((((=) :num->num->bool) (i :num)) (j :num)))
                         ((int_of_num :num->int)
                          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                        ((int_of_num :num->int)
                         ((NUMERAL :num->num) (_0 :num)))))))))
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                ((NUMERAL :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
             (((int_le :int->int->bool)
               (((($) :int^2->num->int)
                 (((($) :int^2^2->num->int^2)
                   (((lambda) :(num->int^2)->int^2^2)
                    (\(i :num).
                     (((lambda) :(num->int)->int^2)
                      (\(j :num).
                       ((((COND :bool->int->int->int)
                          ((((=) :num->num->bool) (i :num)) (j :num)))
                         ((int_of_num :num->int)
                          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                        ((int_of_num :num->int)
                         ((NUMERAL :num->num) (_0 :num)))))))))
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                ((NUMERAL :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
              (((int_pow :int->num->int)
                ((int_of_num :num->int)
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((NUMERAL :num->num) (_0 :num))))))))))) [sufficient2] by (SIMP_TAC [LAMBDA_BETA; DIMINDEX_2; ARITH] THEN CONV_TAC INT_REDUCE_CONV);
    qed by ASM_REWRITE_TAC [divstep_mat; imat_I], sufficient2;
    now [step]
      let n be num;
      assume --(&2 pow n) < divstep_mat n t$1$1 /\
      divstep_mat n t$1$1 <= &2 pow n /\
      --(&2 pow n) < divstep_mat n t$1$2 /\
      divstep_mat n t$1$2 <= &2 pow n /\
      --(&2 pow n) < divstep_mat n t$2$1 /\
      divstep_mat n t$2$1 <= &2 pow n /\
      --(&2 pow n) < divstep_mat n t$2$2 /\
      divstep_mat n t$2$2 <= &2 pow n [hyp];
      thus --(&2 pow SUC n) < divstep_mat (SUC n) t$1$1 /\
      divstep_mat (SUC n) t$1$1 <= &2 pow SUC n /\
      --(&2 pow SUC n) < divstep_mat (SUC n) t$1$2 /\
      divstep_mat (SUC n) t$1$2 <= &2 pow SUC n /\
      --(&2 pow SUC n) < divstep_mat (SUC n) t$2$1 /\
      divstep_mat (SUC n) t$2$1 <= &2 pow SUC n /\
      --(&2 pow SUC n) < divstep_mat (SUC n) t$2$2 /\
      divstep_mat (SUC n) t$2$2 <= &2 pow SUC n
      proof
        --(&2 pow SUC n) <
        imat_mul
        (if divstep_d n t >= &0 /\ divstep_g n t rem &2 = &1
         then vector [vector [&0; &2]; vector [-- &1; &1]]
         else vector [vector [&2; &0]; vector [divstep_g n t rem &2; &1]])
        (divstep_mat n t)$
        1$
        1 /\
        imat_mul
        (if divstep_d n t >= &0 /\ divstep_g n t rem &2 = &1
         then vector [vector [&0; &2]; vector [-- &1; &1]]
         else vector [vector [&2; &0]; vector [divstep_g n t rem &2; &1]])
        (divstep_mat n t)$
        1$
        1 <=
        &2 pow SUC n /\
        --(&2 pow SUC n) <
        imat_mul
        (if divstep_d n t >= &0 /\ divstep_g n t rem &2 = &1
         then vector [vector [&0; &2]; vector [-- &1; &1]]
         else vector [vector [&2; &0]; vector [divstep_g n t rem &2; &1]])
        (divstep_mat n t)$
        1$
        2 /\
        imat_mul
        (if divstep_d n t >= &0 /\ divstep_g n t rem &2 = &1
         then vector [vector [&0; &2]; vector [-- &1; &1]]
         else vector [vector [&2; &0]; vector [divstep_g n t rem &2; &1]])
        (divstep_mat n t)$
        1$
        2 <=
        &2 pow SUC n /\
        --(&2 pow SUC n) <
        imat_mul
        (if divstep_d n t >= &0 /\ divstep_g n t rem &2 = &1
         then vector [vector [&0; &2]; vector [-- &1; &1]]
         else vector [vector [&2; &0]; vector [divstep_g n t rem &2; &1]])
        (divstep_mat n t)$
        2$
        1 /\
        imat_mul
        (if divstep_d n t >= &0 /\ divstep_g n t rem &2 = &1
         then vector [vector [&0; &2]; vector [-- &1; &1]]
         else vector [vector [&2; &0]; vector [divstep_g n t rem &2; &1]])
        (divstep_mat n t)$
        2$
        1 <=
        &2 pow SUC n /\
        --(&2 pow SUC n) <
        imat_mul
        (if divstep_d n t >= &0 /\ divstep_g n t rem &2 = &1
         then vector [vector [&0; &2]; vector [-- &1; &1]]
         else vector [vector [&2; &0]; vector [divstep_g n t rem &2; &1]])
        (divstep_mat n t)$
        2$
        2 /\
        imat_mul
        (if divstep_d n t >= &0 /\ divstep_g n t rem &2 = &1
         then vector [vector [&0; &2]; vector [-- &1; &1]]
         else vector [vector [&2; &0]; vector [divstep_g n t rem &2; &1]])
        (divstep_mat n t)$
        2$
        2 <=
        &2 pow SUC n [sufficient3]
        proof
          cases;
          suppose divstep_d n t >= &0 /\ divstep_g n t rem &2 = &1 [case_hyp];
            --(&2 pow SUC n) < &0 * divstep_mat n t$1$1 + &2 * divstep_mat n t$2$1 /\
            &0 * divstep_mat n t$1$1 + &2 * divstep_mat n t$2$1 <= &2 pow SUC n /\
            --(&2 pow SUC n) < &0 * divstep_mat n t$1$2 + &2 * divstep_mat n t$2$2 /\
            &0 * divstep_mat n t$1$2 + &2 * divstep_mat n t$2$2 <= &2 pow SUC n /\
            --(&2 pow SUC n) <
            -- &1 * divstep_mat n t$1$1 + &1 * divstep_mat n t$2$1 /\
            -- &1 * divstep_mat n t$1$1 + &1 * divstep_mat n t$2$1 <= &2 pow SUC n /\
            --(&2 pow SUC n) <
            -- &1 * divstep_mat n t$1$2 + &1 * divstep_mat n t$2$2 /\
            -- &1 * divstep_mat n t$1$2 + &1 * divstep_mat n t$2$2 <= &2 pow SUC n [first] by (REWRITE_TAC [INT_POW] THEN ASM_INT_ARITH_TAC), hyp, case_hyp;
            --(&2 pow SUC n) < &0 * divstep_mat n t$1$1 + &2 * divstep_mat n t$2$1 /\
            &0 * divstep_mat n t$1$1 + &2 * divstep_mat n t$2$1 <= &2 pow SUC n /\
            --(&2 pow SUC n) < &0 * divstep_mat n t$1$2 + &2 * divstep_mat n t$2$2 /\
            &0 * divstep_mat n t$1$2 + &2 * divstep_mat n t$2$2 <= &2 pow SUC n /\
            --(&2 pow SUC n) <
            -- &1 * divstep_mat n t$1$1 + &1 * divstep_mat n t$2$1 /\
            -- &1 * divstep_mat n t$1$1 + &1 * divstep_mat n t$2$1 <= &2 pow SUC n /\
            --(&2 pow SUC n) <
            -- &1 * divstep_mat n t$1$2 + &1 * divstep_mat n t$2$2 /\
            -- &1 * divstep_mat n t$1$2 + &1 * divstep_mat n t$2$2 <= &2 pow SUC n [second] by (REWRITE_TAC [INT_POW] THEN ASM_INT_ARITH_TAC), hyp, case_hyp;
            --(&2 pow SUC n) < &0 * divstep_mat n t$1$1 + &2 * divstep_mat n t$2$1 /\
            &0 * divstep_mat n t$1$1 + &2 * divstep_mat n t$2$1 <= &2 pow SUC n /\
            --(&2 pow SUC n) < &0 * divstep_mat n t$1$2 + &2 * divstep_mat n t$2$2 /\
            &0 * divstep_mat n t$1$2 + &2 * divstep_mat n t$2$2 <= &2 pow SUC n /\
            --(&2 pow SUC n) <
            -- &1 * divstep_mat n t$1$1 + &1 * divstep_mat n t$2$1 /\
            -- &1 * divstep_mat n t$1$1 + &1 * divstep_mat n t$2$1 <= &2 pow SUC n /\
            --(&2 pow SUC n) <
            -- &1 * divstep_mat n t$1$2 + &1 * divstep_mat n t$2$2 /\
            -- &1 * divstep_mat n t$1$2 + &1 * divstep_mat n t$2$2 <= &2 pow SUC n [sufficient4] by DISJ_CASES_THEN SUBST1_TAC
              (SPEC `divstep_g n t` INT_REM_2_CASES), hyp, case_hyp, first, second;
            --(&2 pow SUC n) <
            imat_mul (vector [vector [&0; &2]; vector [-- &1; &1]])
            (divstep_mat n t)$
            1$
            1 /\
            imat_mul (vector [vector [&0; &2]; vector [-- &1; &1]])
            (divstep_mat n t)$
            1$
            1 <=
            &2 pow SUC n /\
            --(&2 pow SUC n) <
            imat_mul (vector [vector [&0; &2]; vector [-- &1; &1]])
            (divstep_mat n t)$
            1$
            2 /\
            imat_mul (vector [vector [&0; &2]; vector [-- &1; &1]])
            (divstep_mat n t)$
            1$
            2 <=
            &2 pow SUC n /\
            --(&2 pow SUC n) <
            imat_mul (vector [vector [&0; &2]; vector [-- &1; &1]])
            (divstep_mat n t)$
            2$
            1 /\
            imat_mul (vector [vector [&0; &2]; vector [-- &1; &1]])
            (divstep_mat n t)$
            2$
            1 <=
            &2 pow SUC n /\
            --(&2 pow SUC n) <
            imat_mul (vector [vector [&0; &2]; vector [-- &1; &1]])
            (divstep_mat n t)$
            2$
            2 /\
            imat_mul (vector [vector [&0; &2]; vector [-- &1; &1]])
            (divstep_mat n t)$
            2$
            2 <=
            &2 pow SUC n [reduced] by ASM_SIMP_TAC [imat_mul; LAMBDA_BETA; DIMINDEX_2; ARITH; ISUM_2; VECTOR_2], hyp, case_hyp, sufficient4;
          qed by REWRITE_TAC, case_hyp, reduced;
          suppose ~(divstep_d n t >= &0 /\ divstep_g n t rem &2 = &1) [case_hyp2];
            --(&2 pow SUC n) < &2 * divstep_mat n t$1$1 + &0 * divstep_mat n t$2$1 /\
            &2 * divstep_mat n t$1$1 + &0 * divstep_mat n t$2$1 <= &2 pow SUC n /\
            --(&2 pow SUC n) < &2 * divstep_mat n t$1$2 + &0 * divstep_mat n t$2$2 /\
            &2 * divstep_mat n t$1$2 + &0 * divstep_mat n t$2$2 <= &2 pow SUC n /\
            --(&2 pow SUC n) < &0 * divstep_mat n t$1$1 + &1 * divstep_mat n t$2$1 /\
            &0 * divstep_mat n t$1$1 + &1 * divstep_mat n t$2$1 <= &2 pow SUC n /\
            --(&2 pow SUC n) < &0 * divstep_mat n t$1$2 + &1 * divstep_mat n t$2$2 /\
            &0 * divstep_mat n t$1$2 + &1 * divstep_mat n t$2$2 <= &2 pow SUC n [first2] by (REWRITE_TAC [INT_POW] THEN ASM_INT_ARITH_TAC), hyp, case_hyp2;
            --(&2 pow SUC n) < &2 * divstep_mat n t$1$1 + &0 * divstep_mat n t$2$1 /\
            &2 * divstep_mat n t$1$1 + &0 * divstep_mat n t$2$1 <= &2 pow SUC n /\
            --(&2 pow SUC n) < &2 * divstep_mat n t$1$2 + &0 * divstep_mat n t$2$2 /\
            &2 * divstep_mat n t$1$2 + &0 * divstep_mat n t$2$2 <= &2 pow SUC n /\
            --(&2 pow SUC n) < &1 * divstep_mat n t$1$1 + &1 * divstep_mat n t$2$1 /\
            &1 * divstep_mat n t$1$1 + &1 * divstep_mat n t$2$1 <= &2 pow SUC n /\
            --(&2 pow SUC n) < &1 * divstep_mat n t$1$2 + &1 * divstep_mat n t$2$2 /\
            &1 * divstep_mat n t$1$2 + &1 * divstep_mat n t$2$2 <= &2 pow SUC n [second2] by (REWRITE_TAC [INT_POW] THEN ASM_INT_ARITH_TAC), hyp, case_hyp2;
            --(&2 pow SUC n) < &2 * divstep_mat n t$1$1 + &0 * divstep_mat n t$2$1 /\
            &2 * divstep_mat n t$1$1 + &0 * divstep_mat n t$2$1 <= &2 pow SUC n /\
            --(&2 pow SUC n) < &2 * divstep_mat n t$1$2 + &0 * divstep_mat n t$2$2 /\
            &2 * divstep_mat n t$1$2 + &0 * divstep_mat n t$2$2 <= &2 pow SUC n /\
            --(&2 pow SUC n) <
            divstep_g n t rem &2 * divstep_mat n t$1$1 + &1 * divstep_mat n t$2$1 /\
            divstep_g n t rem &2 * divstep_mat n t$1$1 + &1 * divstep_mat n t$2$1 <=
            &2 pow SUC n /\
            --(&2 pow SUC n) <
            divstep_g n t rem &2 * divstep_mat n t$1$2 + &1 * divstep_mat n t$2$2 /\
            divstep_g n t rem &2 * divstep_mat n t$1$2 + &1 * divstep_mat n t$2$2 <=
            &2 pow SUC n [sufficient5] by DISJ_CASES_THEN SUBST1_TAC
              (SPEC `divstep_g n t` INT_REM_2_CASES), hyp, case_hyp2, first2, second2;
            --(&2 pow SUC n) <
            imat_mul (vector [vector [&2; &0]; vector [divstep_g n t rem &2; &1]])
            (divstep_mat n t)$
            1$
            1 /\
            imat_mul (vector [vector [&2; &0]; vector [divstep_g n t rem &2; &1]])
            (divstep_mat n t)$
            1$
            1 <=
            &2 pow SUC n /\
            --(&2 pow SUC n) <
            imat_mul (vector [vector [&2; &0]; vector [divstep_g n t rem &2; &1]])
            (divstep_mat n t)$
            1$
            2 /\
            imat_mul (vector [vector [&2; &0]; vector [divstep_g n t rem &2; &1]])
            (divstep_mat n t)$
            1$
            2 <=
            &2 pow SUC n /\
            --(&2 pow SUC n) <
            imat_mul (vector [vector [&2; &0]; vector [divstep_g n t rem &2; &1]])
            (divstep_mat n t)$
            2$
            1 /\
            imat_mul (vector [vector [&2; &0]; vector [divstep_g n t rem &2; &1]])
            (divstep_mat n t)$
            2$
            1 <=
            &2 pow SUC n /\
            --(&2 pow SUC n) <
            imat_mul (vector [vector [&2; &0]; vector [divstep_g n t rem &2; &1]])
            (divstep_mat n t)$
            2$
            2 /\
            imat_mul (vector [vector [&2; &0]; vector [divstep_g n t rem &2; &1]])
            (divstep_mat n t)$
            2$
            2 <=
            &2 pow SUC n [reduced2] by ASM_SIMP_TAC [imat_mul; LAMBDA_BETA; DIMINDEX_2; ARITH; ISUM_2; VECTOR_2], hyp, case_hyp2, sufficient5;
          qed by REWRITE_TAC, case_hyp2, reduced2;
        end;
      qed by ASM_REWRITE_TAC [divstep_mat; imat_I], hyp, sufficient3;
    end;
  qed by INDUCT_TAC, base, step;
qed by GEN_REWRITE_TAC I [SWAP_FORALL_THM], sufficient;
|miz}));;

let DIVSTEP_MAT_ABS_BOUNDS = Miz3_inline.prove
 (`!n t.
    --(&2 pow n) < divstep_mat n t$1$1 /\ divstep_mat n t$1$1 <= &2 pow n /\
    --(&2 pow n) < divstep_mat n t$1$2 /\ divstep_mat n t$1$2 <= &2 pow n /\
    --(&2 pow n) < divstep_mat n t$2$1 /\ divstep_mat n t$2$1 <= &2 pow n /\
    --(&2 pow n) < divstep_mat n t$2$2 /\ divstep_mat n t$2$2 <= &2 pow n /\
    abs(divstep_mat n t$1$1) + abs(divstep_mat n t$1$2) <= &2 pow n /\
    abs(divstep_mat n t$2$1) + abs(divstep_mat n t$2$2) <= &2 pow n`,
  ("@binding:Divstep/idivstep.ml:329:4:DIVSTEP_MAT_ABS_BOUNDS:0", {miz|!n t. (--(&2 pow n) < divstep_mat n t$1$1 /\
divstep_mat n t$1$1 <= &2 pow n /\
--(&2 pow n) < divstep_mat n t$1$2 /\
divstep_mat n t$1$2 <= &2 pow n /\
--(&2 pow n) < divstep_mat n t$2$1 /\
divstep_mat n t$2$1 <= &2 pow n /\
--(&2 pow n) < divstep_mat n t$2$2 /\
divstep_mat n t$2$2 <= &2 pow n /\
abs (divstep_mat n t$1$1) + abs (divstep_mat n t$1$2) <= &2 pow n /\
abs (divstep_mat n t$2$1) + abs (divstep_mat n t$2$2) <= &2 pow n)
proof
  forall t n.
      --(&2 pow n) < divstep_mat n t$1$1 /\
      divstep_mat n t$1$1 <= &2 pow n /\
      --(&2 pow n) < divstep_mat n t$1$2 /\
      divstep_mat n t$1$2 <= &2 pow n /\
      --(&2 pow n) < divstep_mat n t$2$1 /\
      divstep_mat n t$2$1 <= &2 pow n /\
      --(&2 pow n) < divstep_mat n t$2$2 /\
      divstep_mat n t$2$2 <= &2 pow n /\
      abs (divstep_mat n t$1$1) + abs (divstep_mat n t$1$2) <= &2 pow n /\
      abs (divstep_mat n t$2$1) + abs (divstep_mat n t$2$2) <= &2 pow n [sufficient]
  proof
    let t be int#int#int;
    --(&2 pow 0) < divstep_mat 0 t$1$1 /\
    divstep_mat 0 t$1$1 <= &2 pow 0 /\
    --(&2 pow 0) < divstep_mat 0 t$1$2 /\
    divstep_mat 0 t$1$2 <= &2 pow 0 /\
    --(&2 pow 0) < divstep_mat 0 t$2$1 /\
    divstep_mat 0 t$2$1 <= &2 pow 0 /\
    --(&2 pow 0) < divstep_mat 0 t$2$2 /\
    divstep_mat 0 t$2$2 <= &2 pow 0 /\
    abs (divstep_mat 0 t$1$1) + abs (divstep_mat 0 t$1$2) <= &2 pow 0 /\
    abs (divstep_mat 0 t$2$1) + abs (divstep_mat 0 t$2$2) <= &2 pow 0 [base]
    proof
      ((((/\) :bool->bool->bool)
        (((int_lt :int->int->bool)
          ((int_neg :int->int)
           (((int_pow :int->num->int)
             ((int_of_num :num->int)
              ((NUMERAL :num->num)
               ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
            ((NUMERAL :num->num) (_0 :num)))))
         (((($) :int^2->num->int)
           (((($) :int^2^2->num->int^2)
             (((lambda) :(num->int^2)->int^2^2)
              (\(i :num).
               (((lambda) :(num->int)->int^2)
                (\(j :num).
                 ((((COND :bool->int->int->int)
                    ((((=) :num->num->bool) (i :num)) (j :num)))
                   ((int_of_num :num->int)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                  ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num)))))))))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
       ((((/\) :bool->bool->bool)
         (((int_le :int->int->bool)
           (((($) :int^2->num->int)
             (((($) :int^2^2->num->int^2)
               (((lambda) :(num->int^2)->int^2^2)
                (\(i :num).
                 (((lambda) :(num->int)->int^2)
                  (\(j :num).
                   ((((COND :bool->int->int->int)
                      ((((=) :num->num->bool) (i :num)) (j :num)))
                     ((int_of_num :num->int)
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                    ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num)))))))))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
          (((int_pow :int->num->int)
            ((int_of_num :num->int)
             ((NUMERAL :num->num)
              ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((NUMERAL :num->num) (_0 :num)))))
        ((((/\) :bool->bool->bool)
          (((int_lt :int->int->bool)
            ((int_neg :int->int)
             (((int_pow :int->num->int)
               ((int_of_num :num->int)
                ((NUMERAL :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((NUMERAL :num->num) (_0 :num)))))
           (((($) :int^2->num->int)
             (((($) :int^2^2->num->int^2)
               (((lambda) :(num->int^2)->int^2^2)
                (\(i :num).
                 (((lambda) :(num->int)->int^2)
                  (\(j :num).
                   ((((COND :bool->int->int->int)
                      ((((=) :num->num->bool) (i :num)) (j :num)))
                     ((int_of_num :num->int)
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                    ((int_of_num :num->int) ((NUMERAL :num->num) (_0 :num)))))))))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
            ((NUMERAL :num->num)
             ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
         ((((/\) :bool->bool->bool)
           (((int_le :int->int->bool)
             (((($) :int^2->num->int)
               (((($) :int^2^2->num->int^2)
                 (((lambda) :(num->int^2)->int^2^2)
                  (\(i :num).
                   (((lambda) :(num->int)->int^2)
                    (\(j :num).
                     ((((COND :bool->int->int->int)
                        ((((=) :num->num->bool) (i :num)) (j :num)))
                       ((int_of_num :num->int)
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                      ((int_of_num :num->int)
                       ((NUMERAL :num->num) (_0 :num)))))))))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
              ((NUMERAL :num->num)
               ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
            (((int_pow :int->num->int)
              ((int_of_num :num->int)
               ((NUMERAL :num->num)
                ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
             ((NUMERAL :num->num) (_0 :num)))))
          ((((/\) :bool->bool->bool)
            (((int_lt :int->int->bool)
              ((int_neg :int->int)
               (((int_pow :int->num->int)
                 ((int_of_num :num->int)
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                ((NUMERAL :num->num) (_0 :num)))))
             (((($) :int^2->num->int)
               (((($) :int^2^2->num->int^2)
                 (((lambda) :(num->int^2)->int^2^2)
                  (\(i :num).
                   (((lambda) :(num->int)->int^2)
                    (\(j :num).
                     ((((COND :bool->int->int->int)
                        ((((=) :num->num->bool) (i :num)) (j :num)))
                       ((int_of_num :num->int)
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                      ((int_of_num :num->int)
                       ((NUMERAL :num->num) (_0 :num)))))))))
                ((NUMERAL :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((((/\) :bool->bool->bool)
             (((int_le :int->int->bool)
               (((($) :int^2->num->int)
                 (((($) :int^2^2->num->int^2)
                   (((lambda) :(num->int^2)->int^2^2)
                    (\(i :num).
                     (((lambda) :(num->int)->int^2)
                      (\(j :num).
                       ((((COND :bool->int->int->int)
                          ((((=) :num->num->bool) (i :num)) (j :num)))
                         ((int_of_num :num->int)
                          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                        ((int_of_num :num->int)
                         ((NUMERAL :num->num) (_0 :num)))))))))
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
              (((int_pow :int->num->int)
                ((int_of_num :num->int)
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((NUMERAL :num->num) (_0 :num)))))
            ((((/\) :bool->bool->bool)
              (((int_lt :int->int->bool)
                ((int_neg :int->int)
                 (((int_pow :int->num->int)
                   ((int_of_num :num->int)
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((NUMERAL :num->num) (_0 :num)))))
               (((($) :int^2->num->int)
                 (((($) :int^2^2->num->int^2)
                   (((lambda) :(num->int^2)->int^2^2)
                    (\(i :num).
                     (((lambda) :(num->int)->int^2)
                      (\(j :num).
                       ((((COND :bool->int->int->int)
                          ((((=) :num->num->bool) (i :num)) (j :num)))
                         ((int_of_num :num->int)
                          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                        ((int_of_num :num->int)
                         ((NUMERAL :num->num) (_0 :num)))))))))
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                ((NUMERAL :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))
             ((((/\) :bool->bool->bool)
               (((int_le :int->int->bool)
                 (((($) :int^2->num->int)
                   (((($) :int^2^2->num->int^2)
                     (((lambda) :(num->int^2)->int^2^2)
                      (\(i :num).
                       (((lambda) :(num->int)->int^2)
                        (\(j :num).
                         ((((COND :bool->int->int->int)
                            ((((=) :num->num->bool) (i :num)) (j :num)))
                           ((int_of_num :num->int)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))))
                          ((int_of_num :num->int)
                           ((NUMERAL :num->num) (_0 :num)))))))))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                (((int_pow :int->num->int)
                  ((int_of_num :num->int)
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((NUMERAL :num->num) (_0 :num)))))
              ((((/\) :bool->bool->bool)
                (((int_le :int->int->bool)
                  (((int_add :int->int->int)
                    ((int_abs :int->int)
                     (((($) :int^2->num->int)
                       (((($) :int^2^2->num->int^2)
                         (((lambda) :(num->int^2)->int^2^2)
                          (\(i :num).
                           (((lambda) :(num->int)->int^2)
                            (\(j :num).
                             ((((COND :bool->int->int->int)
                                ((((=) :num->num->bool) (i :num)) (j :num)))
                               ((int_of_num :num->int)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))
                              ((int_of_num :num->int)
                               ((NUMERAL :num->num) (_0 :num)))))))))
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                   ((int_abs :int->int)
                    (((($) :int^2->num->int)
                      (((($) :int^2^2->num->int^2)
                        (((lambda) :(num->int^2)->int^2^2)
                         (\(i :num).
                          (((lambda) :(num->int)->int^2)
                           (\(j :num).
                            ((((COND :bool->int->int->int)
                               ((((=) :num->num->bool) (i :num)) (j :num)))
                              ((int_of_num :num->int)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num)))))
                             ((int_of_num :num->int)
                              ((NUMERAL :num->num) (_0 :num)))))))))
                       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                 (((int_pow :int->num->int)
                   ((int_of_num :num->int)
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((NUMERAL :num->num) (_0 :num)))))
               (((int_le :int->int->bool)
                 (((int_add :int->int->int)
                   ((int_abs :int->int)
                    (((($) :int^2->num->int)
                      (((($) :int^2^2->num->int^2)
                        (((lambda) :(num->int^2)->int^2^2)
                         (\(i :num).
                          (((lambda) :(num->int)->int^2)
                           (\(j :num).
                            ((((COND :bool->int->int->int)
                               ((((=) :num->num->bool) (i :num)) (j :num)))
                              ((int_of_num :num->int)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num)))))
                             ((int_of_num :num->int)
                              ((NUMERAL :num->num) (_0 :num)))))))))
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((int_abs :int->int)
                   (((($) :int^2->num->int)
                     (((($) :int^2^2->num->int^2)
                       (((lambda) :(num->int^2)->int^2^2)
                        (\(i :num).
                         (((lambda) :(num->int)->int^2)
                          (\(j :num).
                           ((((COND :bool->int->int->int)
                              ((((=) :num->num->bool) (i :num)) (j :num)))
                             ((int_of_num :num->int)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num)))))
                            ((int_of_num :num->int)
                             ((NUMERAL :num->num) (_0 :num)))))))))
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
                (((int_pow :int->num->int)
                  ((int_of_num :num->int)
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((NUMERAL :num->num) (_0 :num))))))))))))) [sufficient2] by (SIMP_TAC [LAMBDA_BETA; DIMINDEX_2; ARITH] THEN CONV_TAC INT_REDUCE_CONV);
    qed by ASM_REWRITE_TAC [divstep_mat; imat_I], sufficient2;
    now [step]
      let n be num;
      assume --(&2 pow n) < divstep_mat n t$1$1 /\
      divstep_mat n t$1$1 <= &2 pow n /\
      --(&2 pow n) < divstep_mat n t$1$2 /\
      divstep_mat n t$1$2 <= &2 pow n /\
      --(&2 pow n) < divstep_mat n t$2$1 /\
      divstep_mat n t$2$1 <= &2 pow n /\
      --(&2 pow n) < divstep_mat n t$2$2 /\
      divstep_mat n t$2$2 <= &2 pow n /\
      abs (divstep_mat n t$1$1) + abs (divstep_mat n t$1$2) <= &2 pow n /\
      abs (divstep_mat n t$2$1) + abs (divstep_mat n t$2$2) <= &2 pow n [hyp];
      thus --(&2 pow SUC n) < divstep_mat (SUC n) t$1$1 /\
      divstep_mat (SUC n) t$1$1 <= &2 pow SUC n /\
      --(&2 pow SUC n) < divstep_mat (SUC n) t$1$2 /\
      divstep_mat (SUC n) t$1$2 <= &2 pow SUC n /\
      --(&2 pow SUC n) < divstep_mat (SUC n) t$2$1 /\
      divstep_mat (SUC n) t$2$1 <= &2 pow SUC n /\
      --(&2 pow SUC n) < divstep_mat (SUC n) t$2$2 /\
      divstep_mat (SUC n) t$2$2 <= &2 pow SUC n /\
      abs (divstep_mat (SUC n) t$1$1) + abs (divstep_mat (SUC n) t$1$2) <=
      &2 pow SUC n /\
      abs (divstep_mat (SUC n) t$2$1) + abs (divstep_mat (SUC n) t$2$2) <=
      &2 pow SUC n
      proof
        --(&2 pow SUC n) <
        imat_mul
        (if divstep_d n t >= &0 /\ divstep_g n t rem &2 = &1
         then vector [vector [&0; &2]; vector [-- &1; &1]]
         else vector [vector [&2; &0]; vector [divstep_g n t rem &2; &1]])
        (divstep_mat n t)$
        1$
        1 /\
        imat_mul
        (if divstep_d n t >= &0 /\ divstep_g n t rem &2 = &1
         then vector [vector [&0; &2]; vector [-- &1; &1]]
         else vector [vector [&2; &0]; vector [divstep_g n t rem &2; &1]])
        (divstep_mat n t)$
        1$
        1 <=
        &2 pow SUC n /\
        --(&2 pow SUC n) <
        imat_mul
        (if divstep_d n t >= &0 /\ divstep_g n t rem &2 = &1
         then vector [vector [&0; &2]; vector [-- &1; &1]]
         else vector [vector [&2; &0]; vector [divstep_g n t rem &2; &1]])
        (divstep_mat n t)$
        1$
        2 /\
        imat_mul
        (if divstep_d n t >= &0 /\ divstep_g n t rem &2 = &1
         then vector [vector [&0; &2]; vector [-- &1; &1]]
         else vector [vector [&2; &0]; vector [divstep_g n t rem &2; &1]])
        (divstep_mat n t)$
        1$
        2 <=
        &2 pow SUC n /\
        --(&2 pow SUC n) <
        imat_mul
        (if divstep_d n t >= &0 /\ divstep_g n t rem &2 = &1
         then vector [vector [&0; &2]; vector [-- &1; &1]]
         else vector [vector [&2; &0]; vector [divstep_g n t rem &2; &1]])
        (divstep_mat n t)$
        2$
        1 /\
        imat_mul
        (if divstep_d n t >= &0 /\ divstep_g n t rem &2 = &1
         then vector [vector [&0; &2]; vector [-- &1; &1]]
         else vector [vector [&2; &0]; vector [divstep_g n t rem &2; &1]])
        (divstep_mat n t)$
        2$
        1 <=
        &2 pow SUC n /\
        --(&2 pow SUC n) <
        imat_mul
        (if divstep_d n t >= &0 /\ divstep_g n t rem &2 = &1
         then vector [vector [&0; &2]; vector [-- &1; &1]]
         else vector [vector [&2; &0]; vector [divstep_g n t rem &2; &1]])
        (divstep_mat n t)$
        2$
        2 /\
        imat_mul
        (if divstep_d n t >= &0 /\ divstep_g n t rem &2 = &1
         then vector [vector [&0; &2]; vector [-- &1; &1]]
         else vector [vector [&2; &0]; vector [divstep_g n t rem &2; &1]])
        (divstep_mat n t)$
        2$
        2 <=
        &2 pow SUC n /\
        abs
        (imat_mul
         (if divstep_d n t >= &0 /\ divstep_g n t rem &2 = &1
          then vector [vector [&0; &2]; vector [-- &1; &1]]
          else vector [vector [&2; &0]; vector [divstep_g n t rem &2; &1]])
         (divstep_mat n t)$
         1$
         1) +
        abs
        (imat_mul
         (if divstep_d n t >= &0 /\ divstep_g n t rem &2 = &1
          then vector [vector [&0; &2]; vector [-- &1; &1]]
          else vector [vector [&2; &0]; vector [divstep_g n t rem &2; &1]])
         (divstep_mat n t)$
         1$
         2) <=
        &2 pow SUC n /\
        abs
        (imat_mul
         (if divstep_d n t >= &0 /\ divstep_g n t rem &2 = &1
          then vector [vector [&0; &2]; vector [-- &1; &1]]
          else vector [vector [&2; &0]; vector [divstep_g n t rem &2; &1]])
         (divstep_mat n t)$
         2$
         1) +
        abs
        (imat_mul
         (if divstep_d n t >= &0 /\ divstep_g n t rem &2 = &1
          then vector [vector [&0; &2]; vector [-- &1; &1]]
          else vector [vector [&2; &0]; vector [divstep_g n t rem &2; &1]])
         (divstep_mat n t)$
         2$
         2) <=
        &2 pow SUC n [sufficient3]
        proof
          cases;
          suppose divstep_d n t >= &0 /\ divstep_g n t rem &2 = &1 [case_hyp];
            --(&2 pow SUC n) < &0 * divstep_mat n t$1$1 + &2 * divstep_mat n t$2$1 /\
            &0 * divstep_mat n t$1$1 + &2 * divstep_mat n t$2$1 <= &2 pow SUC n /\
            --(&2 pow SUC n) < &0 * divstep_mat n t$1$2 + &2 * divstep_mat n t$2$2 /\
            &0 * divstep_mat n t$1$2 + &2 * divstep_mat n t$2$2 <= &2 pow SUC n /\
            --(&2 pow SUC n) <
            -- &1 * divstep_mat n t$1$1 + &1 * divstep_mat n t$2$1 /\
            -- &1 * divstep_mat n t$1$1 + &1 * divstep_mat n t$2$1 <= &2 pow SUC n /\
            --(&2 pow SUC n) <
            -- &1 * divstep_mat n t$1$2 + &1 * divstep_mat n t$2$2 /\
            -- &1 * divstep_mat n t$1$2 + &1 * divstep_mat n t$2$2 <= &2 pow SUC n /\
            abs (&0 * divstep_mat n t$1$1 + &2 * divstep_mat n t$2$1) +
            abs (&0 * divstep_mat n t$1$2 + &2 * divstep_mat n t$2$2) <=
            &2 pow SUC n /\
            abs (-- &1 * divstep_mat n t$1$1 + &1 * divstep_mat n t$2$1) +
            abs (-- &1 * divstep_mat n t$1$2 + &1 * divstep_mat n t$2$2) <=
            &2 pow SUC n [first] by (REWRITE_TAC [INT_POW] THEN ASM_INT_ARITH_TAC), hyp, case_hyp;
            --(&2 pow SUC n) < &0 * divstep_mat n t$1$1 + &2 * divstep_mat n t$2$1 /\
            &0 * divstep_mat n t$1$1 + &2 * divstep_mat n t$2$1 <= &2 pow SUC n /\
            --(&2 pow SUC n) < &0 * divstep_mat n t$1$2 + &2 * divstep_mat n t$2$2 /\
            &0 * divstep_mat n t$1$2 + &2 * divstep_mat n t$2$2 <= &2 pow SUC n /\
            --(&2 pow SUC n) <
            -- &1 * divstep_mat n t$1$1 + &1 * divstep_mat n t$2$1 /\
            -- &1 * divstep_mat n t$1$1 + &1 * divstep_mat n t$2$1 <= &2 pow SUC n /\
            --(&2 pow SUC n) <
            -- &1 * divstep_mat n t$1$2 + &1 * divstep_mat n t$2$2 /\
            -- &1 * divstep_mat n t$1$2 + &1 * divstep_mat n t$2$2 <= &2 pow SUC n /\
            abs (&0 * divstep_mat n t$1$1 + &2 * divstep_mat n t$2$1) +
            abs (&0 * divstep_mat n t$1$2 + &2 * divstep_mat n t$2$2) <=
            &2 pow SUC n /\
            abs (-- &1 * divstep_mat n t$1$1 + &1 * divstep_mat n t$2$1) +
            abs (-- &1 * divstep_mat n t$1$2 + &1 * divstep_mat n t$2$2) <=
            &2 pow SUC n [second] by (REWRITE_TAC [INT_POW] THEN ASM_INT_ARITH_TAC), hyp, case_hyp;
            --(&2 pow SUC n) < &0 * divstep_mat n t$1$1 + &2 * divstep_mat n t$2$1 /\
            &0 * divstep_mat n t$1$1 + &2 * divstep_mat n t$2$1 <= &2 pow SUC n /\
            --(&2 pow SUC n) < &0 * divstep_mat n t$1$2 + &2 * divstep_mat n t$2$2 /\
            &0 * divstep_mat n t$1$2 + &2 * divstep_mat n t$2$2 <= &2 pow SUC n /\
            --(&2 pow SUC n) <
            -- &1 * divstep_mat n t$1$1 + &1 * divstep_mat n t$2$1 /\
            -- &1 * divstep_mat n t$1$1 + &1 * divstep_mat n t$2$1 <= &2 pow SUC n /\
            --(&2 pow SUC n) <
            -- &1 * divstep_mat n t$1$2 + &1 * divstep_mat n t$2$2 /\
            -- &1 * divstep_mat n t$1$2 + &1 * divstep_mat n t$2$2 <= &2 pow SUC n /\
            abs (&0 * divstep_mat n t$1$1 + &2 * divstep_mat n t$2$1) +
            abs (&0 * divstep_mat n t$1$2 + &2 * divstep_mat n t$2$2) <=
            &2 pow SUC n /\
            abs (-- &1 * divstep_mat n t$1$1 + &1 * divstep_mat n t$2$1) +
            abs (-- &1 * divstep_mat n t$1$2 + &1 * divstep_mat n t$2$2) <=
            &2 pow SUC n [sufficient4] by DISJ_CASES_THEN SUBST1_TAC
              (SPEC `divstep_g n t` INT_REM_2_CASES), hyp, case_hyp, first, second;
            --(&2 pow SUC n) <
            imat_mul (vector [vector [&0; &2]; vector [-- &1; &1]])
            (divstep_mat n t)$
            1$
            1 /\
            imat_mul (vector [vector [&0; &2]; vector [-- &1; &1]])
            (divstep_mat n t)$
            1$
            1 <=
            &2 pow SUC n /\
            --(&2 pow SUC n) <
            imat_mul (vector [vector [&0; &2]; vector [-- &1; &1]])
            (divstep_mat n t)$
            1$
            2 /\
            imat_mul (vector [vector [&0; &2]; vector [-- &1; &1]])
            (divstep_mat n t)$
            1$
            2 <=
            &2 pow SUC n /\
            --(&2 pow SUC n) <
            imat_mul (vector [vector [&0; &2]; vector [-- &1; &1]])
            (divstep_mat n t)$
            2$
            1 /\
            imat_mul (vector [vector [&0; &2]; vector [-- &1; &1]])
            (divstep_mat n t)$
            2$
            1 <=
            &2 pow SUC n /\
            --(&2 pow SUC n) <
            imat_mul (vector [vector [&0; &2]; vector [-- &1; &1]])
            (divstep_mat n t)$
            2$
            2 /\
            imat_mul (vector [vector [&0; &2]; vector [-- &1; &1]])
            (divstep_mat n t)$
            2$
            2 <=
            &2 pow SUC n /\
            abs
            (imat_mul (vector [vector [&0; &2]; vector [-- &1; &1]])
             (divstep_mat n t)$
             1$
             1) +
            abs
            (imat_mul (vector [vector [&0; &2]; vector [-- &1; &1]])
             (divstep_mat n t)$
             1$
             2) <=
            &2 pow SUC n /\
            abs
            (imat_mul (vector [vector [&0; &2]; vector [-- &1; &1]])
             (divstep_mat n t)$
             2$
             1) +
            abs
            (imat_mul (vector [vector [&0; &2]; vector [-- &1; &1]])
             (divstep_mat n t)$
             2$
             2) <=
            &2 pow SUC n [reduced] by ASM_SIMP_TAC [imat_mul; LAMBDA_BETA; DIMINDEX_2; ARITH; ISUM_2; VECTOR_2], hyp, case_hyp, sufficient4;
          qed by REWRITE_TAC, case_hyp, reduced;
          suppose ~(divstep_d n t >= &0 /\ divstep_g n t rem &2 = &1) [case_hyp2];
            --(&2 pow SUC n) < &2 * divstep_mat n t$1$1 + &0 * divstep_mat n t$2$1 /\
            &2 * divstep_mat n t$1$1 + &0 * divstep_mat n t$2$1 <= &2 pow SUC n /\
            --(&2 pow SUC n) < &2 * divstep_mat n t$1$2 + &0 * divstep_mat n t$2$2 /\
            &2 * divstep_mat n t$1$2 + &0 * divstep_mat n t$2$2 <= &2 pow SUC n /\
            --(&2 pow SUC n) < &0 * divstep_mat n t$1$1 + &1 * divstep_mat n t$2$1 /\
            &0 * divstep_mat n t$1$1 + &1 * divstep_mat n t$2$1 <= &2 pow SUC n /\
            --(&2 pow SUC n) < &0 * divstep_mat n t$1$2 + &1 * divstep_mat n t$2$2 /\
            &0 * divstep_mat n t$1$2 + &1 * divstep_mat n t$2$2 <= &2 pow SUC n /\
            abs (&2 * divstep_mat n t$1$1 + &0 * divstep_mat n t$2$1) +
            abs (&2 * divstep_mat n t$1$2 + &0 * divstep_mat n t$2$2) <=
            &2 pow SUC n /\
            abs (&0 * divstep_mat n t$1$1 + &1 * divstep_mat n t$2$1) +
            abs (&0 * divstep_mat n t$1$2 + &1 * divstep_mat n t$2$2) <=
            &2 pow SUC n [first2] by (REWRITE_TAC [INT_POW] THEN ASM_INT_ARITH_TAC), hyp, case_hyp2;
            --(&2 pow SUC n) < &2 * divstep_mat n t$1$1 + &0 * divstep_mat n t$2$1 /\
            &2 * divstep_mat n t$1$1 + &0 * divstep_mat n t$2$1 <= &2 pow SUC n /\
            --(&2 pow SUC n) < &2 * divstep_mat n t$1$2 + &0 * divstep_mat n t$2$2 /\
            &2 * divstep_mat n t$1$2 + &0 * divstep_mat n t$2$2 <= &2 pow SUC n /\
            --(&2 pow SUC n) < &1 * divstep_mat n t$1$1 + &1 * divstep_mat n t$2$1 /\
            &1 * divstep_mat n t$1$1 + &1 * divstep_mat n t$2$1 <= &2 pow SUC n /\
            --(&2 pow SUC n) < &1 * divstep_mat n t$1$2 + &1 * divstep_mat n t$2$2 /\
            &1 * divstep_mat n t$1$2 + &1 * divstep_mat n t$2$2 <= &2 pow SUC n /\
            abs (&2 * divstep_mat n t$1$1 + &0 * divstep_mat n t$2$1) +
            abs (&2 * divstep_mat n t$1$2 + &0 * divstep_mat n t$2$2) <=
            &2 pow SUC n /\
            abs (&1 * divstep_mat n t$1$1 + &1 * divstep_mat n t$2$1) +
            abs (&1 * divstep_mat n t$1$2 + &1 * divstep_mat n t$2$2) <=
            &2 pow SUC n [second2] by (REWRITE_TAC [INT_POW] THEN ASM_INT_ARITH_TAC), hyp, case_hyp2;
            --(&2 pow SUC n) < &2 * divstep_mat n t$1$1 + &0 * divstep_mat n t$2$1 /\
            &2 * divstep_mat n t$1$1 + &0 * divstep_mat n t$2$1 <= &2 pow SUC n /\
            --(&2 pow SUC n) < &2 * divstep_mat n t$1$2 + &0 * divstep_mat n t$2$2 /\
            &2 * divstep_mat n t$1$2 + &0 * divstep_mat n t$2$2 <= &2 pow SUC n /\
            --(&2 pow SUC n) <
            divstep_g n t rem &2 * divstep_mat n t$1$1 + &1 * divstep_mat n t$2$1 /\
            divstep_g n t rem &2 * divstep_mat n t$1$1 + &1 * divstep_mat n t$2$1 <=
            &2 pow SUC n /\
            --(&2 pow SUC n) <
            divstep_g n t rem &2 * divstep_mat n t$1$2 + &1 * divstep_mat n t$2$2 /\
            divstep_g n t rem &2 * divstep_mat n t$1$2 + &1 * divstep_mat n t$2$2 <=
            &2 pow SUC n /\
            abs (&2 * divstep_mat n t$1$1 + &0 * divstep_mat n t$2$1) +
            abs (&2 * divstep_mat n t$1$2 + &0 * divstep_mat n t$2$2) <=
            &2 pow SUC n /\
            abs
            (divstep_g n t rem &2 * divstep_mat n t$1$1 + &1 * divstep_mat n t$2$1) +
            abs
            (divstep_g n t rem &2 * divstep_mat n t$1$2 + &1 * divstep_mat n t$2$2) <=
            &2 pow SUC n [sufficient5] by DISJ_CASES_THEN SUBST1_TAC
              (SPEC `divstep_g n t` INT_REM_2_CASES), hyp, case_hyp2, first2, second2;
            --(&2 pow SUC n) <
            imat_mul (vector [vector [&2; &0]; vector [divstep_g n t rem &2; &1]])
            (divstep_mat n t)$
            1$
            1 /\
            imat_mul (vector [vector [&2; &0]; vector [divstep_g n t rem &2; &1]])
            (divstep_mat n t)$
            1$
            1 <=
            &2 pow SUC n /\
            --(&2 pow SUC n) <
            imat_mul (vector [vector [&2; &0]; vector [divstep_g n t rem &2; &1]])
            (divstep_mat n t)$
            1$
            2 /\
            imat_mul (vector [vector [&2; &0]; vector [divstep_g n t rem &2; &1]])
            (divstep_mat n t)$
            1$
            2 <=
            &2 pow SUC n /\
            --(&2 pow SUC n) <
            imat_mul (vector [vector [&2; &0]; vector [divstep_g n t rem &2; &1]])
            (divstep_mat n t)$
            2$
            1 /\
            imat_mul (vector [vector [&2; &0]; vector [divstep_g n t rem &2; &1]])
            (divstep_mat n t)$
            2$
            1 <=
            &2 pow SUC n /\
            --(&2 pow SUC n) <
            imat_mul (vector [vector [&2; &0]; vector [divstep_g n t rem &2; &1]])
            (divstep_mat n t)$
            2$
            2 /\
            imat_mul (vector [vector [&2; &0]; vector [divstep_g n t rem &2; &1]])
            (divstep_mat n t)$
            2$
            2 <=
            &2 pow SUC n /\
            abs
            (imat_mul (vector [vector [&2; &0]; vector [divstep_g n t rem &2; &1]])
             (divstep_mat n t)$
             1$
             1) +
            abs
            (imat_mul (vector [vector [&2; &0]; vector [divstep_g n t rem &2; &1]])
             (divstep_mat n t)$
             1$
             2) <=
            &2 pow SUC n /\
            abs
            (imat_mul (vector [vector [&2; &0]; vector [divstep_g n t rem &2; &1]])
             (divstep_mat n t)$
             2$
             1) +
            abs
            (imat_mul (vector [vector [&2; &0]; vector [divstep_g n t rem &2; &1]])
             (divstep_mat n t)$
             2$
             2) <=
            &2 pow SUC n [reduced2] by ASM_SIMP_TAC [imat_mul; LAMBDA_BETA; DIMINDEX_2; ARITH; ISUM_2; VECTOR_2], hyp, case_hyp2, sufficient5;
          qed by REWRITE_TAC, case_hyp2, reduced2;
        end;
      qed by ASM_REWRITE_TAC [divstep_mat; imat_I], hyp, sufficient3;
    end;
  qed by INDUCT_TAC, base, step;
qed by GEN_REWRITE_TAC I [SWAP_FORALL_THM], sufficient;
|miz}));;

let DIVSTEP_MAT_ADD = Miz3_inline.prove
 (`divstep_mat (m + n) t =
   imat_mul (divstep_mat m (divstep_d n t,divstep_f n t,divstep_g n t))
            (divstep_mat n t)`,
  ("@binding:Divstep/idivstep.ml:345:4:DIVSTEP_MAT_ADD:0", {miz|parameter m n be num;
parameter t be int#int#int;
divstep_mat (m + n) t =
imat_mul (divstep_mat m (divstep_d n t,divstep_f n t,divstep_g n t))
(divstep_mat n t)
proof
  divstep_mat (0 + n) t =
  imat_mul (divstep_mat 0 (divstep_d n t,divstep_f n t,divstep_g n t))
  (divstep_mat n t) [base] by REWRITE_TAC [ADD_CLAUSES; divstep_mat; DIVSTEP_DFG_ADD; IMAT_MUL_LID];
  now [step]
    let m be num;
    assume divstep_mat (m + n) t =
    imat_mul (divstep_mat m (divstep_d n t,divstep_f n t,divstep_g n t))
    (divstep_mat n t) [hyp];
    thus divstep_mat (SUC m + n) t =
    imat_mul
    (divstep_mat (SUC m) (divstep_d n t,divstep_f n t,divstep_g n t))
    (divstep_mat n t)
    proof
      imat_mul
      (if divstep_d m (divstep_d n t,divstep_f n t,divstep_g n t) >= &0 /\
          divstep_g m (divstep_d n t,divstep_f n t,divstep_g n t) rem &2 = &1
       then vector [vector [&0; &2]; vector [-- &1; &1]]
       else vector
            [vector [&2; &0];
             vector
             [divstep_g m (divstep_d n t,divstep_f n t,divstep_g n t) rem &2;
              &1]])
      (divstep_mat (m + n) t) =
      imat_mul
      (imat_mul
       (if divstep_d m (divstep_d n t,divstep_f n t,divstep_g n t) >= &0 /\
           divstep_g m (divstep_d n t,divstep_f n t,divstep_g n t) rem &2 =
           &1
        then vector [vector [&0; &2]; vector [-- &1; &1]]
        else vector
             [vector [&2; &0];
              vector
              [divstep_g m (divstep_d n t,divstep_f n t,divstep_g n t) rem &2;
               &1]])
      (divstep_mat m (divstep_d n t,divstep_f n t,divstep_g n t)))
      (divstep_mat n t) [sufficient2]
      proof
        cases;
        suppose divstep_d m (divstep_d n t,divstep_f n t,divstep_g n t) >= &0 /\
        divstep_g m (divstep_d n t,divstep_f n t,divstep_g n t) rem &2 = &1 [case_hyp];
        qed by ASM_REWRITE_TAC [IMAT_MUL_LID; IMAT_MUL_ASSOC], hyp;
        suppose ~(divstep_d m (divstep_d n t,divstep_f n t,divstep_g n t) >= &0 /\
          divstep_g m (divstep_d n t,divstep_f n t,divstep_g n t) rem &2 = &1) [case_hyp2];
        qed by ASM_REWRITE_TAC [IMAT_MUL_LID; IMAT_MUL_ASSOC], hyp;
      end;
    qed by REWRITE_TAC [ADD_CLAUSES; divstep_mat; DIVSTEP_DFG_ADD; IMAT_MUL_LID], sufficient2;
  end;
  forall m.
      divstep_mat (m + n) t =
      imat_mul
      (divstep_mat m (divstep_d n t,divstep_f n t,divstep_g n t))
      (divstep_mat n t) [sufficient] by INDUCT_TAC, base, step;
qed by SPEC_TAC (`m:num`, `m:num`), sufficient;
|miz}));;

let DIVSTEP_MAT_DIAGONAL = Miz3_inline.prove
 (`!d f n.
        divstep_mat n (d,f,&0) $1$2 = &0 /\
        divstep_mat n (d,f,&0) $2$1 = &0`,
  ("@binding:Divstep/idivstep.ml:353:4:DIVSTEP_MAT_DIAGONAL:0", {miz|forall d f n.
    divstep_mat n (d,f,&0)$1$2 = &0 /\ divstep_mat n (d,f,&0)$2$1 = &0
proof
  let d be int;
  let f be int;
  divstep_mat 0 (d,f,&0)$1$2 = &0 /\ divstep_mat 0 (d,f,&0)$2$1 = &0 [base] by ASM_SIMP_TAC [divstep_mat; imat_I; LAMBDA_BETA; DIMINDEX_2; ARITH];
  now [step]
    let n be num;
    assume divstep_mat n (d,f,&0)$1$2 = &0 /\ divstep_mat n (d,f,&0)$2$1 = &0 [hyp];
    thus divstep_mat (SUC n) (d,f,&0)$1$2 = &0 /\
    divstep_mat (SUC n) (d,f,&0)$2$1 = &0
    proof
      imat_mul (vector [vector [&2; &0]; vector [&0; &1]])
      (divstep_mat n (d,f,&0))$
      1$
      2 =
      &0 /\
      imat_mul (vector [vector [&2; &0]; vector [&0; &1]])
      (divstep_mat n (d,f,&0))$
      2$
      1 =
      &0 [sufficient3] by (ASM_SIMP_TAC [imat_mul; VECTOR_2; ISUM_2; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN INT_ARITH_TAC), hyp;
      imat_mul
      (if divstep_d n (d,f,&0) >= &0 /\ &0 rem &2 = &1
       then vector [vector [&0; &2]; vector [-- &1; &1]]
       else vector [vector [&2; &0]; vector [&0 rem &2; &1]])
      (divstep_mat n (d,f,&0))$
      1$
      2 =
      &0 /\
      imat_mul
      (if divstep_d n (d,f,&0) >= &0 /\ &0 rem &2 = &1
       then vector [vector [&0; &2]; vector [-- &1; &1]]
       else vector [vector [&2; &0]; vector [&0 rem &2; &1]])
      (divstep_mat n (d,f,&0))$
      2$
      1 =
      &0 [sufficient2] by CONV_TAC INT_REDUCE_CONV, hyp, sufficient3;
      imat_mul
      (if divstep_d n (d,f,&0) >= &0 /\ divstep_g n (d,f,&0) rem &2 = &1
       then vector [vector [&0; &2]; vector [-- &1; &1]]
       else vector
            [vector [&2; &0]; vector [divstep_g n (d,f,&0) rem &2; &1]])
      (divstep_mat n (d,f,&0))$
      1$
      2 =
      &0 /\
      imat_mul
      (if divstep_d n (d,f,&0) >= &0 /\ divstep_g n (d,f,&0) rem &2 = &1
       then vector [vector [&0; &2]; vector [-- &1; &1]]
       else vector
            [vector [&2; &0]; vector [divstep_g n (d,f,&0) rem &2; &1]])
      (divstep_mat n (d,f,&0))$
      2$
      1 =
      &0 [sufficient] by SIMP_TAC [DIVSTEP_G_ZERO], hyp, sufficient2;
    qed by ASM_SIMP_TAC [divstep_mat; imat_I; LAMBDA_BETA; DIMINDEX_2; ARITH], hyp, sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let DIVSTEP_MAT_DIAGONAL_1 = Miz3_inline.prove
 (`!d f g n. g = &0 ==> divstep_mat n (d,f,g) $1$2 = &0`,
  ("@binding:Divstep/idivstep.ml:363:4:DIVSTEP_MAT_DIAGONAL_1:0", {miz|forall d f g n. g = &0 ==> divstep_mat n (d,f,g)$1$2 = &0 by MESON_TAC [DIVSTEP_MAT_DIAGONAL];
|miz}));;

let DIVSTEP_MAT_DIAGONAL_2 = Miz3_inline.prove
 (`!d f g n. g = &0 ==> divstep_mat n (d,f,g) $2$1 = &0`,
  ("@binding:Divstep/idivstep.ml:367:4:DIVSTEP_MAT_DIAGONAL_2:0", {miz|forall d f g n. g = &0 ==> divstep_mat n (d,f,g)$2$1 = &0 by MESON_TAC [DIVSTEP_MAT_DIAGONAL];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Invariance of divstep_d and divstep_mat under congruences.                *)
(* ------------------------------------------------------------------------- *)

let DIVSTEP_CONGRUENCE = Miz3_inline.prove
 (`!m d f g f' g' n.
        (f == f') (mod (&2 pow m)) /\ (g == g') (mod (&2 pow m)) /\ n <= m
        ==> divstep_d n (d,f,g) = divstep_d n (d,f',g') /\
            divstep_mat n (d,f,g) = divstep_mat n (d,f',g') /\
            (divstep_f n (d,f,g) == divstep_f n (d,f',g'))
            (mod (&2 pow (m - n))) /\
            (divstep_g n (d,f,g) == divstep_g n (d,f',g'))
            (mod (&2 pow (m - n)))`,
  ("@binding:Divstep/idivstep.ml:375:4:DIVSTEP_CONGRUENCE:0", {miz|!(m:num) (d:int) (f:int) (g:int) (f':int) (g':int) 
    (n:num).
    ((f:int) == (f':int))
    ((int_mod:int->int->int->bool)
    ((int_pow:int->num->int) ((int_of_num:num->int)2) (m:num))) /\
    ((g:int) == (g':int))
    ((int_mod:int->int->int->bool)
    ((int_pow:int->num->int) ((int_of_num:num->int)2) (m:num))) /\
    (n:num) <= (m:num)
    ==> (divstep_d:num->int#int#int->int) (n:num)
        ((d:int),(f:int),(g:int)) =
        (divstep_d:num->int#int#int->int) (n:num)
        ((d:int),(f':int),(g':int)) /\
        (divstep_mat:num->int#int#int->int^2^2) (n:num)
        ((d:int),(f:int),(g:int)) =
        (divstep_mat:num->int#int#int->int^2^2) (n:num)
        ((d:int),(f':int),(g':int)) /\
        ((divstep_f:num->int#int#int->int) (n:num)
         ((d:int),(f:int),(g:int)) ==
         (divstep_f:num->int#int#int->int) (n:num)
         ((d:int),(f':int),(g':int)))
        ((int_mod:int->int->int->bool)
        ((int_pow:int->num->int) ((int_of_num:num->int)2)
        ((m:num) - (n:num)))) /\
        ((divstep_g:num->int#int#int->int) (n:num)
         ((d:int),(f:int),(g:int)) ==
         (divstep_g:num->int#int#int->int) (n:num)
         ((d:int),(f':int),(g':int)))
        ((int_mod:int->int->int->bool)
        ((int_pow:int->num->int) ((int_of_num:num->int)2)
        ((m:num) - (n:num)))) [1]
proof
  !(f:int) (g:int) (d:int) (f':int) (g':int) (m:num) 
      (n:num).
      ((f:int) == (f':int))
      ((int_mod:int->int->int->bool)
      ((int_pow:int->num->int) ((int_of_num:num->int)2) (m:num))) /\
      ((g:int) == (g':int))
      ((int_mod:int->int->int->bool)
      ((int_pow:int->num->int) ((int_of_num:num->int)2) (m:num))) /\
      (n:num) <= (m:num)
      ==> (divstep_d:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int)) =
          (divstep_d:num->int#int#int->int) (n:num)
          ((d:int),(f':int),(g':int)) /\
          (divstep_mat:num->int#int#int->int^2^2) (n:num)
          ((d:int),(f:int),(g:int)) =
          (divstep_mat:num->int#int#int->int^2^2) (n:num)
          ((d:int),(f':int),(g':int)) /\
          ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)) ==
           (divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f':int),(g':int)))
          ((int_mod:int->int->int->bool)
          ((int_pow:int->num->int) ((int_of_num:num->int)2)
          ((m:num) - (n:num)))) /\
          ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)) ==
           (divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f':int),(g':int)))
          ((int_mod:int->int->int->bool)
          ((int_pow:int->num->int) ((int_of_num:num->int)2)
          ((m:num) - (n:num)))) [2]
  proof
    let f g d f' g' be int;
    let m be num;
    ((g:int) == (g':int))
    ((int_mod:int->int->int->bool)
    ((int_pow:int->num->int) ((int_of_num:num->int)2) (m:num)))
    ==> ((f:int) == (f':int))
        ((int_mod:int->int->int->bool)
        ((int_pow:int->num->int) ((int_of_num:num->int)2) (m:num)))
    ==> (!(n:num).
             (n:num) <= (m:num)
             ==> (divstep_d:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)) =
                 (divstep_d:num->int#int#int->int) (n:num)
                 ((d:int),(f':int),(g':int)) /\
                 (divstep_mat:num->int#int#int->int^2^2) (n:num)
                 ((d:int),(f:int),(g:int)) =
                 (divstep_mat:num->int#int#int->int^2^2) (n:num)
                 ((d:int),(f':int),(g':int)) /\
                 ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)) ==
                  (divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f':int),(g':int)))
                 ((int_mod:int->int->int->bool)
                 ((int_pow:int->num->int) ((int_of_num:num->int)2)
                 ((m:num) - (n:num)))) /\
                 ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)) ==
                  (divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f':int),(g':int)))
                 ((int_mod:int->int->int->bool)
                 ((int_pow:int->num->int) ((int_of_num:num->int)2)
                 ((m:num) - (n:num))))) [3]
    proof
      assume ((g:int) == (g':int))
             ((int_mod:int->int->int->bool)
             ((int_pow:int->num->int) ((int_of_num:num->int)2) (m:num))) [4];
      assume ((f:int) == (f':int))
             ((int_mod:int->int->int->bool)
             ((int_pow:int->num->int) ((int_of_num:num->int)2) (m:num))) [5];
      0 <= (m:num)
      ==> (divstep_d:num->int#int#int->int) 0 ((d:int),(f:int),(g:int)) =
          (divstep_d:num->int#int#int->int) 0
          ((d:int),(f':int),(g':int)) /\
          (divstep_mat:num->int#int#int->int^2^2) 0
          ((d:int),(f:int),(g:int)) =
          (divstep_mat:num->int#int#int->int^2^2) 0
          ((d:int),(f':int),(g':int)) /\
          ((divstep_f:num->int#int#int->int) 0
           ((d:int),(f:int),(g:int)) ==
           (divstep_f:num->int#int#int->int) 0
           ((d:int),(f':int),(g':int)))
          ((int_mod:int->int->int->bool)
          ((int_pow:int->num->int) ((int_of_num:num->int)2)
          ((m:num) - 0))) /\
          ((divstep_g:num->int#int#int->int) 0
           ((d:int),(f:int),(g:int)) ==
           (divstep_g:num->int#int#int->int) 0
           ((d:int),(f':int),(g':int)))
          ((int_mod:int->int->int->bool)
          ((int_pow:int->num->int) ((int_of_num:num->int)2)
          ((m:num) - 0))) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [divstep_mat; DIVSTEP_D; DIVSTEP_F; DIVSTEP_G; SUB_0]),5,4;
      !(n:num).
          ((n:num) <= (m:num)
           ==> (divstep_d:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)) =
               (divstep_d:num->int#int#int->int) (n:num)
               ((d:int),(f':int),(g':int)) /\
               (divstep_mat:num->int#int#int->int^2^2) (n:num)
               ((d:int),(f:int),(g:int)) =
               (divstep_mat:num->int#int#int->int^2^2) (n:num)
               ((d:int),(f':int),(g':int)) /\
               ((divstep_f:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)) ==
                (divstep_f:num->int#int#int->int) (n:num)
                ((d:int),(f':int),(g':int)))
               ((int_mod:int->int->int->bool)
               ((int_pow:int->num->int) ((int_of_num:num->int)2)
               ((m:num) - (n:num)))) /\
               ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)) ==
                (divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f':int),(g':int)))
               ((int_mod:int->int->int->bool)
               ((int_pow:int->num->int) ((int_of_num:num->int)2)
               ((m:num) - (n:num)))))
          ==> (SUC:num->num) (n:num) <= (m:num)
          ==> (divstep_d:num->int#int#int->int)
              ((SUC:num->num) (n:num))
              ((d:int),(f:int),(g:int)) =
              (divstep_d:num->int#int#int->int)
              ((SUC:num->num) (n:num))
              ((d:int),(f':int),(g':int)) /\
              (divstep_mat:num->int#int#int->int^2^2)
              ((SUC:num->num) (n:num))
              ((d:int),(f:int),(g:int)) =
              (divstep_mat:num->int#int#int->int^2^2)
              ((SUC:num->num) (n:num))
              ((d:int),(f':int),(g':int)) /\
              ((divstep_f:num->int#int#int->int)
               ((SUC:num->num) (n:num))
               ((d:int),(f:int),(g:int)) ==
               (divstep_f:num->int#int#int->int)
               ((SUC:num->num) (n:num))
               ((d:int),(f':int),(g':int)))
              ((int_mod:int->int->int->bool)
              ((int_pow:int->num->int) ((int_of_num:num->int)2)
              ((m:num) - (SUC:num->num) (n:num)))) /\
              ((divstep_g:num->int#int#int->int)
               ((SUC:num->num) (n:num))
               ((d:int),(f:int),(g:int)) ==
               (divstep_g:num->int#int#int->int)
               ((SUC:num->num) (n:num))
               ((d:int),(f':int),(g':int)))
              ((int_mod:int->int->int->bool)
              ((int_pow:int->num->int) ((int_of_num:num->int)2)
              ((m:num) - (SUC:num->num) (n:num)))) [7]
      proof
        let n be num;
        assume (n:num) <= (m:num)
               ==> (divstep_d:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) =
                   (divstep_d:num->int#int#int->int) (n:num)
                   ((d:int),(f':int),(g':int)) /\
                   (divstep_mat:num->int#int#int->int^2^2) (n:num)
                   ((d:int),(f:int),(g:int)) =
                   (divstep_mat:num->int#int#int->int^2^2) (n:num)
                   ((d:int),(f':int),(g':int)) /\
                   ((divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)) ==
                    (divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f':int),(g':int)))
                   ((int_mod:int->int->int->bool)
                   ((int_pow:int->num->int) ((int_of_num:num->int)2)
                   ((m:num) - (n:num)))) /\
                   ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)) ==
                    (divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f':int),(g':int)))
                   ((int_mod:int->int->int->bool)
                   ((int_pow:int->num->int) ((int_of_num:num->int)2)
                   ((m:num) - (n:num)))) [8];
        (SUC:num->num) (n:num) <= (m:num)
        ==> (if (int_ge:int->int->bool)
                ((divstep_d:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)))
                ((int_of_num:num->int)0) /\
                (divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)) rem
                (int_of_num:num->int)2 =
                (int_of_num:num->int)1
             then (int_sub:int->int->int) ((int_of_num:num->int)2)
                  ((divstep_d:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))
             else (int_add:int->int->int) ((int_of_num:num->int)2)
                  ((divstep_d:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))) =
            (if (int_ge:int->int->bool)
                ((divstep_d:num->int#int#int->int) (n:num)
                ((d:int),(f':int),(g':int)))
                ((int_of_num:num->int)0) /\
                (divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f':int),(g':int)) rem
                (int_of_num:num->int)2 =
                (int_of_num:num->int)1
             then (int_sub:int->int->int) ((int_of_num:num->int)2)
                  ((divstep_d:num->int#int#int->int) (n:num)
                  ((d:int),(f':int),(g':int)))
             else (int_add:int->int->int) ((int_of_num:num->int)2)
                  ((divstep_d:num->int#int#int->int) (n:num)
                  ((d:int),(f':int),(g':int)))) /\
            (imat_mul:int^2^2->int^2^2->int^2^2)
            (if (int_ge:int->int->bool)
                ((divstep_d:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)))
                ((int_of_num:num->int)0) /\
                (divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)) rem
                (int_of_num:num->int)2 =
                (int_of_num:num->int)1
             then (vector:(int^2)list->int^2^2)
                  [(vector:(int)list->int^2)
                   [(int_of_num:num->int)0; (int_of_num:num->int)2];
                   (vector:(int)list->int^2)
                   [(int_neg:int->int) ((int_of_num:num->int)1);
                    (int_of_num:num->int)1]]
             else (vector:(int^2)list->int^2^2)
                  [(vector:(int)list->int^2)
                   [(int_of_num:num->int)2; (int_of_num:num->int)0];
                   (vector:(int)list->int^2)
                   [(divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)) rem
                    (int_of_num:num->int)2; (int_of_num:num->int)1]])
            ((divstep_mat:num->int#int#int->int^2^2) (n:num)
            ((d:int),(f:int),(g:int))) =
            (imat_mul:int^2^2->int^2^2->int^2^2)
            (if (int_ge:int->int->bool)
                ((divstep_d:num->int#int#int->int) (n:num)
                ((d:int),(f':int),(g':int)))
                ((int_of_num:num->int)0) /\
                (divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f':int),(g':int)) rem
                (int_of_num:num->int)2 =
                (int_of_num:num->int)1
             then (vector:(int^2)list->int^2^2)
                  [(vector:(int)list->int^2)
                   [(int_of_num:num->int)0; (int_of_num:num->int)2];
                   (vector:(int)list->int^2)
                   [(int_neg:int->int) ((int_of_num:num->int)1);
                    (int_of_num:num->int)1]]
             else (vector:(int^2)list->int^2^2)
                  [(vector:(int)list->int^2)
                   [(int_of_num:num->int)2; (int_of_num:num->int)0];
                   (vector:(int)list->int^2)
                   [(divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f':int),(g':int)) rem
                    (int_of_num:num->int)2; (int_of_num:num->int)1]])
            ((divstep_mat:num->int#int#int->int^2^2) (n:num)
            ((d:int),(f':int),(g':int))) /\
            ((if (int_ge:int->int->bool)
                 ((divstep_d:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_of_num:num->int)0) /\
                 (divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)) rem
                 (int_of_num:num->int)2 =
                 (int_of_num:num->int)1
              then (divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int))
              else (divstep_f:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int))) ==
             (if (int_ge:int->int->bool)
                 ((divstep_d:num->int#int#int->int) (n:num)
                 ((d:int),(f':int),(g':int)))
                 ((int_of_num:num->int)0) /\
                 (divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f':int),(g':int)) rem
                 (int_of_num:num->int)2 =
                 (int_of_num:num->int)1
              then (divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f':int),(g':int))
              else (divstep_f:num->int#int#int->int) (n:num)
                   ((d:int),(f':int),(g':int))))
            ((int_mod:int->int->int->bool)
            ((int_pow:int->num->int) ((int_of_num:num->int)2)
            ((m:num) - (SUC:num->num) (n:num)))) /\
            ((if (int_ge:int->int->bool)
                 ((divstep_d:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_of_num:num->int)0) /\
                 (divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)) rem
                 (int_of_num:num->int)2 =
                 (int_of_num:num->int)1
              then (int_sub:int->int->int)
                   ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)))
                   ((divstep_f:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int))) div
                   (int_of_num:num->int)2
              else (int_add:int->int->int)
                   ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)))
                   ((int_mul:int->int->int)
                    ((divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int)) rem
                     (int_of_num:num->int)2)
                   ((divstep_f:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)))) div
                   (int_of_num:num->int)2) ==
             (if (int_ge:int->int->bool)
                 ((divstep_d:num->int#int#int->int) (n:num)
                 ((d:int),(f':int),(g':int)))
                 ((int_of_num:num->int)0) /\
                 (divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f':int),(g':int)) rem
                 (int_of_num:num->int)2 =
                 (int_of_num:num->int)1
              then (int_sub:int->int->int)
                   ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f':int),(g':int)))
                   ((divstep_f:num->int#int#int->int) (n:num)
                   ((d:int),(f':int),(g':int))) div
                   (int_of_num:num->int)2
              else (int_add:int->int->int)
                   ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f':int),(g':int)))
                   ((int_mul:int->int->int)
                    ((divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)) rem
                     (int_of_num:num->int)2)
                   ((divstep_f:num->int#int#int->int) (n:num)
                   ((d:int),(f':int),(g':int)))) div
                   (int_of_num:num->int)2))
            ((int_mod:int->int->int->bool)
            ((int_pow:int->num->int) ((int_of_num:num->int)2)
            ((m:num) - (SUC:num->num) (n:num)))) [9]
        proof
          assume (SUC:num->num) (n:num) <= (m:num) [10];
          (n:num) <= (m:num)
          ==> ((n:num) <= (m:num)
               ==> (divstep_d:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) =
                   (divstep_d:num->int#int#int->int) (n:num)
                   ((d:int),(f':int),(g':int)) /\
                   (divstep_mat:num->int#int#int->int^2^2) (n:num)
                   ((d:int),(f:int),(g:int)) =
                   (divstep_mat:num->int#int#int->int^2^2) (n:num)
                   ((d:int),(f':int),(g':int)) /\
                   ((divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)) ==
                    (divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f':int),(g':int)))
                   ((int_mod:int->int->int->bool)
                   ((int_pow:int->num->int) ((int_of_num:num->int)2)
                   ((m:num) - (n:num)))) /\
                   ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)) ==
                    (divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f':int),(g':int)))
                   ((int_mod:int->int->int->bool)
                   ((int_pow:int->num->int) ((int_of_num:num->int)2)
                   ((m:num) - (n:num)))))
          ==> (if (int_ge:int->int->bool)
                  ((divstep_d:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))
                  ((int_of_num:num->int)0) /\
                  (divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)) rem
                  (int_of_num:num->int)2 =
                  (int_of_num:num->int)1
               then (int_sub:int->int->int) ((int_of_num:num->int)2)
                    ((divstep_d:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
               else (int_add:int->int->int) ((int_of_num:num->int)2)
                    ((divstep_d:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))) =
              (if (int_ge:int->int->bool)
                  ((divstep_d:num->int#int#int->int) (n:num)
                  ((d:int),(f':int),(g':int)))
                  ((int_of_num:num->int)0) /\
                  (divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f':int),(g':int)) rem
                  (int_of_num:num->int)2 =
                  (int_of_num:num->int)1
               then (int_sub:int->int->int) ((int_of_num:num->int)2)
                    ((divstep_d:num->int#int#int->int) (n:num)
                    ((d:int),(f':int),(g':int)))
               else (int_add:int->int->int) ((int_of_num:num->int)2)
                    ((divstep_d:num->int#int#int->int) (n:num)
                    ((d:int),(f':int),(g':int)))) /\
              (imat_mul:int^2^2->int^2^2->int^2^2)
              (if (int_ge:int->int->bool)
                  ((divstep_d:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))
                  ((int_of_num:num->int)0) /\
                  (divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)) rem
                  (int_of_num:num->int)2 =
                  (int_of_num:num->int)1
               then (vector:(int^2)list->int^2^2)
                    [(vector:(int)list->int^2)
                     [(int_of_num:num->int)0; (int_of_num:num->int)2];
                     (vector:(int)list->int^2)
                     [(int_neg:int->int) ((int_of_num:num->int)1);
                      (int_of_num:num->int)1]]
               else (vector:(int^2)list->int^2^2)
                    [(vector:(int)list->int^2)
                     [(int_of_num:num->int)2; (int_of_num:num->int)0];
                     (vector:(int)list->int^2)
                     [(divstep_g:num->int#int#int->int) (n:num)
                      ((d:int),(f:int),(g:int)) rem
                      (int_of_num:num->int)2; (int_of_num:num->int)1]])
              ((divstep_mat:num->int#int#int->int^2^2) (n:num)
              ((d:int),(f:int),(g:int))) =
              (imat_mul:int^2^2->int^2^2->int^2^2)
              (if (int_ge:int->int->bool)
                  ((divstep_d:num->int#int#int->int) (n:num)
                  ((d:int),(f':int),(g':int)))
                  ((int_of_num:num->int)0) /\
                  (divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f':int),(g':int)) rem
                  (int_of_num:num->int)2 =
                  (int_of_num:num->int)1
               then (vector:(int^2)list->int^2^2)
                    [(vector:(int)list->int^2)
                     [(int_of_num:num->int)0; (int_of_num:num->int)2];
                     (vector:(int)list->int^2)
                     [(int_neg:int->int) ((int_of_num:num->int)1);
                      (int_of_num:num->int)1]]
               else (vector:(int^2)list->int^2^2)
                    [(vector:(int)list->int^2)
                     [(int_of_num:num->int)2; (int_of_num:num->int)0];
                     (vector:(int)list->int^2)
                     [(divstep_g:num->int#int#int->int) (n:num)
                      ((d:int),(f':int),(g':int)) rem
                      (int_of_num:num->int)2; (int_of_num:num->int)1]])
              ((divstep_mat:num->int#int#int->int^2^2) (n:num)
              ((d:int),(f':int),(g':int))) /\
              ((if (int_ge:int->int->bool)
                   ((divstep_d:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)))
                   ((int_of_num:num->int)0) /\
                   (divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2 =
                   (int_of_num:num->int)1
                then (divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int))
                else (divstep_f:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int))) ==
               (if (int_ge:int->int->bool)
                   ((divstep_d:num->int#int#int->int) (n:num)
                   ((d:int),(f':int),(g':int)))
                   ((int_of_num:num->int)0) /\
                   (divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f':int),(g':int)) rem
                   (int_of_num:num->int)2 =
                   (int_of_num:num->int)1
                then (divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int))
                else (divstep_f:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int))))
              ((int_mod:int->int->int->bool)
              ((int_pow:int->num->int) ((int_of_num:num->int)2)
              ((m:num) - (SUC:num->num) (n:num)))) /\
              ((if (int_ge:int->int->bool)
                   ((divstep_d:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)))
                   ((int_of_num:num->int)0) /\
                   (divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2 =
                   (int_of_num:num->int)1
                then (int_sub:int->int->int)
                     ((divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int)))
                     ((divstep_f:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int))) div
                     (int_of_num:num->int)2
                else (int_add:int->int->int)
                     ((divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int)))
                     ((int_mul:int->int->int)
                      ((divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int)) rem
                       (int_of_num:num->int)2)
                     ((divstep_f:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int)))) div
                     (int_of_num:num->int)2) ==
               (if (int_ge:int->int->bool)
                   ((divstep_d:num->int#int#int->int) (n:num)
                   ((d:int),(f':int),(g':int)))
                   ((int_of_num:num->int)0) /\
                   (divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f':int),(g':int)) rem
                   (int_of_num:num->int)2 =
                   (int_of_num:num->int)1
                then (int_sub:int->int->int)
                     ((divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)))
                     ((divstep_f:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int))) div
                     (int_of_num:num->int)2
                else (int_add:int->int->int)
                     ((divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)))
                     ((int_mul:int->int->int)
                      ((divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int)) rem
                       (int_of_num:num->int)2)
                     ((divstep_f:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)))) div
                     (int_of_num:num->int)2))
              ((int_mod:int->int->int->bool)
              ((int_pow:int->num->int) ((int_of_num:num->int)2)
              ((m:num) - (SUC:num->num) (n:num)))) [11]
          proof
            assume (n:num) <= (m:num) [12];
            (m:num) - (n:num) =
            (SUC:num->num) ((m:num) - (SUC:num->num) (n:num)) [13]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_ARITH_TAC),5,4,10,12;
            (divstep_mat:num->int#int#int->int^2^2) (n:num)
            ((d:int),(f:int),(g:int)) =
            (divstep_mat:num->int#int#int->int^2^2) (n:num)
            ((d:int),(f':int),(g':int))
            ==> (divstep_d:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)) =
                (divstep_d:num->int#int#int->int) (n:num)
                ((d:int),(f':int),(g':int))
            ==> ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)) ==
                 (divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f':int),(g':int)))
                ((int_mod:int->int->int->bool)
                ((int_mul:int->int->int) ((int_of_num:num->int)2)
                ((int_pow:int->num->int) ((int_of_num:num->int)2)
                ((m:num) - (SUC:num->num) (n:num))))) /\
                ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)) ==
                 (divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f':int),(g':int)))
                ((int_mod:int->int->int->bool)
                ((int_mul:int->int->int) ((int_of_num:num->int)2)
                ((int_pow:int->num->int) ((int_of_num:num->int)2)
                ((m:num) - (SUC:num->num) (n:num)))))
            ==> (if (int_ge:int->int->bool)
                    ((divstep_d:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
                    ((int_of_num:num->int)0) /\
                    (divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)) rem
                    (int_of_num:num->int)2 =
                    (int_of_num:num->int)1
                 then (int_sub:int->int->int) ((int_of_num:num->int)2)
                      ((divstep_d:num->int#int#int->int) (n:num)
                      ((d:int),(f:int),(g:int)))
                 else (int_add:int->int->int) ((int_of_num:num->int)2)
                      ((divstep_d:num->int#int#int->int) (n:num)
                      ((d:int),(f:int),(g:int)))) =
                (if (int_ge:int->int->bool)
                    ((divstep_d:num->int#int#int->int) (n:num)
                    ((d:int),(f':int),(g':int)))
                    ((int_of_num:num->int)0) /\
                    (divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f':int),(g':int)) rem
                    (int_of_num:num->int)2 =
                    (int_of_num:num->int)1
                 then (int_sub:int->int->int) ((int_of_num:num->int)2)
                      ((divstep_d:num->int#int#int->int) (n:num)
                      ((d:int),(f':int),(g':int)))
                 else (int_add:int->int->int) ((int_of_num:num->int)2)
                      ((divstep_d:num->int#int#int->int) (n:num)
                      ((d:int),(f':int),(g':int)))) /\
                (imat_mul:int^2^2->int^2^2->int^2^2)
                (if (int_ge:int->int->bool)
                    ((divstep_d:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
                    ((int_of_num:num->int)0) /\
                    (divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)) rem
                    (int_of_num:num->int)2 =
                    (int_of_num:num->int)1
                 then (vector:(int^2)list->int^2^2)
                      [(vector:(int)list->int^2)
                       [(int_of_num:num->int)0; (int_of_num:num->int)2];
                       (vector:(int)list->int^2)
                       [(int_neg:int->int) ((int_of_num:num->int)1);
                        (int_of_num:num->int)1]]
                 else (vector:(int^2)list->int^2^2)
                      [(vector:(int)list->int^2)
                       [(int_of_num:num->int)2; (int_of_num:num->int)0];
                       (vector:(int)list->int^2)
                       [(divstep_g:num->int#int#int->int) (n:num)
                        ((d:int),(f:int),(g:int)) rem
                        (int_of_num:num->int)2; (int_of_num:num->int)1]])
                ((divstep_mat:num->int#int#int->int^2^2) (n:num)
                ((d:int),(f:int),(g:int))) =
                (imat_mul:int^2^2->int^2^2->int^2^2)
                (if (int_ge:int->int->bool)
                    ((divstep_d:num->int#int#int->int) (n:num)
                    ((d:int),(f':int),(g':int)))
                    ((int_of_num:num->int)0) /\
                    (divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f':int),(g':int)) rem
                    (int_of_num:num->int)2 =
                    (int_of_num:num->int)1
                 then (vector:(int^2)list->int^2^2)
                      [(vector:(int)list->int^2)
                       [(int_of_num:num->int)0; (int_of_num:num->int)2];
                       (vector:(int)list->int^2)
                       [(int_neg:int->int) ((int_of_num:num->int)1);
                        (int_of_num:num->int)1]]
                 else (vector:(int^2)list->int^2^2)
                      [(vector:(int)list->int^2)
                       [(int_of_num:num->int)2; (int_of_num:num->int)0];
                       (vector:(int)list->int^2)
                       [(divstep_g:num->int#int#int->int) (n:num)
                        ((d:int),(f':int),(g':int)) rem
                        (int_of_num:num->int)2; (int_of_num:num->int)1]])
                ((divstep_mat:num->int#int#int->int^2^2) (n:num)
                ((d:int),(f':int),(g':int))) /\
                ((if (int_ge:int->int->bool)
                     ((divstep_d:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int)))
                     ((int_of_num:num->int)0) /\
                     (divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int)) rem
                     (int_of_num:num->int)2 =
                     (int_of_num:num->int)1
                  then (divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int))
                  else (divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int))) ==
                 (if (int_ge:int->int->bool)
                     ((divstep_d:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)))
                     ((int_of_num:num->int)0) /\
                     (divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)) rem
                     (int_of_num:num->int)2 =
                     (int_of_num:num->int)1
                  then (divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int))
                  else (divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int))))
                ((int_mod:int->int->int->bool)
                ((int_pow:int->num->int) ((int_of_num:num->int)2)
                ((m:num) - (SUC:num->num) (n:num)))) /\
                ((if (int_ge:int->int->bool)
                     ((divstep_d:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int)))
                     ((int_of_num:num->int)0) /\
                     (divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int)) rem
                     (int_of_num:num->int)2 =
                     (int_of_num:num->int)1
                  then (int_sub:int->int->int)
                       ((divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int)))
                       ((divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int))) div
                       (int_of_num:num->int)2
                  else (int_add:int->int->int)
                       ((divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int)))
                       ((int_mul:int->int->int)
                        ((divstep_g:num->int#int#int->int) (n:num)
                         ((d:int),(f:int),(g:int)) rem
                         (int_of_num:num->int)2)
                       ((divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int)))) div
                       (int_of_num:num->int)2) ==
                 (if (int_ge:int->int->bool)
                     ((divstep_d:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)))
                     ((int_of_num:num->int)0) /\
                     (divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)) rem
                     (int_of_num:num->int)2 =
                     (int_of_num:num->int)1
                  then (int_sub:int->int->int)
                       ((divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int)))
                       ((divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int))) div
                       (int_of_num:num->int)2
                  else (int_add:int->int->int)
                       ((divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int)))
                       ((int_mul:int->int->int)
                        ((divstep_g:num->int#int#int->int) (n:num)
                         ((d:int),(f':int),(g':int)) rem
                         (int_of_num:num->int)2)
                       ((divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int)))) div
                       (int_of_num:num->int)2))
                ((int_mod:int->int->int->bool)
                ((int_pow:int->num->int) ((int_of_num:num->int)2)
                ((m:num) - (SUC:num->num) (n:num)))) [14]
            proof
              assume (divstep_mat:num->int#int#int->int^2^2) (n:num)
                     ((d:int),(f:int),(g:int)) =
                     (divstep_mat:num->int#int#int->int^2^2) (n:num)
                     ((d:int),(f':int),(g':int)) [15];
              assume (divstep_d:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int)) =
                     (divstep_d:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)) [16];
              ((divstep_f:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)) ==
               (divstep_f:num->int#int#int->int) (n:num)
               ((d:int),(f':int),(g':int)))
              ((int_mod:int->int->int->bool)
              ((int_mul:int->int->int) ((int_of_num:num->int)2)
              ((int_pow:int->num->int) ((int_of_num:num->int)2)
              ((m:num) - (SUC:num->num) (n:num))))) /\
              ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)) ==
               (divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f':int),(g':int)))
              ((int_mod:int->int->int->bool)
              ((int_mul:int->int->int) ((int_of_num:num->int)2)
              ((int_pow:int->num->int) ((int_of_num:num->int)2)
              ((m:num) - (SUC:num->num) (n:num)))))
              ==> (if (int_ge:int->int->bool)
                      ((divstep_d:num->int#int#int->int) (n:num)
                      ((d:int),(f:int),(g:int)))
                      ((int_of_num:num->int)0) /\
                      (divstep_g:num->int#int#int->int) (n:num)
                      ((d:int),(f:int),(g:int)) rem
                      (int_of_num:num->int)2 =
                      (int_of_num:num->int)1
                   then (int_sub:int->int->int)
                        ((int_of_num:num->int)2)
                        ((divstep_d:num->int#int#int->int) (n:num)
                        ((d:int),(f:int),(g:int)))
                   else (int_add:int->int->int)
                        ((int_of_num:num->int)2)
                        ((divstep_d:num->int#int#int->int) (n:num)
                        ((d:int),(f:int),(g:int)))) =
                  (if (int_ge:int->int->bool)
                      ((divstep_d:num->int#int#int->int) (n:num)
                      ((d:int),(f':int),(g':int)))
                      ((int_of_num:num->int)0) /\
                      (divstep_g:num->int#int#int->int) (n:num)
                      ((d:int),(f':int),(g':int)) rem
                      (int_of_num:num->int)2 =
                      (int_of_num:num->int)1
                   then (int_sub:int->int->int)
                        ((int_of_num:num->int)2)
                        ((divstep_d:num->int#int#int->int) (n:num)
                        ((d:int),(f':int),(g':int)))
                   else (int_add:int->int->int)
                        ((int_of_num:num->int)2)
                        ((divstep_d:num->int#int#int->int) (n:num)
                        ((d:int),(f':int),(g':int)))) /\
                  (imat_mul:int^2^2->int^2^2->int^2^2)
                  (if (int_ge:int->int->bool)
                      ((divstep_d:num->int#int#int->int) (n:num)
                      ((d:int),(f:int),(g:int)))
                      ((int_of_num:num->int)0) /\
                      (divstep_g:num->int#int#int->int) (n:num)
                      ((d:int),(f:int),(g:int)) rem
                      (int_of_num:num->int)2 =
                      (int_of_num:num->int)1
                   then (vector:(int^2)list->int^2^2)
                        [(vector:(int)list->int^2)
                         [(int_of_num:num->int)0;
                          (int_of_num:num->int)2];
                         (vector:(int)list->int^2)
                         [(int_neg:int->int) ((int_of_num:num->int)1);
                          (int_of_num:num->int)1]]
                   else (vector:(int^2)list->int^2^2)
                        [(vector:(int)list->int^2)
                         [(int_of_num:num->int)2;
                          (int_of_num:num->int)0];
                         (vector:(int)list->int^2)
                         [(divstep_g:num->int#int#int->int) (n:num)
                          ((d:int),(f:int),(g:int)) rem
                          (int_of_num:num->int)2;
                          (int_of_num:num->int)1]])
                  ((divstep_mat:num->int#int#int->int^2^2) (n:num)
                  ((d:int),(f:int),(g:int))) =
                  (imat_mul:int^2^2->int^2^2->int^2^2)
                  (if (int_ge:int->int->bool)
                      ((divstep_d:num->int#int#int->int) (n:num)
                      ((d:int),(f':int),(g':int)))
                      ((int_of_num:num->int)0) /\
                      (divstep_g:num->int#int#int->int) (n:num)
                      ((d:int),(f':int),(g':int)) rem
                      (int_of_num:num->int)2 =
                      (int_of_num:num->int)1
                   then (vector:(int^2)list->int^2^2)
                        [(vector:(int)list->int^2)
                         [(int_of_num:num->int)0;
                          (int_of_num:num->int)2];
                         (vector:(int)list->int^2)
                         [(int_neg:int->int) ((int_of_num:num->int)1);
                          (int_of_num:num->int)1]]
                   else (vector:(int^2)list->int^2^2)
                        [(vector:(int)list->int^2)
                         [(int_of_num:num->int)2;
                          (int_of_num:num->int)0];
                         (vector:(int)list->int^2)
                         [(divstep_g:num->int#int#int->int) (n:num)
                          ((d:int),(f':int),(g':int)) rem
                          (int_of_num:num->int)2;
                          (int_of_num:num->int)1]])
                  ((divstep_mat:num->int#int#int->int^2^2) (n:num)
                  ((d:int),(f':int),(g':int))) /\
                  ((if (int_ge:int->int->bool)
                       ((divstep_d:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int)))
                       ((int_of_num:num->int)0) /\
                       (divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int)) rem
                       (int_of_num:num->int)2 =
                       (int_of_num:num->int)1
                    then (divstep_g:num->int#int#int->int) (n:num)
                         ((d:int),(f:int),(g:int))
                    else (divstep_f:num->int#int#int->int) (n:num)
                         ((d:int),(f:int),(g:int))) ==
                   (if (int_ge:int->int->bool)
                       ((divstep_d:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int)))
                       ((int_of_num:num->int)0) /\
                       (divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int)) rem
                       (int_of_num:num->int)2 =
                       (int_of_num:num->int)1
                    then (divstep_g:num->int#int#int->int) (n:num)
                         ((d:int),(f':int),(g':int))
                    else (divstep_f:num->int#int#int->int) (n:num)
                         ((d:int),(f':int),(g':int))))
                  ((int_mod:int->int->int->bool)
                  ((int_pow:int->num->int) ((int_of_num:num->int)2)
                  ((m:num) - (SUC:num->num) (n:num)))) /\
                  ((if (int_ge:int->int->bool)
                       ((divstep_d:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int)))
                       ((int_of_num:num->int)0) /\
                       (divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int)) rem
                       (int_of_num:num->int)2 =
                       (int_of_num:num->int)1
                    then (int_sub:int->int->int)
                         ((divstep_g:num->int#int#int->int) (n:num)
                         ((d:int),(f:int),(g:int)))
                         ((divstep_f:num->int#int#int->int) (n:num)
                         ((d:int),(f:int),(g:int))) div
                         (int_of_num:num->int)2
                    else (int_add:int->int->int)
                         ((divstep_g:num->int#int#int->int) (n:num)
                         ((d:int),(f:int),(g:int)))
                         ((int_mul:int->int->int)
                          ((divstep_g:num->int#int#int->int) (n:num)
                           ((d:int),(f:int),(g:int)) rem
                           (int_of_num:num->int)2)
                         ((divstep_f:num->int#int#int->int) (n:num)
                         ((d:int),(f:int),(g:int)))) div
                         (int_of_num:num->int)2) ==
                   (if (int_ge:int->int->bool)
                       ((divstep_d:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int)))
                       ((int_of_num:num->int)0) /\
                       (divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int)) rem
                       (int_of_num:num->int)2 =
                       (int_of_num:num->int)1
                    then (int_sub:int->int->int)
                         ((divstep_g:num->int#int#int->int) (n:num)
                         ((d:int),(f':int),(g':int)))
                         ((divstep_f:num->int#int#int->int) (n:num)
                         ((d:int),(f':int),(g':int))) div
                         (int_of_num:num->int)2
                    else (int_add:int->int->int)
                         ((divstep_g:num->int#int#int->int) (n:num)
                         ((d:int),(f':int),(g':int)))
                         ((int_mul:int->int->int)
                          ((divstep_g:num->int#int#int->int) (n:num)
                           ((d:int),(f':int),(g':int)) rem
                           (int_of_num:num->int)2)
                         ((divstep_f:num->int#int#int->int) (n:num)
                         ((d:int),(f':int),(g':int)))) div
                         (int_of_num:num->int)2))
                  ((int_mod:int->int->int->bool)
                  ((int_pow:int->num->int) ((int_of_num:num->int)2)
                  ((m:num) - (SUC:num->num) (n:num)))) [17]
              proof
                assume ((divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int)) ==
                       (divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int)))
                       ((int_mod:int->int->int->bool)
                       ((int_mul:int->int->int) ((int_of_num:num->int)2)
                       ((int_pow:int->num->int) ((int_of_num:num->int)2)
                       ((m:num) - (SUC:num->num) (n:num))))) /\
                       ((divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int)) ==
                       (divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int)))
                       ((int_mod:int->int->int->bool)
                       ((int_mul:int->int->int) ((int_of_num:num->int)2)
                       ((int_pow:int->num->int) ((int_of_num:num->int)2)
                       ((m:num) - (SUC:num->num) (n:num))))) [18];
                (int_ge:int->int->bool)
                ((divstep_d:num->int#int#int->int) (n:num)
                ((d:int),(f':int),(g':int)))
                ((int_of_num:num->int)0) /\
                (divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f':int),(g':int)) rem
                (int_of_num:num->int)2 =
                (int_of_num:num->int)1
                ==> ((divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int)) ==
                     (if (T:bool)
                      then (divstep_g:num->int#int#int->int) (n:num)
                           ((d:int),(f':int),(g':int))
                      else (divstep_f:num->int#int#int->int) (n:num)
                           ((d:int),(f':int),(g':int))))
                    ((int_mod:int->int->int->bool)
                    ((int_pow:int->num->int) ((int_of_num:num->int)2)
                    ((m:num) - (SUC:num->num) (n:num)))) /\
                    ((if (T:bool)
                      then (int_sub:int->int->int)
                           ((divstep_g:num->int#int#int->int) (n:num)
                           ((d:int),(f:int),(g:int)))
                           ((divstep_f:num->int#int#int->int) (n:num)
                           ((d:int),(f:int),(g:int))) div
                           (int_of_num:num->int)2
                      else (int_add:int->int->int)
                           ((divstep_g:num->int#int#int->int) (n:num)
                           ((d:int),(f:int),(g:int)))
                           ((int_mul:int->int->int)
                            ((divstep_g:num->int#int#int->int) (n:num)
                             ((d:int),(f':int),(g':int)) rem
                             (int_of_num:num->int)2)
                           ((divstep_f:num->int#int#int->int) (n:num)
                           ((d:int),(f:int),(g:int)))) div
                           (int_of_num:num->int)2) ==
                     (if (T:bool)
                      then (int_sub:int->int->int)
                           ((divstep_g:num->int#int#int->int) (n:num)
                           ((d:int),(f':int),(g':int)))
                           ((divstep_f:num->int#int#int->int) (n:num)
                           ((d:int),(f':int),(g':int))) div
                           (int_of_num:num->int)2
                      else (int_add:int->int->int)
                           ((divstep_g:num->int#int#int->int) (n:num)
                           ((d:int),(f':int),(g':int)))
                           ((int_mul:int->int->int)
                            ((divstep_g:num->int#int#int->int) (n:num)
                             ((d:int),(f':int),(g':int)) rem
                             (int_of_num:num->int)2)
                           ((divstep_f:num->int#int#int->int) (n:num)
                           ((d:int),(f':int),(g':int)))) div
                           (int_of_num:num->int)2))
                    ((int_mod:int->int->int->bool)
                    ((int_pow:int->num->int) ((int_of_num:num->int)2)
                    ((m:num) - (SUC:num->num) (n:num)))) [19]
                proof
                  assume (int_ge:int->int->bool)
                         ((divstep_d:num->int#int#int->int) (n:num)
                         ((d:int),(f':int),(g':int)))
                         ((int_of_num:num->int)0) /\
                         (divstep_g:num->int#int#int->int) (n:num)
                         ((d:int),(f':int),(g':int)) rem
                         (int_of_num:num->int)2 =
                         (int_of_num:num->int)1 [20];
                  ((f:int) == (f':int))
                  ((int_mod:int->int->int->bool)
                  ((int_pow:int->num->int) ((int_of_num:num->int)2)
                  (m:num))) /\
                  ((g:int) == (g':int))
                  ((int_mod:int->int->int->bool)
                  ((int_pow:int->num->int) ((int_of_num:num->int)2)
                  (m:num))) /\
                  (SUC:num->num) (n:num) <= (m:num) /\
                  (n:num) <= (m:num) /\
                  (divstep_d:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)) =
                  (divstep_d:num->int#int#int->int) (n:num)
                  ((d:int),(f':int),(g':int)) /\
                  (divstep_mat:num->int#int#int->int^2^2) (n:num)
                  ((d:int),(f:int),(g:int)) =
                  (divstep_mat:num->int#int#int->int^2^2) (n:num)
                  ((d:int),(f':int),(g':int)) /\
                  (((divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)) ==
                    (divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f':int),(g':int)))
                   ((int_mod:int->int->int->bool)
                   ((int_mul:int->int->int) ((int_of_num:num->int)2)
                   ((int_pow:int->num->int) ((int_of_num:num->int)2)
                   ((m:num) - (SUC:num->num) (n:num))))) /\
                   ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)) ==
                    (divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f':int),(g':int)))
                   ((int_mod:int->int->int->bool)
                   ((int_mul:int->int->int) ((int_of_num:num->int)2)
                   ((int_pow:int->num->int) ((int_of_num:num->int)2)
                   ((m:num) - (SUC:num->num) (n:num)))))) /\
                  (int_ge:int->int->bool)
                  ((divstep_d:num->int#int#int->int) (n:num)
                  ((d:int),(f':int),(g':int)))
                  ((int_of_num:num->int)0) /\
                  (divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f':int),(g':int)) rem
                  (int_of_num:num->int)2 =
                  (int_of_num:num->int)1
                  ==> ((divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int)) ==
                       (divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int)))
                      ((int_mod:int->int->int->bool)
                      ((int_pow:int->num->int) ((int_of_num:num->int)2)
                      ((m:num) - (SUC:num->num) (n:num)))) [21]
                    from CONV_TAC INTEGER_RULE;
                  ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) ==
                   (divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f':int),(g':int)))
                  ((int_mod:int->int->int->bool)
                  ((int_pow:int->num->int) ((int_of_num:num->int)2)
                  ((m:num) - (SUC:num->num) (n:num)))) [22]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM_LIST ((o) ((o) MP_TAC (end_itlist CONJ)) rev)),5,4,10,12,16,15,18,20,21;
                  ((f:int) == (f':int))
                  ((int_mod:int->int->int->bool)
                  ((int_pow:int->num->int) ((int_of_num:num->int)2)
                  (m:num))) /\
                  ((g:int) == (g':int))
                  ((int_mod:int->int->int->bool)
                  ((int_pow:int->num->int) ((int_of_num:num->int)2)
                  (m:num))) /\
                  (SUC:num->num) (n:num) <= (m:num) /\
                  (n:num) <= (m:num) /\
                  (divstep_d:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)) =
                  (divstep_d:num->int#int#int->int) (n:num)
                  ((d:int),(f':int),(g':int)) /\
                  (divstep_mat:num->int#int#int->int^2^2) (n:num)
                  ((d:int),(f:int),(g:int)) =
                  (divstep_mat:num->int#int#int->int^2^2) (n:num)
                  ((d:int),(f':int),(g':int)) /\
                  (((divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)) ==
                    (divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f':int),(g':int)))
                   ((int_mod:int->int->int->bool)
                   ((int_mul:int->int->int) ((int_of_num:num->int)2)
                   ((int_pow:int->num->int) ((int_of_num:num->int)2)
                   ((m:num) - (SUC:num->num) (n:num))))) /\
                   ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)) ==
                    (divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f':int),(g':int)))
                   ((int_mod:int->int->int->bool)
                   ((int_mul:int->int->int) ((int_of_num:num->int)2)
                   ((int_pow:int->num->int) ((int_of_num:num->int)2)
                   ((m:num) - (SUC:num->num) (n:num)))))) /\
                  (int_ge:int->int->bool)
                  ((divstep_d:num->int#int#int->int) (n:num)
                  ((d:int),(f':int),(g':int)))
                  ((int_of_num:num->int)0) /\
                  (divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f':int),(g':int)) rem
                  (int_of_num:num->int)2 =
                  (int_of_num:num->int)1
                  ==> ((int_sub:int->int->int)
                       ((divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int)))
                       ((divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int))) ==
                       (int_sub:int->int->int)
                       ((divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int)))
                       ((divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int))))
                      ((int_mod:int->int->int->bool)
                      ((int_mul:int->int->int) ((int_of_num:num->int)2)
                      ((int_pow:int->num->int) ((int_of_num:num->int)2)
                      ((m:num) - (SUC:num->num) (n:num))))) [23]
                    from CONV_TAC INTEGER_RULE;
                  ((int_sub:int->int->int)
                   ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)))
                   ((divstep_f:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int))) ==
                   (int_sub:int->int->int)
                   ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f':int),(g':int)))
                   ((divstep_f:num->int#int#int->int) (n:num)
                   ((d:int),(f':int),(g':int))))
                  ((int_mod:int->int->int->bool)
                  ((int_mul:int->int->int) ((int_of_num:num->int)2)
                  ((int_pow:int->num->int) ((int_of_num:num->int)2)
                  ((m:num) - (SUC:num->num) (n:num))))) [24]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM_LIST ((o) ((o) MP_TAC (end_itlist CONJ)) rev)),5,4,10,12,16,15,18,20,23;
                  ((int_sub:int->int->int)
                   ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)))
                   ((divstep_f:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int))) div
                   (int_of_num:num->int)2 ==
                   (int_sub:int->int->int)
                   ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f':int),(g':int)))
                   ((divstep_f:num->int#int#int->int) (n:num)
                   ((d:int),(f':int),(g':int))) div
                   (int_of_num:num->int)2)
                  ((int_mod:int->int->int->bool)
                  ((int_pow:int->num->int) ((int_of_num:num->int)2)
                  ((m:num) - (SUC:num->num) (n:num)))) [25]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (TRY (MATCH_MP_TAC INT_CONG_DIV2)),5,4,10,12,16,15,18,20,24;
                  ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) ==
                   (divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f':int),(g':int)))
                  ((int_mod:int->int->int->bool)
                  ((int_pow:int->num->int) ((int_of_num:num->int)2)
                  ((m:num) - (SUC:num->num) (n:num)))) /\
                  ((int_sub:int->int->int)
                   ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)))
                   ((divstep_f:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int))) div
                   (int_of_num:num->int)2 ==
                   (int_sub:int->int->int)
                   ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f':int),(g':int)))
                   ((divstep_f:num->int#int#int->int) (n:num)
                   ((d:int),(f':int),(g':int))) div
                   (int_of_num:num->int)2)
                  ((int_mod:int->int->int->bool)
                  ((int_pow:int->num->int) ((int_of_num:num->int)2)
                  ((m:num) - (SUC:num->num) (n:num)))) [26]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT CONJ_TAC),5,4,10,12,16,15,18,20,22,25;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,10,12,16,15,18,20,26;
                ~((int_ge:int->int->bool)
                  ((divstep_d:num->int#int#int->int) (n:num)
                  ((d:int),(f':int),(g':int)))
                  ((int_of_num:num->int)0) /\
                  (divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f':int),(g':int)) rem
                  (int_of_num:num->int)2 =
                  (int_of_num:num->int)1)
                ==> ((divstep_f:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int)) ==
                     (if (F:bool)
                      then (divstep_g:num->int#int#int->int) (n:num)
                           ((d:int),(f':int),(g':int))
                      else (divstep_f:num->int#int#int->int) (n:num)
                           ((d:int),(f':int),(g':int))))
                    ((int_mod:int->int->int->bool)
                    ((int_pow:int->num->int) ((int_of_num:num->int)2)
                    ((m:num) - (SUC:num->num) (n:num)))) /\
                    ((if (F:bool)
                      then (int_sub:int->int->int)
                           ((divstep_g:num->int#int#int->int) (n:num)
                           ((d:int),(f:int),(g:int)))
                           ((divstep_f:num->int#int#int->int) (n:num)
                           ((d:int),(f:int),(g:int))) div
                           (int_of_num:num->int)2
                      else (int_add:int->int->int)
                           ((divstep_g:num->int#int#int->int) (n:num)
                           ((d:int),(f:int),(g:int)))
                           ((int_mul:int->int->int)
                            ((divstep_g:num->int#int#int->int) (n:num)
                             ((d:int),(f':int),(g':int)) rem
                             (int_of_num:num->int)2)
                           ((divstep_f:num->int#int#int->int) (n:num)
                           ((d:int),(f:int),(g:int)))) div
                           (int_of_num:num->int)2) ==
                     (if (F:bool)
                      then (int_sub:int->int->int)
                           ((divstep_g:num->int#int#int->int) (n:num)
                           ((d:int),(f':int),(g':int)))
                           ((divstep_f:num->int#int#int->int) (n:num)
                           ((d:int),(f':int),(g':int))) div
                           (int_of_num:num->int)2
                      else (int_add:int->int->int)
                           ((divstep_g:num->int#int#int->int) (n:num)
                           ((d:int),(f':int),(g':int)))
                           ((int_mul:int->int->int)
                            ((divstep_g:num->int#int#int->int) (n:num)
                             ((d:int),(f':int),(g':int)) rem
                             (int_of_num:num->int)2)
                           ((divstep_f:num->int#int#int->int) (n:num)
                           ((d:int),(f':int),(g':int)))) div
                           (int_of_num:num->int)2))
                    ((int_mod:int->int->int->bool)
                    ((int_pow:int->num->int) ((int_of_num:num->int)2)
                    ((m:num) - (SUC:num->num) (n:num)))) [27]
                proof
                  assume ~((int_ge:int->int->bool)
                           ((divstep_d:num->int#int#int->int) (n:num)
                           ((d:int),(f':int),(g':int)))
                           ((int_of_num:num->int)0) /\
                           (divstep_g:num->int#int#int->int) (n:num)
                           ((d:int),(f':int),(g':int)) rem
                           (int_of_num:num->int)2 =
                           (int_of_num:num->int)1) [28];
                  ((f:int) == (f':int))
                  ((int_mod:int->int->int->bool)
                  ((int_pow:int->num->int) ((int_of_num:num->int)2)
                  (m:num))) /\
                  ((g:int) == (g':int))
                  ((int_mod:int->int->int->bool)
                  ((int_pow:int->num->int) ((int_of_num:num->int)2)
                  (m:num))) /\
                  (SUC:num->num) (n:num) <= (m:num) /\
                  (n:num) <= (m:num) /\
                  (divstep_d:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)) =
                  (divstep_d:num->int#int#int->int) (n:num)
                  ((d:int),(f':int),(g':int)) /\
                  (divstep_mat:num->int#int#int->int^2^2) (n:num)
                  ((d:int),(f:int),(g:int)) =
                  (divstep_mat:num->int#int#int->int^2^2) (n:num)
                  ((d:int),(f':int),(g':int)) /\
                  (((divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)) ==
                    (divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f':int),(g':int)))
                   ((int_mod:int->int->int->bool)
                   ((int_mul:int->int->int) ((int_of_num:num->int)2)
                   ((int_pow:int->num->int) ((int_of_num:num->int)2)
                   ((m:num) - (SUC:num->num) (n:num))))) /\
                   ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)) ==
                    (divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f':int),(g':int)))
                   ((int_mod:int->int->int->bool)
                   ((int_mul:int->int->int) ((int_of_num:num->int)2)
                   ((int_pow:int->num->int) ((int_of_num:num->int)2)
                   ((m:num) - (SUC:num->num) (n:num)))))) /\
                  ~((int_ge:int->int->bool)
                    ((divstep_d:num->int#int#int->int) (n:num)
                    ((d:int),(f':int),(g':int)))
                    ((int_of_num:num->int)0) /\
                    (divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f':int),(g':int)) rem
                    (int_of_num:num->int)2 =
                    (int_of_num:num->int)1)
                  ==> ((divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int)) ==
                       (divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int)))
                      ((int_mod:int->int->int->bool)
                      ((int_pow:int->num->int) ((int_of_num:num->int)2)
                      ((m:num) - (SUC:num->num) (n:num)))) [29]
                    from CONV_TAC INTEGER_RULE;
                  ((divstep_f:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) ==
                   (divstep_f:num->int#int#int->int) (n:num)
                   ((d:int),(f':int),(g':int)))
                  ((int_mod:int->int->int->bool)
                  ((int_pow:int->num->int) ((int_of_num:num->int)2)
                  ((m:num) - (SUC:num->num) (n:num)))) [30]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM_LIST ((o) ((o) MP_TAC (end_itlist CONJ)) rev)),5,4,10,12,16,15,18,28,29;
                  ((f:int) == (f':int))
                  ((int_mod:int->int->int->bool)
                  ((int_pow:int->num->int) ((int_of_num:num->int)2)
                  (m:num))) /\
                  ((g:int) == (g':int))
                  ((int_mod:int->int->int->bool)
                  ((int_pow:int->num->int) ((int_of_num:num->int)2)
                  (m:num))) /\
                  (SUC:num->num) (n:num) <= (m:num) /\
                  (n:num) <= (m:num) /\
                  (divstep_d:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)) =
                  (divstep_d:num->int#int#int->int) (n:num)
                  ((d:int),(f':int),(g':int)) /\
                  (divstep_mat:num->int#int#int->int^2^2) (n:num)
                  ((d:int),(f:int),(g:int)) =
                  (divstep_mat:num->int#int#int->int^2^2) (n:num)
                  ((d:int),(f':int),(g':int)) /\
                  (((divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)) ==
                    (divstep_f:num->int#int#int->int) (n:num)
                    ((d:int),(f':int),(g':int)))
                   ((int_mod:int->int->int->bool)
                   ((int_mul:int->int->int) ((int_of_num:num->int)2)
                   ((int_pow:int->num->int) ((int_of_num:num->int)2)
                   ((m:num) - (SUC:num->num) (n:num))))) /\
                   ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)) ==
                    (divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f':int),(g':int)))
                   ((int_mod:int->int->int->bool)
                   ((int_mul:int->int->int) ((int_of_num:num->int)2)
                   ((int_pow:int->num->int) ((int_of_num:num->int)2)
                   ((m:num) - (SUC:num->num) (n:num)))))) /\
                  ~((int_ge:int->int->bool)
                    ((divstep_d:num->int#int#int->int) (n:num)
                    ((d:int),(f':int),(g':int)))
                    ((int_of_num:num->int)0) /\
                    (divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f':int),(g':int)) rem
                    (int_of_num:num->int)2 =
                    (int_of_num:num->int)1)
                  ==> ((int_add:int->int->int)
                       ((divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int)))
                       ((int_mul:int->int->int)
                        ((divstep_g:num->int#int#int->int) (n:num)
                         ((d:int),(f':int),(g':int)) rem
                         (int_of_num:num->int)2)
                       ((divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int)))) ==
                       (int_add:int->int->int)
                       ((divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int)))
                       ((int_mul:int->int->int)
                        ((divstep_g:num->int#int#int->int) (n:num)
                         ((d:int),(f':int),(g':int)) rem
                         (int_of_num:num->int)2)
                       ((divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int)))))
                      ((int_mod:int->int->int->bool)
                      ((int_mul:int->int->int) ((int_of_num:num->int)2)
                      ((int_pow:int->num->int) ((int_of_num:num->int)2)
                      ((m:num) - (SUC:num->num) (n:num))))) [31]
                    from CONV_TAC INTEGER_RULE;
                  ((int_add:int->int->int)
                   ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)))
                   ((int_mul:int->int->int)
                    ((divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)) rem
                     (int_of_num:num->int)2)
                   ((divstep_f:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)))) ==
                   (int_add:int->int->int)
                   ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f':int),(g':int)))
                   ((int_mul:int->int->int)
                    ((divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)) rem
                     (int_of_num:num->int)2)
                   ((divstep_f:num->int#int#int->int) (n:num)
                   ((d:int),(f':int),(g':int)))))
                  ((int_mod:int->int->int->bool)
                  ((int_mul:int->int->int) ((int_of_num:num->int)2)
                  ((int_pow:int->num->int) ((int_of_num:num->int)2)
                  ((m:num) - (SUC:num->num) (n:num))))) [32]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM_LIST ((o) ((o) MP_TAC (end_itlist CONJ)) rev)),5,4,10,12,16,15,18,28,31;
                  ((int_add:int->int->int)
                   ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)))
                   ((int_mul:int->int->int)
                    ((divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)) rem
                     (int_of_num:num->int)2)
                   ((divstep_f:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)))) div
                   (int_of_num:num->int)2 ==
                   (int_add:int->int->int)
                   ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f':int),(g':int)))
                   ((int_mul:int->int->int)
                    ((divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)) rem
                     (int_of_num:num->int)2)
                   ((divstep_f:num->int#int#int->int) (n:num)
                   ((d:int),(f':int),(g':int)))) div
                   (int_of_num:num->int)2)
                  ((int_mod:int->int->int->bool)
                  ((int_pow:int->num->int) ((int_of_num:num->int)2)
                  ((m:num) - (SUC:num->num) (n:num)))) [33]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (TRY (MATCH_MP_TAC INT_CONG_DIV2)),5,4,10,12,16,15,18,28,32;
                  ((divstep_f:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) ==
                   (divstep_f:num->int#int#int->int) (n:num)
                   ((d:int),(f':int),(g':int)))
                  ((int_mod:int->int->int->bool)
                  ((int_pow:int->num->int) ((int_of_num:num->int)2)
                  ((m:num) - (SUC:num->num) (n:num)))) /\
                  ((int_add:int->int->int)
                   ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)))
                   ((int_mul:int->int->int)
                    ((divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)) rem
                     (int_of_num:num->int)2)
                   ((divstep_f:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)))) div
                   (int_of_num:num->int)2 ==
                   (int_add:int->int->int)
                   ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f':int),(g':int)))
                   ((int_mul:int->int->int)
                    ((divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)) rem
                     (int_of_num:num->int)2)
                   ((divstep_f:num->int#int#int->int) (n:num)
                   ((d:int),(f':int),(g':int)))) div
                   (int_of_num:num->int)2)
                  ((int_mod:int->int->int->bool)
                  ((int_pow:int->num->int) ((int_of_num:num->int)2)
                  ((m:num) - (SUC:num->num) (n:num)))) [34]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT CONJ_TAC),5,4,10,12,16,15,18,28,30,33;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,10,12,16,15,18,28,34;
                ((if (int_ge:int->int->bool)
                     ((divstep_d:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)))
                     ((int_of_num:num->int)0) /\
                     (divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)) rem
                     (int_of_num:num->int)2 =
                     (int_of_num:num->int)1
                  then (divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int))
                  else (divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int))) ==
                 (if (int_ge:int->int->bool)
                     ((divstep_d:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)))
                     ((int_of_num:num->int)0) /\
                     (divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)) rem
                     (int_of_num:num->int)2 =
                     (int_of_num:num->int)1
                  then (divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int))
                  else (divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int))))
                ((int_mod:int->int->int->bool)
                ((int_pow:int->num->int) ((int_of_num:num->int)2)
                ((m:num) - (SUC:num->num) (n:num)))) /\
                ((if (int_ge:int->int->bool)
                     ((divstep_d:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)))
                     ((int_of_num:num->int)0) /\
                     (divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)) rem
                     (int_of_num:num->int)2 =
                     (int_of_num:num->int)1
                  then (int_sub:int->int->int)
                       ((divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int)))
                       ((divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int))) div
                       (int_of_num:num->int)2
                  else (int_add:int->int->int)
                       ((divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int)))
                       ((int_mul:int->int->int)
                        ((divstep_g:num->int#int#int->int) (n:num)
                         ((d:int),(f':int),(g':int)) rem
                         (int_of_num:num->int)2)
                       ((divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int)))) div
                       (int_of_num:num->int)2) ==
                 (if (int_ge:int->int->bool)
                     ((divstep_d:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)))
                     ((int_of_num:num->int)0) /\
                     (divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)) rem
                     (int_of_num:num->int)2 =
                     (int_of_num:num->int)1
                  then (int_sub:int->int->int)
                       ((divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int)))
                       ((divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int))) div
                       (int_of_num:num->int)2
                  else (int_add:int->int->int)
                       ((divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int)))
                       ((int_mul:int->int->int)
                        ((divstep_g:num->int#int#int->int) (n:num)
                         ((d:int),(f':int),(g':int)) rem
                         (int_of_num:num->int)2)
                       ((divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int)))) div
                       (int_of_num:num->int)2))
                ((int_mod:int->int->int->bool)
                ((int_pow:int->num->int) ((int_of_num:num->int)2)
                ((m:num) - (SUC:num->num) (n:num)))) [35]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),5,4,10,12,16,15,18,19,27;
                (if (int_ge:int->int->bool)
                    ((divstep_d:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
                    ((int_of_num:num->int)0) /\
                    (divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f':int),(g':int)) rem
                    (int_of_num:num->int)2 =
                    (int_of_num:num->int)1
                 then (int_sub:int->int->int) ((int_of_num:num->int)2)
                      ((divstep_d:num->int#int#int->int) (n:num)
                      ((d:int),(f:int),(g:int)))
                 else (int_add:int->int->int) ((int_of_num:num->int)2)
                      ((divstep_d:num->int#int#int->int) (n:num)
                      ((d:int),(f:int),(g:int)))) =
                (if (int_ge:int->int->bool)
                    ((divstep_d:num->int#int#int->int) (n:num)
                    ((d:int),(f':int),(g':int)))
                    ((int_of_num:num->int)0) /\
                    (divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f':int),(g':int)) rem
                    (int_of_num:num->int)2 =
                    (int_of_num:num->int)1
                 then (int_sub:int->int->int) ((int_of_num:num->int)2)
                      ((divstep_d:num->int#int#int->int) (n:num)
                      ((d:int),(f':int),(g':int)))
                 else (int_add:int->int->int) ((int_of_num:num->int)2)
                      ((divstep_d:num->int#int#int->int) (n:num)
                      ((d:int),(f':int),(g':int)))) /\
                (imat_mul:int^2^2->int^2^2->int^2^2)
                (if (int_ge:int->int->bool)
                    ((divstep_d:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
                    ((int_of_num:num->int)0) /\
                    (divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f':int),(g':int)) rem
                    (int_of_num:num->int)2 =
                    (int_of_num:num->int)1
                 then (vector:(int^2)list->int^2^2)
                      [(vector:(int)list->int^2)
                       [(int_of_num:num->int)0; (int_of_num:num->int)2];
                       (vector:(int)list->int^2)
                       [(int_neg:int->int) ((int_of_num:num->int)1);
                        (int_of_num:num->int)1]]
                 else (vector:(int^2)list->int^2^2)
                      [(vector:(int)list->int^2)
                       [(int_of_num:num->int)2; (int_of_num:num->int)0];
                       (vector:(int)list->int^2)
                       [(divstep_g:num->int#int#int->int) (n:num)
                        ((d:int),(f':int),(g':int)) rem
                        (int_of_num:num->int)2; (int_of_num:num->int)1]])
                ((divstep_mat:num->int#int#int->int^2^2) (n:num)
                ((d:int),(f:int),(g:int))) =
                (imat_mul:int^2^2->int^2^2->int^2^2)
                (if (int_ge:int->int->bool)
                    ((divstep_d:num->int#int#int->int) (n:num)
                    ((d:int),(f':int),(g':int)))
                    ((int_of_num:num->int)0) /\
                    (divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f':int),(g':int)) rem
                    (int_of_num:num->int)2 =
                    (int_of_num:num->int)1
                 then (vector:(int^2)list->int^2^2)
                      [(vector:(int)list->int^2)
                       [(int_of_num:num->int)0; (int_of_num:num->int)2];
                       (vector:(int)list->int^2)
                       [(int_neg:int->int) ((int_of_num:num->int)1);
                        (int_of_num:num->int)1]]
                 else (vector:(int^2)list->int^2^2)
                      [(vector:(int)list->int^2)
                       [(int_of_num:num->int)2; (int_of_num:num->int)0];
                       (vector:(int)list->int^2)
                       [(divstep_g:num->int#int#int->int) (n:num)
                        ((d:int),(f':int),(g':int)) rem
                        (int_of_num:num->int)2; (int_of_num:num->int)1]])
                ((divstep_mat:num->int#int#int->int^2^2) (n:num)
                ((d:int),(f':int),(g':int))) /\
                ((if (int_ge:int->int->bool)
                     ((divstep_d:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int)))
                     ((int_of_num:num->int)0) /\
                     (divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)) rem
                     (int_of_num:num->int)2 =
                     (int_of_num:num->int)1
                  then (divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int))
                  else (divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int))) ==
                 (if (int_ge:int->int->bool)
                     ((divstep_d:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)))
                     ((int_of_num:num->int)0) /\
                     (divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)) rem
                     (int_of_num:num->int)2 =
                     (int_of_num:num->int)1
                  then (divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int))
                  else (divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int))))
                ((int_mod:int->int->int->bool)
                ((int_pow:int->num->int) ((int_of_num:num->int)2)
                ((m:num) - (SUC:num->num) (n:num)))) /\
                ((if (int_ge:int->int->bool)
                     ((divstep_d:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int)))
                     ((int_of_num:num->int)0) /\
                     (divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)) rem
                     (int_of_num:num->int)2 =
                     (int_of_num:num->int)1
                  then (int_sub:int->int->int)
                       ((divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int)))
                       ((divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int))) div
                       (int_of_num:num->int)2
                  else (int_add:int->int->int)
                       ((divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int)))
                       ((int_mul:int->int->int)
                        ((divstep_g:num->int#int#int->int) (n:num)
                         ((d:int),(f':int),(g':int)) rem
                         (int_of_num:num->int)2)
                       ((divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int)))) div
                       (int_of_num:num->int)2) ==
                 (if (int_ge:int->int->bool)
                     ((divstep_d:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)))
                     ((int_of_num:num->int)0) /\
                     (divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)) rem
                     (int_of_num:num->int)2 =
                     (int_of_num:num->int)1
                  then (int_sub:int->int->int)
                       ((divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int)))
                       ((divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int))) div
                       (int_of_num:num->int)2
                  else (int_add:int->int->int)
                       ((divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int)))
                       ((int_mul:int->int->int)
                        ((divstep_g:num->int#int#int->int) (n:num)
                         ((d:int),(f':int),(g':int)) rem
                         (int_of_num:num->int)2)
                       ((divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int)))) div
                       (int_of_num:num->int)2))
                ((int_mod:int->int->int->bool)
                ((int_pow:int->num->int) ((int_of_num:num->int)2)
                ((m:num) - (SUC:num->num) (n:num)))) [36]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,10,12,16,15,18,35;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  (CONJUNCTS_THEN
     ((o) ((o) SUBST1_TAC (REWRITE_RULE [GSYM INT_REM_EQ]))
        (MATCH_MP
           (INTEGER_RULE
              (parse_term "(a == b) (mod (c * d:int)) ==> (a == b) (mod c)")))))),5,4,10,12,16,15,18,36;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),5,4,10,12,16,15,17;
            (divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) =
            (divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f':int),(g':int)) /\
            (divstep_mat:num->int#int#int->int^2^2) (n:num)
            ((d:int),(f:int),(g:int)) =
            (divstep_mat:num->int#int#int->int^2^2) (n:num)
            ((d:int),(f':int),(g':int)) /\
            ((divstep_f:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)) ==
             (divstep_f:num->int#int#int->int) (n:num)
             ((d:int),(f':int),(g':int)))
            ((int_mod:int->int->int->bool)
            ((int_mul:int->int->int) ((int_of_num:num->int)2)
            ((int_pow:int->num->int) ((int_of_num:num->int)2)
            ((m:num) - (SUC:num->num) (n:num))))) /\
            ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)) ==
             (divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f':int),(g':int)))
            ((int_mod:int->int->int->bool)
            ((int_mul:int->int->int) ((int_of_num:num->int)2)
            ((int_pow:int->num->int) ((int_of_num:num->int)2)
            ((m:num) - (SUC:num->num) (n:num)))))
            ==> (if (int_ge:int->int->bool)
                    ((divstep_d:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
                    ((int_of_num:num->int)0) /\
                    (divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)) rem
                    (int_of_num:num->int)2 =
                    (int_of_num:num->int)1
                 then (int_sub:int->int->int) ((int_of_num:num->int)2)
                      ((divstep_d:num->int#int#int->int) (n:num)
                      ((d:int),(f:int),(g:int)))
                 else (int_add:int->int->int) ((int_of_num:num->int)2)
                      ((divstep_d:num->int#int#int->int) (n:num)
                      ((d:int),(f:int),(g:int)))) =
                (if (int_ge:int->int->bool)
                    ((divstep_d:num->int#int#int->int) (n:num)
                    ((d:int),(f':int),(g':int)))
                    ((int_of_num:num->int)0) /\
                    (divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f':int),(g':int)) rem
                    (int_of_num:num->int)2 =
                    (int_of_num:num->int)1
                 then (int_sub:int->int->int) ((int_of_num:num->int)2)
                      ((divstep_d:num->int#int#int->int) (n:num)
                      ((d:int),(f':int),(g':int)))
                 else (int_add:int->int->int) ((int_of_num:num->int)2)
                      ((divstep_d:num->int#int#int->int) (n:num)
                      ((d:int),(f':int),(g':int)))) /\
                (imat_mul:int^2^2->int^2^2->int^2^2)
                (if (int_ge:int->int->bool)
                    ((divstep_d:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
                    ((int_of_num:num->int)0) /\
                    (divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)) rem
                    (int_of_num:num->int)2 =
                    (int_of_num:num->int)1
                 then (vector:(int^2)list->int^2^2)
                      [(vector:(int)list->int^2)
                       [(int_of_num:num->int)0; (int_of_num:num->int)2];
                       (vector:(int)list->int^2)
                       [(int_neg:int->int) ((int_of_num:num->int)1);
                        (int_of_num:num->int)1]]
                 else (vector:(int^2)list->int^2^2)
                      [(vector:(int)list->int^2)
                       [(int_of_num:num->int)2; (int_of_num:num->int)0];
                       (vector:(int)list->int^2)
                       [(divstep_g:num->int#int#int->int) (n:num)
                        ((d:int),(f:int),(g:int)) rem
                        (int_of_num:num->int)2; (int_of_num:num->int)1]])
                ((divstep_mat:num->int#int#int->int^2^2) (n:num)
                ((d:int),(f:int),(g:int))) =
                (imat_mul:int^2^2->int^2^2->int^2^2)
                (if (int_ge:int->int->bool)
                    ((divstep_d:num->int#int#int->int) (n:num)
                    ((d:int),(f':int),(g':int)))
                    ((int_of_num:num->int)0) /\
                    (divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f':int),(g':int)) rem
                    (int_of_num:num->int)2 =
                    (int_of_num:num->int)1
                 then (vector:(int^2)list->int^2^2)
                      [(vector:(int)list->int^2)
                       [(int_of_num:num->int)0; (int_of_num:num->int)2];
                       (vector:(int)list->int^2)
                       [(int_neg:int->int) ((int_of_num:num->int)1);
                        (int_of_num:num->int)1]]
                 else (vector:(int^2)list->int^2^2)
                      [(vector:(int)list->int^2)
                       [(int_of_num:num->int)2; (int_of_num:num->int)0];
                       (vector:(int)list->int^2)
                       [(divstep_g:num->int#int#int->int) (n:num)
                        ((d:int),(f':int),(g':int)) rem
                        (int_of_num:num->int)2; (int_of_num:num->int)1]])
                ((divstep_mat:num->int#int#int->int^2^2) (n:num)
                ((d:int),(f':int),(g':int))) /\
                ((if (int_ge:int->int->bool)
                     ((divstep_d:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int)))
                     ((int_of_num:num->int)0) /\
                     (divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int)) rem
                     (int_of_num:num->int)2 =
                     (int_of_num:num->int)1
                  then (divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int))
                  else (divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int))) ==
                 (if (int_ge:int->int->bool)
                     ((divstep_d:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)))
                     ((int_of_num:num->int)0) /\
                     (divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)) rem
                     (int_of_num:num->int)2 =
                     (int_of_num:num->int)1
                  then (divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int))
                  else (divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int))))
                ((int_mod:int->int->int->bool)
                ((int_pow:int->num->int) ((int_of_num:num->int)2)
                ((m:num) - (SUC:num->num) (n:num)))) /\
                ((if (int_ge:int->int->bool)
                     ((divstep_d:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int)))
                     ((int_of_num:num->int)0) /\
                     (divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int)) rem
                     (int_of_num:num->int)2 =
                     (int_of_num:num->int)1
                  then (int_sub:int->int->int)
                       ((divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int)))
                       ((divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int))) div
                       (int_of_num:num->int)2
                  else (int_add:int->int->int)
                       ((divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int)))
                       ((int_mul:int->int->int)
                        ((divstep_g:num->int#int#int->int) (n:num)
                         ((d:int),(f:int),(g:int)) rem
                         (int_of_num:num->int)2)
                       ((divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int)))) div
                       (int_of_num:num->int)2) ==
                 (if (int_ge:int->int->bool)
                     ((divstep_d:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)))
                     ((int_of_num:num->int)0) /\
                     (divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)) rem
                     (int_of_num:num->int)2 =
                     (int_of_num:num->int)1
                  then (int_sub:int->int->int)
                       ((divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int)))
                       ((divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int))) div
                       (int_of_num:num->int)2
                  else (int_add:int->int->int)
                       ((divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int)))
                       ((int_mul:int->int->int)
                        ((divstep_g:num->int#int#int->int) (n:num)
                         ((d:int),(f':int),(g':int)) rem
                         (int_of_num:num->int)2)
                       ((divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int)))) div
                       (int_of_num:num->int)2))
                ((int_mod:int->int->int->bool)
                ((int_pow:int->num->int) ((int_of_num:num->int)2)
                ((m:num) - (SUC:num->num) (n:num)))) [37]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPLICATE_TAC 2 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),5,4,10,12,14;
            (divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) =
            (divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f':int),(g':int)) /\
            (divstep_mat:num->int#int#int->int^2^2) (n:num)
            ((d:int),(f:int),(g:int)) =
            (divstep_mat:num->int#int#int->int^2^2) (n:num)
            ((d:int),(f':int),(g':int)) /\
            ((divstep_f:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)) ==
             (divstep_f:num->int#int#int->int) (n:num)
             ((d:int),(f':int),(g':int)))
            ((int_mod:int->int->int->bool)
            ((int_pow:int->num->int) ((int_of_num:num->int)2)
            ((SUC:num->num) ((m:num) - (SUC:num->num) (n:num))))) /\
            ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)) ==
             (divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f':int),(g':int)))
            ((int_mod:int->int->int->bool)
            ((int_pow:int->num->int) ((int_of_num:num->int)2)
            ((SUC:num->num) ((m:num) - (SUC:num->num) (n:num)))))
            ==> (if (int_ge:int->int->bool)
                    ((divstep_d:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
                    ((int_of_num:num->int)0) /\
                    (divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)) rem
                    (int_of_num:num->int)2 =
                    (int_of_num:num->int)1
                 then (int_sub:int->int->int) ((int_of_num:num->int)2)
                      ((divstep_d:num->int#int#int->int) (n:num)
                      ((d:int),(f:int),(g:int)))
                 else (int_add:int->int->int) ((int_of_num:num->int)2)
                      ((divstep_d:num->int#int#int->int) (n:num)
                      ((d:int),(f:int),(g:int)))) =
                (if (int_ge:int->int->bool)
                    ((divstep_d:num->int#int#int->int) (n:num)
                    ((d:int),(f':int),(g':int)))
                    ((int_of_num:num->int)0) /\
                    (divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f':int),(g':int)) rem
                    (int_of_num:num->int)2 =
                    (int_of_num:num->int)1
                 then (int_sub:int->int->int) ((int_of_num:num->int)2)
                      ((divstep_d:num->int#int#int->int) (n:num)
                      ((d:int),(f':int),(g':int)))
                 else (int_add:int->int->int) ((int_of_num:num->int)2)
                      ((divstep_d:num->int#int#int->int) (n:num)
                      ((d:int),(f':int),(g':int)))) /\
                (imat_mul:int^2^2->int^2^2->int^2^2)
                (if (int_ge:int->int->bool)
                    ((divstep_d:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
                    ((int_of_num:num->int)0) /\
                    (divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)) rem
                    (int_of_num:num->int)2 =
                    (int_of_num:num->int)1
                 then (vector:(int^2)list->int^2^2)
                      [(vector:(int)list->int^2)
                       [(int_of_num:num->int)0; (int_of_num:num->int)2];
                       (vector:(int)list->int^2)
                       [(int_neg:int->int) ((int_of_num:num->int)1);
                        (int_of_num:num->int)1]]
                 else (vector:(int^2)list->int^2^2)
                      [(vector:(int)list->int^2)
                       [(int_of_num:num->int)2; (int_of_num:num->int)0];
                       (vector:(int)list->int^2)
                       [(divstep_g:num->int#int#int->int) (n:num)
                        ((d:int),(f:int),(g:int)) rem
                        (int_of_num:num->int)2; (int_of_num:num->int)1]])
                ((divstep_mat:num->int#int#int->int^2^2) (n:num)
                ((d:int),(f:int),(g:int))) =
                (imat_mul:int^2^2->int^2^2->int^2^2)
                (if (int_ge:int->int->bool)
                    ((divstep_d:num->int#int#int->int) (n:num)
                    ((d:int),(f':int),(g':int)))
                    ((int_of_num:num->int)0) /\
                    (divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f':int),(g':int)) rem
                    (int_of_num:num->int)2 =
                    (int_of_num:num->int)1
                 then (vector:(int^2)list->int^2^2)
                      [(vector:(int)list->int^2)
                       [(int_of_num:num->int)0; (int_of_num:num->int)2];
                       (vector:(int)list->int^2)
                       [(int_neg:int->int) ((int_of_num:num->int)1);
                        (int_of_num:num->int)1]]
                 else (vector:(int^2)list->int^2^2)
                      [(vector:(int)list->int^2)
                       [(int_of_num:num->int)2; (int_of_num:num->int)0];
                       (vector:(int)list->int^2)
                       [(divstep_g:num->int#int#int->int) (n:num)
                        ((d:int),(f':int),(g':int)) rem
                        (int_of_num:num->int)2; (int_of_num:num->int)1]])
                ((divstep_mat:num->int#int#int->int^2^2) (n:num)
                ((d:int),(f':int),(g':int))) /\
                ((if (int_ge:int->int->bool)
                     ((divstep_d:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int)))
                     ((int_of_num:num->int)0) /\
                     (divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int)) rem
                     (int_of_num:num->int)2 =
                     (int_of_num:num->int)1
                  then (divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int))
                  else (divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int))) ==
                 (if (int_ge:int->int->bool)
                     ((divstep_d:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)))
                     ((int_of_num:num->int)0) /\
                     (divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)) rem
                     (int_of_num:num->int)2 =
                     (int_of_num:num->int)1
                  then (divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int))
                  else (divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int))))
                ((int_mod:int->int->int->bool)
                ((int_pow:int->num->int) ((int_of_num:num->int)2)
                ((m:num) - (SUC:num->num) (n:num)))) /\
                ((if (int_ge:int->int->bool)
                     ((divstep_d:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int)))
                     ((int_of_num:num->int)0) /\
                     (divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int)) rem
                     (int_of_num:num->int)2 =
                     (int_of_num:num->int)1
                  then (int_sub:int->int->int)
                       ((divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int)))
                       ((divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int))) div
                       (int_of_num:num->int)2
                  else (int_add:int->int->int)
                       ((divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int)))
                       ((int_mul:int->int->int)
                        ((divstep_g:num->int#int#int->int) (n:num)
                         ((d:int),(f:int),(g:int)) rem
                         (int_of_num:num->int)2)
                       ((divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int)))) div
                       (int_of_num:num->int)2) ==
                 (if (int_ge:int->int->bool)
                     ((divstep_d:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)))
                     ((int_of_num:num->int)0) /\
                     (divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)) rem
                     (int_of_num:num->int)2 =
                     (int_of_num:num->int)1
                  then (int_sub:int->int->int)
                       ((divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int)))
                       ((divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int))) div
                       (int_of_num:num->int)2
                  else (int_add:int->int->int)
                       ((divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int)))
                       ((int_mul:int->int->int)
                        ((divstep_g:num->int#int#int->int) (n:num)
                         ((d:int),(f':int),(g':int)) rem
                         (int_of_num:num->int)2)
                       ((divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int)))) div
                       (int_of_num:num->int)2))
                ((int_mod:int->int->int->bool)
                ((int_pow:int->num->int) ((int_of_num:num->int)2)
                ((m:num) - (SUC:num->num) (n:num)))) [38]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [INT_POW]),5,4,10,12,37;
            (divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) =
            (divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f':int),(g':int)) /\
            (divstep_mat:num->int#int#int->int^2^2) (n:num)
            ((d:int),(f:int),(g:int)) =
            (divstep_mat:num->int#int#int->int^2^2) (n:num)
            ((d:int),(f':int),(g':int)) /\
            ((divstep_f:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)) ==
             (divstep_f:num->int#int#int->int) (n:num)
             ((d:int),(f':int),(g':int)))
            ((int_mod:int->int->int->bool)
            ((int_pow:int->num->int) ((int_of_num:num->int)2)
            ((m:num) - (n:num)))) /\
            ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)) ==
             (divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f':int),(g':int)))
            ((int_mod:int->int->int->bool)
            ((int_pow:int->num->int) ((int_of_num:num->int)2)
            ((m:num) - (n:num))))
            ==> (if (int_ge:int->int->bool)
                    ((divstep_d:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
                    ((int_of_num:num->int)0) /\
                    (divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)) rem
                    (int_of_num:num->int)2 =
                    (int_of_num:num->int)1
                 then (int_sub:int->int->int) ((int_of_num:num->int)2)
                      ((divstep_d:num->int#int#int->int) (n:num)
                      ((d:int),(f:int),(g:int)))
                 else (int_add:int->int->int) ((int_of_num:num->int)2)
                      ((divstep_d:num->int#int#int->int) (n:num)
                      ((d:int),(f:int),(g:int)))) =
                (if (int_ge:int->int->bool)
                    ((divstep_d:num->int#int#int->int) (n:num)
                    ((d:int),(f':int),(g':int)))
                    ((int_of_num:num->int)0) /\
                    (divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f':int),(g':int)) rem
                    (int_of_num:num->int)2 =
                    (int_of_num:num->int)1
                 then (int_sub:int->int->int) ((int_of_num:num->int)2)
                      ((divstep_d:num->int#int#int->int) (n:num)
                      ((d:int),(f':int),(g':int)))
                 else (int_add:int->int->int) ((int_of_num:num->int)2)
                      ((divstep_d:num->int#int#int->int) (n:num)
                      ((d:int),(f':int),(g':int)))) /\
                (imat_mul:int^2^2->int^2^2->int^2^2)
                (if (int_ge:int->int->bool)
                    ((divstep_d:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
                    ((int_of_num:num->int)0) /\
                    (divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)) rem
                    (int_of_num:num->int)2 =
                    (int_of_num:num->int)1
                 then (vector:(int^2)list->int^2^2)
                      [(vector:(int)list->int^2)
                       [(int_of_num:num->int)0; (int_of_num:num->int)2];
                       (vector:(int)list->int^2)
                       [(int_neg:int->int) ((int_of_num:num->int)1);
                        (int_of_num:num->int)1]]
                 else (vector:(int^2)list->int^2^2)
                      [(vector:(int)list->int^2)
                       [(int_of_num:num->int)2; (int_of_num:num->int)0];
                       (vector:(int)list->int^2)
                       [(divstep_g:num->int#int#int->int) (n:num)
                        ((d:int),(f:int),(g:int)) rem
                        (int_of_num:num->int)2; (int_of_num:num->int)1]])
                ((divstep_mat:num->int#int#int->int^2^2) (n:num)
                ((d:int),(f:int),(g:int))) =
                (imat_mul:int^2^2->int^2^2->int^2^2)
                (if (int_ge:int->int->bool)
                    ((divstep_d:num->int#int#int->int) (n:num)
                    ((d:int),(f':int),(g':int)))
                    ((int_of_num:num->int)0) /\
                    (divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f':int),(g':int)) rem
                    (int_of_num:num->int)2 =
                    (int_of_num:num->int)1
                 then (vector:(int^2)list->int^2^2)
                      [(vector:(int)list->int^2)
                       [(int_of_num:num->int)0; (int_of_num:num->int)2];
                       (vector:(int)list->int^2)
                       [(int_neg:int->int) ((int_of_num:num->int)1);
                        (int_of_num:num->int)1]]
                 else (vector:(int^2)list->int^2^2)
                      [(vector:(int)list->int^2)
                       [(int_of_num:num->int)2; (int_of_num:num->int)0];
                       (vector:(int)list->int^2)
                       [(divstep_g:num->int#int#int->int) (n:num)
                        ((d:int),(f':int),(g':int)) rem
                        (int_of_num:num->int)2; (int_of_num:num->int)1]])
                ((divstep_mat:num->int#int#int->int^2^2) (n:num)
                ((d:int),(f':int),(g':int))) /\
                ((if (int_ge:int->int->bool)
                     ((divstep_d:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int)))
                     ((int_of_num:num->int)0) /\
                     (divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int)) rem
                     (int_of_num:num->int)2 =
                     (int_of_num:num->int)1
                  then (divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int))
                  else (divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int))) ==
                 (if (int_ge:int->int->bool)
                     ((divstep_d:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)))
                     ((int_of_num:num->int)0) /\
                     (divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)) rem
                     (int_of_num:num->int)2 =
                     (int_of_num:num->int)1
                  then (divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int))
                  else (divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int))))
                ((int_mod:int->int->int->bool)
                ((int_pow:int->num->int) ((int_of_num:num->int)2)
                ((m:num) - (SUC:num->num) (n:num)))) /\
                ((if (int_ge:int->int->bool)
                     ((divstep_d:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int)))
                     ((int_of_num:num->int)0) /\
                     (divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int)) rem
                     (int_of_num:num->int)2 =
                     (int_of_num:num->int)1
                  then (int_sub:int->int->int)
                       ((divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int)))
                       ((divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int))) div
                       (int_of_num:num->int)2
                  else (int_add:int->int->int)
                       ((divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int)))
                       ((int_mul:int->int->int)
                        ((divstep_g:num->int#int#int->int) (n:num)
                         ((d:int),(f:int),(g:int)) rem
                         (int_of_num:num->int)2)
                       ((divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int)))) div
                       (int_of_num:num->int)2) ==
                 (if (int_ge:int->int->bool)
                     ((divstep_d:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)))
                     ((int_of_num:num->int)0) /\
                     (divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)) rem
                     (int_of_num:num->int)2 =
                     (int_of_num:num->int)1
                  then (int_sub:int->int->int)
                       ((divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int)))
                       ((divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int))) div
                       (int_of_num:num->int)2
                  else (int_add:int->int->int)
                       ((divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int)))
                       ((int_mul:int->int->int)
                        ((divstep_g:num->int#int#int->int) (n:num)
                         ((d:int),(f':int),(g':int)) rem
                         (int_of_num:num->int)2)
                       ((divstep_f:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int)))) div
                       (int_of_num:num->int)2))
                ((int_mod:int->int->int->bool)
                ((int_pow:int->num->int) ((int_of_num:num->int)2)
                ((m:num) - (SUC:num->num) (n:num)))) [39]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "m - n = SUC(m - SUC n)") SUBST1_TAC),5,4,10,12,13,38;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,10,12,39;
          ((n:num) <= (m:num)
           ==> (divstep_d:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)) =
               (divstep_d:num->int#int#int->int) (n:num)
               ((d:int),(f':int),(g':int)) /\
               (divstep_mat:num->int#int#int->int^2^2) (n:num)
               ((d:int),(f:int),(g:int)) =
               (divstep_mat:num->int#int#int->int^2^2) (n:num)
               ((d:int),(f':int),(g':int)) /\
               ((divstep_f:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)) ==
                (divstep_f:num->int#int#int->int) (n:num)
                ((d:int),(f':int),(g':int)))
               ((int_mod:int->int->int->bool)
               ((int_pow:int->num->int) ((int_of_num:num->int)2)
               ((m:num) - (n:num)))) /\
               ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)) ==
                (divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f':int),(g':int)))
               ((int_mod:int->int->int->bool)
               ((int_pow:int->num->int) ((int_of_num:num->int)2)
               ((m:num) - (n:num)))))
          ==> (if (int_ge:int->int->bool)
                  ((divstep_d:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))
                  ((int_of_num:num->int)0) /\
                  (divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)) rem
                  (int_of_num:num->int)2 =
                  (int_of_num:num->int)1
               then (int_sub:int->int->int) ((int_of_num:num->int)2)
                    ((divstep_d:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))
               else (int_add:int->int->int) ((int_of_num:num->int)2)
                    ((divstep_d:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)))) =
              (if (int_ge:int->int->bool)
                  ((divstep_d:num->int#int#int->int) (n:num)
                  ((d:int),(f':int),(g':int)))
                  ((int_of_num:num->int)0) /\
                  (divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f':int),(g':int)) rem
                  (int_of_num:num->int)2 =
                  (int_of_num:num->int)1
               then (int_sub:int->int->int) ((int_of_num:num->int)2)
                    ((divstep_d:num->int#int#int->int) (n:num)
                    ((d:int),(f':int),(g':int)))
               else (int_add:int->int->int) ((int_of_num:num->int)2)
                    ((divstep_d:num->int#int#int->int) (n:num)
                    ((d:int),(f':int),(g':int)))) /\
              (imat_mul:int^2^2->int^2^2->int^2^2)
              (if (int_ge:int->int->bool)
                  ((divstep_d:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))
                  ((int_of_num:num->int)0) /\
                  (divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)) rem
                  (int_of_num:num->int)2 =
                  (int_of_num:num->int)1
               then (vector:(int^2)list->int^2^2)
                    [(vector:(int)list->int^2)
                     [(int_of_num:num->int)0; (int_of_num:num->int)2];
                     (vector:(int)list->int^2)
                     [(int_neg:int->int) ((int_of_num:num->int)1);
                      (int_of_num:num->int)1]]
               else (vector:(int^2)list->int^2^2)
                    [(vector:(int)list->int^2)
                     [(int_of_num:num->int)2; (int_of_num:num->int)0];
                     (vector:(int)list->int^2)
                     [(divstep_g:num->int#int#int->int) (n:num)
                      ((d:int),(f:int),(g:int)) rem
                      (int_of_num:num->int)2; (int_of_num:num->int)1]])
              ((divstep_mat:num->int#int#int->int^2^2) (n:num)
              ((d:int),(f:int),(g:int))) =
              (imat_mul:int^2^2->int^2^2->int^2^2)
              (if (int_ge:int->int->bool)
                  ((divstep_d:num->int#int#int->int) (n:num)
                  ((d:int),(f':int),(g':int)))
                  ((int_of_num:num->int)0) /\
                  (divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f':int),(g':int)) rem
                  (int_of_num:num->int)2 =
                  (int_of_num:num->int)1
               then (vector:(int^2)list->int^2^2)
                    [(vector:(int)list->int^2)
                     [(int_of_num:num->int)0; (int_of_num:num->int)2];
                     (vector:(int)list->int^2)
                     [(int_neg:int->int) ((int_of_num:num->int)1);
                      (int_of_num:num->int)1]]
               else (vector:(int^2)list->int^2^2)
                    [(vector:(int)list->int^2)
                     [(int_of_num:num->int)2; (int_of_num:num->int)0];
                     (vector:(int)list->int^2)
                     [(divstep_g:num->int#int#int->int) (n:num)
                      ((d:int),(f':int),(g':int)) rem
                      (int_of_num:num->int)2; (int_of_num:num->int)1]])
              ((divstep_mat:num->int#int#int->int^2^2) (n:num)
              ((d:int),(f':int),(g':int))) /\
              ((if (int_ge:int->int->bool)
                   ((divstep_d:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)))
                   ((int_of_num:num->int)0) /\
                   (divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2 =
                   (int_of_num:num->int)1
                then (divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int))
                else (divstep_f:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int))) ==
               (if (int_ge:int->int->bool)
                   ((divstep_d:num->int#int#int->int) (n:num)
                   ((d:int),(f':int),(g':int)))
                   ((int_of_num:num->int)0) /\
                   (divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f':int),(g':int)) rem
                   (int_of_num:num->int)2 =
                   (int_of_num:num->int)1
                then (divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int))
                else (divstep_f:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int))))
              ((int_mod:int->int->int->bool)
              ((int_pow:int->num->int) ((int_of_num:num->int)2)
              ((m:num) - (SUC:num->num) (n:num)))) /\
              ((if (int_ge:int->int->bool)
                   ((divstep_d:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)))
                   ((int_of_num:num->int)0) /\
                   (divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2 =
                   (int_of_num:num->int)1
                then (int_sub:int->int->int)
                     ((divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int)))
                     ((divstep_f:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int))) div
                     (int_of_num:num->int)2
                else (int_add:int->int->int)
                     ((divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int)))
                     ((int_mul:int->int->int)
                      ((divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f:int),(g:int)) rem
                       (int_of_num:num->int)2)
                     ((divstep_f:num->int#int#int->int) (n:num)
                     ((d:int),(f:int),(g:int)))) div
                     (int_of_num:num->int)2) ==
               (if (int_ge:int->int->bool)
                   ((divstep_d:num->int#int#int->int) (n:num)
                   ((d:int),(f':int),(g':int)))
                   ((int_of_num:num->int)0) /\
                   (divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f':int),(g':int)) rem
                   (int_of_num:num->int)2 =
                   (int_of_num:num->int)1
                then (int_sub:int->int->int)
                     ((divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)))
                     ((divstep_f:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int))) div
                     (int_of_num:num->int)2
                else (int_add:int->int->int)
                     ((divstep_g:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)))
                     ((int_mul:int->int->int)
                      ((divstep_g:num->int#int#int->int) (n:num)
                       ((d:int),(f':int),(g':int)) rem
                       (int_of_num:num->int)2)
                     ((divstep_f:num->int#int#int->int) (n:num)
                     ((d:int),(f':int),(g':int)))) div
                     (int_of_num:num->int)2))
              ((int_mod:int->int->int->bool)
              ((int_pow:int->num->int) ((int_of_num:num->int)2)
              ((m:num) - (SUC:num->num) (n:num)))) [40]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM
  ((o) ASSUME_TAC
     (MATCH_MP (ARITH_RULE (parse_term "SUC n <= m ==> n <= m"))))),5,4,10,11;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (check ((o) is_imp concl)))),5,4,8,10,40;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [divstep_mat; DIVSTEP_D; DIVSTEP_F; DIVSTEP_G; SUB_0]),5,4,8,9;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (INDUCT_TAC),5,4,6,7;
    ((f:int) == (f':int))
    ((int_mod:int->int->int->bool)
    ((int_pow:int->num->int) ((int_of_num:num->int)2) (m:num)))
    ==> ((g:int) == (g':int))
        ((int_mod:int->int->int->bool)
        ((int_pow:int->num->int) ((int_of_num:num->int)2) (m:num)))
    ==> (!(n:num).
             (n:num) <= (m:num)
             ==> (divstep_d:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)) =
                 (divstep_d:num->int#int#int->int) (n:num)
                 ((d:int),(f':int),(g':int)) /\
                 (divstep_mat:num->int#int#int->int^2^2) (n:num)
                 ((d:int),(f:int),(g:int)) =
                 (divstep_mat:num->int#int#int->int^2^2) (n:num)
                 ((d:int),(f':int),(g':int)) /\
                 ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)) ==
                  (divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f':int),(g':int)))
                 ((int_mod:int->int->int->bool)
                 ((int_pow:int->num->int) ((int_of_num:num->int)2)
                 ((m:num) - (n:num)))) /\
                 ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)) ==
                  (divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f':int),(g':int)))
                 ((int_mod:int->int->int->bool)
                 ((int_pow:int->num->int) ((int_of_num:num->int)2)
                 ((m:num) - (n:num))))) [41]
      by MIZ3_HOL_BRANCHES [] 1 (REPEAT DISCH_TAC),3;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM]),41;
qed by MIZ3_HOL_BRANCHES [] 1 (REPLICATE_TAC 6 GEN_TAC),2;
|miz}));;

let DIVSTEP_D_CONGRUENCE = Miz3_inline.prove
 (`!d f g f' g' n.
        (f == f') (mod (&2 pow n)) /\ (g == g') (mod (&2 pow n))
        ==> divstep_d n (d,f,g) = divstep_d n (d,f',g')`,
  ("@binding:Divstep/idivstep.ml:403:4:DIVSTEP_D_CONGRUENCE:0", {miz|forall d f g f' g' n.
    (f == f') (mod (&2 pow n)) /\ (g == g') (mod (&2 pow n))
    ==> divstep_d n (d,f,g) = divstep_d n (d,f',g') by MESON_TAC [DIVSTEP_CONGRUENCE; LE_REFL];
|miz}));;

let DIVSTEP_D_CONGRUENCE_GEN = Miz3_inline.prove
 (`!d f g d' f' g' n.
        d = d' /\ (f == f') (mod (&2 pow n)) /\ (g == g') (mod (&2 pow n))
        ==> divstep_d n (d,f,g) = divstep_d n (d',f',g')`,
  ("@binding:Divstep/idivstep.ml:409:4:DIVSTEP_D_CONGRUENCE_GEN:0", {miz|forall d f g d' f' g' n.
    d = d' /\ (f == f') (mod (&2 pow n)) /\ (g == g') (mod (&2 pow n))
    ==> divstep_d n (d,f,g) = divstep_d n (d',f',g') by MESON_TAC [DIVSTEP_CONGRUENCE; LE_REFL];
|miz}));;

let DIVSTEP_MAT_CONGRUENCE = Miz3_inline.prove
 (`!d f g f' g' n.
        (f == f') (mod (&2 pow n)) /\ (g == g') (mod (&2 pow n))
        ==> divstep_mat n (d,f,g) = divstep_mat n (d,f',g')`,
  ("@binding:Divstep/idivstep.ml:415:4:DIVSTEP_MAT_CONGRUENCE:0", {miz|forall d f g f' g' n.
    (f == f') (mod (&2 pow n)) /\ (g == g') (mod (&2 pow n))
    ==> divstep_mat n (d,f,g) = divstep_mat n (d,f',g') by MESON_TAC [DIVSTEP_CONGRUENCE; LE_REFL];
|miz}));;

let DIVSTEP_MAT_CONGRUENCE_GEN = Miz3_inline.prove
 (`!d f g d' f' g' n.
        d = d' /\ (f == f') (mod (&2 pow n)) /\ (g == g') (mod (&2 pow n))
        ==> divstep_mat n (d,f,g) = divstep_mat n (d',f',g')`,
  ("@binding:Divstep/idivstep.ml:421:4:DIVSTEP_MAT_CONGRUENCE_GEN:0", {miz|forall d f g d' f' g' n.
    d = d' /\ (f == f') (mod (&2 pow n)) /\ (g == g') (mod (&2 pow n))
    ==> divstep_mat n (d,f,g) = divstep_mat n (d',f',g') by MESON_TAC [DIVSTEP_CONGRUENCE; LE_REFL];
|miz}));;

let DIVSTEP_D_MOD = Miz3_inline.prove
 (`!m n d f g.
        m <= n
        ==> divstep_d m (d,f rem &2 pow n,g rem &2 pow n) =
            divstep_d m (d,f,g)`,
  ("@binding:Divstep/idivstep.ml:427:4:DIVSTEP_D_MOD:0", {miz|forall m n d f g.
    m <= n
    ==> divstep_d m (d,f rem &2 pow n,g rem &2 pow n) =
        divstep_d m (d,f,g)
proof
  let m n be num;
  let d f g be int;
  assume m <= n [hyp];
  (f rem &2 pow n == f) (mod (&2 pow m)) /\
  (g rem &2 pow n == g) (mod (&2 pow m)) [sufficient]
  proof
    thus (f rem &2 pow n == f) (mod (&2 pow m))
    proof
      exists m'. (f rem &2 pow n == f) (mod m') /\ &2 pow m divides m' [sufficient4]
      proof
        take (&2 :int) pow n;
        &2 pow m divides &2 pow n [sufficient5] by ASM_SIMP_TAC [INT_DIVIDES_POW_LE_IMP], hyp;
      qed by ASM_REWRITE_TAC [INT_CONG_LREM; INT_CONG_REFL], hyp, sufficient5;
    qed by MATCH_MP_TAC
      (INTEGER_RULE
         `!m:int. (x == y) (mod m) /\ n divides m ==> (x == y) (mod n)`), sufficient4;
    thus (g rem &2 pow n == g) (mod (&2 pow m))
    proof
      exists m'. (g rem &2 pow n == g) (mod m') /\ &2 pow m divides m' [sufficient2]
      proof
        take (&2 :int) pow n;
        &2 pow m divides &2 pow n [sufficient3] by ASM_SIMP_TAC [INT_DIVIDES_POW_LE_IMP], hyp;
      qed by ASM_REWRITE_TAC [INT_CONG_LREM; INT_CONG_REFL], hyp, sufficient3;
    qed by MATCH_MP_TAC
      (INTEGER_RULE
         `!m:int. (x == y) (mod m) /\ n divides m ==> (x == y) (mod n)`), sufficient2;
  end;
qed by MATCH_MP_TAC DIVSTEP_D_CONGRUENCE, sufficient;
|miz}));;

let DIVSTEP_MAT_MOD = Miz3_inline.prove
 (`!m n d f g.
        m <= n
        ==> divstep_mat m (d,f rem &2 pow n,g rem &2 pow n) =
            divstep_mat m (d,f,g)`,
  ("@binding:Divstep/idivstep.ml:439:4:DIVSTEP_MAT_MOD:0", {miz|forall m n d f g.
    m <= n
    ==> divstep_mat m (d,f rem &2 pow n,g rem &2 pow n) =
        divstep_mat m (d,f,g)
proof
  let m n be num;
  let d f g be int;
  assume m <= n [hyp];
  (f rem &2 pow n == f) (mod (&2 pow m)) /\
  (g rem &2 pow n == g) (mod (&2 pow m)) [sufficient]
  proof
    thus (f rem &2 pow n == f) (mod (&2 pow m))
    proof
      exists m'. (f rem &2 pow n == f) (mod m') /\ &2 pow m divides m' [sufficient4]
      proof
        take (&2 :int) pow n;
        &2 pow m divides &2 pow n [sufficient5] by ASM_SIMP_TAC [INT_DIVIDES_POW_LE_IMP], hyp;
      qed by ASM_REWRITE_TAC [INT_CONG_LREM; INT_CONG_REFL], hyp, sufficient5;
    qed by MATCH_MP_TAC
      (INTEGER_RULE
         `!m:int. (x == y) (mod m) /\ n divides m ==> (x == y) (mod n)`), sufficient4;
    thus (g rem &2 pow n == g) (mod (&2 pow m))
    proof
      exists m'. (g rem &2 pow n == g) (mod m') /\ &2 pow m divides m' [sufficient2]
      proof
        take (&2 :int) pow n;
        &2 pow m divides &2 pow n [sufficient3] by ASM_SIMP_TAC [INT_DIVIDES_POW_LE_IMP], hyp;
      qed by ASM_REWRITE_TAC [INT_CONG_LREM; INT_CONG_REFL], hyp, sufficient3;
    qed by MATCH_MP_TAC
      (INTEGER_RULE
         `!m:int. (x == y) (mod m) /\ n divides m ==> (x == y) (mod n)`), sufficient2;
  end;
qed by MATCH_MP_TAC DIVSTEP_MAT_CONGRUENCE, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Invariance of divstep_d and divstep_mat under negation.                   *)
(* ------------------------------------------------------------------------- *)

let [DIVSTEP_D_NEG; DIVSTEP_MAT_NEG; DIVSTEP_F_NEG; DIVSTEP_G_NEG] =
 [(Miz3_inline.theorem "@binding:Divstep/idivstep.ml:455:5:DIVSTEP_D_NEG:0" {miz|!(n:num) (d:int) (f:int) (g:int).
    (f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
    ==> (divstep_d:num->int#int#int->int) (n:num)
        ((d:int),(int_neg:int->int) (f:int),(int_neg:int->int) (g:int)) =
        (divstep_d:num->int#int#int->int) (n:num)
        ((d:int),(f:int),(g:int)) [1]
proof
  !(d:int) (f:int) (g:int) (n:num).
      ((f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_d:num->int#int#int->int) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (divstep_d:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) /\
      ((f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_mat:num->int#int#int->int^2^2) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (divstep_mat:num->int#int#int->int^2^2) (n:num)
           ((d:int),(f:int),(g:int))) /\
      ((f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_f:num->int#int#int->int) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (int_neg:int->int)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) /\
      ((f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_g:num->int#int#int->int) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (int_neg:int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) [2]
  proof
    let d f g be int;
    (f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
    ==> (!(n:num).
             ((f:int) rem (int_of_num:num->int)2 =
              (int_of_num:num->int)1
              ==> (divstep_d:num->int#int#int->int) (n:num)
                  ((d:int),
                   (int_neg:int->int) (f:int),
                   (int_neg:int->int) (g:int)) =
                  (divstep_d:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))) /\
             ((f:int) rem (int_of_num:num->int)2 =
              (int_of_num:num->int)1
              ==> (divstep_mat:num->int#int#int->int^2^2) (n:num)
                  ((d:int),
                   (int_neg:int->int) (f:int),
                   (int_neg:int->int) (g:int)) =
                  (divstep_mat:num->int#int#int->int^2^2) (n:num)
                  ((d:int),(f:int),(g:int))) /\
             ((f:int) rem (int_of_num:num->int)2 =
              (int_of_num:num->int)1
              ==> (divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),
                   (int_neg:int->int) (f:int),
                   (int_neg:int->int) (g:int)) =
                  (int_neg:int->int)
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))) /\
             ((f:int) rem (int_of_num:num->int)2 =
              (int_of_num:num->int)1
              ==> (divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),
                   (int_neg:int->int) (f:int),
                   (int_neg:int->int) (g:int)) =
                  (int_neg:int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))))) [3]
    proof
      assume (f:int) rem (int_of_num:num->int)2 =
             (int_of_num:num->int)1 [4];
      (divstep_d:num->int#int#int->int) 0
      ((d:int),(int_neg:int->int) (f:int),(int_neg:int->int) (g:int)) =
      (divstep_d:num->int#int#int->int) 0 ((d:int),(f:int),(g:int)) /\
      (divstep_mat:num->int#int#int->int^2^2) 0
      ((d:int),(int_neg:int->int) (f:int),(int_neg:int->int) (g:int)) =
      (divstep_mat:num->int#int#int->int^2^2) 0
      ((d:int),(f:int),(g:int)) /\
      (divstep_f:num->int#int#int->int) 0
      ((d:int),(int_neg:int->int) (f:int),(int_neg:int->int) (g:int)) =
      (int_neg:int->int)
      ((divstep_f:num->int#int#int->int) 0 ((d:int),(f:int),(g:int))) /\
      (divstep_g:num->int#int#int->int) 0
      ((d:int),(int_neg:int->int) (f:int),(int_neg:int->int) (g:int)) =
      (int_neg:int->int)
      ((divstep_g:num->int#int#int->int) 0 ((d:int),(f:int),(g:int))) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [DIVSTEP_D; DIVSTEP_F; DIVSTEP_G; divstep_mat]),4;
      !(n:num).
          (divstep_d:num->int#int#int->int) (n:num)
          ((d:int),
           (int_neg:int->int) (f:int),
           (int_neg:int->int) (g:int)) =
          (divstep_d:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int)) /\
          (divstep_mat:num->int#int#int->int^2^2) (n:num)
          ((d:int),
           (int_neg:int->int) (f:int),
           (int_neg:int->int) (g:int)) =
          (divstep_mat:num->int#int#int->int^2^2) (n:num)
          ((d:int),(f:int),(g:int)) /\
          (divstep_f:num->int#int#int->int) (n:num)
          ((d:int),
           (int_neg:int->int) (f:int),
           (int_neg:int->int) (g:int)) =
          (int_neg:int->int)
          ((divstep_f:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int))) /\
          (divstep_g:num->int#int#int->int) (n:num)
          ((d:int),
           (int_neg:int->int) (f:int),
           (int_neg:int->int) (g:int)) =
          (int_neg:int->int)
          ((divstep_g:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int)))
          ==> (divstep_d:num->int#int#int->int)
              ((SUC:num->num) (n:num))
              ((d:int),
               (int_neg:int->int) (f:int),
               (int_neg:int->int) (g:int)) =
              (divstep_d:num->int#int#int->int)
              ((SUC:num->num) (n:num))
              ((d:int),(f:int),(g:int)) /\
              (divstep_mat:num->int#int#int->int^2^2)
              ((SUC:num->num) (n:num))
              ((d:int),
               (int_neg:int->int) (f:int),
               (int_neg:int->int) (g:int)) =
              (divstep_mat:num->int#int#int->int^2^2)
              ((SUC:num->num) (n:num))
              ((d:int),(f:int),(g:int)) /\
              (divstep_f:num->int#int#int->int)
              ((SUC:num->num) (n:num))
              ((d:int),
               (int_neg:int->int) (f:int),
               (int_neg:int->int) (g:int)) =
              (int_neg:int->int)
              ((divstep_f:num->int#int#int->int)
               ((SUC:num->num) (n:num))
              ((d:int),(f:int),(g:int))) /\
              (divstep_g:num->int#int#int->int)
              ((SUC:num->num) (n:num))
              ((d:int),
               (int_neg:int->int) (f:int),
               (int_neg:int->int) (g:int)) =
              (int_neg:int->int)
              ((divstep_g:num->int#int#int->int)
               ((SUC:num->num) (n:num))
              ((d:int),(f:int),(g:int))) [6]
      proof
        let n be num;
        assume (divstep_d:num->int#int#int->int) (n:num)
               ((d:int),
                (int_neg:int->int) (f:int),
                (int_neg:int->int) (g:int)) =
               (divstep_d:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)) /\
               (divstep_mat:num->int#int#int->int^2^2) (n:num)
               ((d:int),
                (int_neg:int->int) (f:int),
                (int_neg:int->int) (g:int)) =
               (divstep_mat:num->int#int#int->int^2^2) (n:num)
               ((d:int),(f:int),(g:int)) /\
               (divstep_f:num->int#int#int->int) (n:num)
               ((d:int),
                (int_neg:int->int) (f:int),
                (int_neg:int->int) (g:int)) =
               (int_neg:int->int)
               ((divstep_f:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int))) /\
               (divstep_g:num->int#int#int->int) (n:num)
               ((d:int),
                (int_neg:int->int) (f:int),
                (int_neg:int->int) (g:int)) =
               (int_neg:int->int)
               ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int))) [7];
        (int_ge:int->int->bool)
        ((divstep_d:num->int#int#int->int) (n:num)
        ((d:int),(f:int),(g:int)))
        ((int_of_num:num->int)0) /\
        (divstep_g:num->int#int#int->int) (n:num)
        ((d:int),(f:int),(g:int)) rem
        (int_of_num:num->int)2 =
        (int_of_num:num->int)1
        ==> (int_neg:int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))) =
            (int_neg:int->int)
            (if (T:bool)
             then (divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))
             else (divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))) /\
            (if (T:bool)
             then (int_sub:int->int->int)
                  ((int_neg:int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))))
                  ((int_neg:int->int)
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))) div
                  (int_of_num:num->int)2
             else (int_add:int->int->int)
                  ((int_neg:int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))))
                  ((int_mul:int->int->int)
                   ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)) rem
                    (int_of_num:num->int)2)
                  ((int_neg:int->int)
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))))) div
                  (int_of_num:num->int)2) =
            (int_neg:int->int)
            (if (T:bool)
             then (int_sub:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))) div
                  (int_of_num:num->int)2
             else (int_add:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))
                  ((int_mul:int->int->int)
                   ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)) rem
                    (int_of_num:num->int)2)
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))) div
                  (int_of_num:num->int)2) [8]
        proof
          assume (int_ge:int->int->bool)
                 ((divstep_d:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_of_num:num->int)0) /\
                 (divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)) rem
                 (int_of_num:num->int)2 =
                 (int_of_num:num->int)1 [9];
          (if ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)) rem
               (int_of_num:num->int)2 =
               (int_of_num:num->int)0) =
              (divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)) rem
              (int_of_num:num->int)2 =
              (int_of_num:num->int)0
           then (int_neg:int->int)
                ((int_sub:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) div
                 (int_of_num:num->int)2)
           else (int_sub:int->int->int)
                ((int_neg:int->int)
                ((int_sub:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) div
                 (int_of_num:num->int)2))
                ((int_sgn:int->int) ((int_of_num:num->int)2))) =
          (int_neg:int->int)
          ((int_sub:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) div
           (int_of_num:num->int)2) [10]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [INT_REM_REM; DIVSTEP_F_ODD]),4,7,9;
          (if (int_divides:int->int->bool) ((int_of_num:num->int)2)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))) =
              (int_divides:int->int->bool) ((int_of_num:num->int)2)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
           then (int_neg:int->int)
                ((int_sub:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) div
                 (int_of_num:num->int)2)
           else (int_sub:int->int->int)
                ((int_neg:int->int)
                ((int_sub:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) div
                 (int_of_num:num->int)2))
                ((int_sgn:int->int) ((int_of_num:num->int)2))) =
          (int_neg:int->int)
          ((int_sub:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) div
           (int_of_num:num->int)2) [11]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM (CONJUNCT1 INT_REM_2_DIVIDES)]),4,7,9,10;
          (if (int_divides:int->int->bool) ((int_of_num:num->int)2)
              ((int_sub:int->int->int)
               ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))))
           then (int_neg:int->int)
                ((int_sub:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) div
                 (int_of_num:num->int)2)
           else (int_sub:int->int->int)
                ((int_neg:int->int)
                ((int_sub:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) div
                 (int_of_num:num->int)2))
                ((int_sgn:int->int) ((int_of_num:num->int)2))) =
          (int_neg:int->int)
          ((int_sub:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) div
           (int_of_num:num->int)2) [12]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INT_2_DIVIDES_ADD; INT_2_DIVIDES_SUB; INT_2_DIVIDES_MUL]),4,7,9,11;
          (if (int_sub:int->int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))) rem
              (int_of_num:num->int)2 =
              (int_of_num:num->int)0
           then (int_neg:int->int)
                ((int_sub:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) div
                 (int_of_num:num->int)2)
           else (int_sub:int->int->int)
                ((int_neg:int->int)
                ((int_sub:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) div
                 (int_of_num:num->int)2))
                ((int_sgn:int->int) ((int_of_num:num->int)2))) =
          (int_neg:int->int)
          ((int_sub:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) div
           (int_of_num:num->int)2) [13]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INT_REM_2_DIVIDES]),4,7,9,12;
          (int_neg:int->int)
          ((int_sub:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
          ((divstep_f:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int)))) div
          (int_of_num:num->int)2 =
          (int_neg:int->int)
          ((int_sub:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) div
           (int_of_num:num->int)2) [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [INT_DIV_LNEG]),4,7,9,13;
          (int_sub:int->int->int)
          ((int_neg:int->int)
          ((divstep_g:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int))))
          ((int_neg:int->int)
          ((divstep_f:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int)))) div
          (int_of_num:num->int)2 =
          (int_neg:int->int)
          ((int_sub:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) div
           (int_of_num:num->int)2) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INT_ARITH (parse_term "--x - --y:int = --(x - y)")]),4,7,9,14;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,7,9,15;
        ~((int_ge:int->int->bool)
          ((divstep_d:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int)))
          ((int_of_num:num->int)0) /\
          (divstep_g:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int)) rem
          (int_of_num:num->int)2 =
          (int_of_num:num->int)1)
        ==> (int_neg:int->int)
            ((divstep_f:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))) =
            (int_neg:int->int)
            (if (F:bool)
             then (divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))
             else (divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))) /\
            (if (F:bool)
             then (int_sub:int->int->int)
                  ((int_neg:int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))))
                  ((int_neg:int->int)
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))) div
                  (int_of_num:num->int)2
             else (int_add:int->int->int)
                  ((int_neg:int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))))
                  ((int_mul:int->int->int)
                   ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)) rem
                    (int_of_num:num->int)2)
                  ((int_neg:int->int)
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))))) div
                  (int_of_num:num->int)2) =
            (int_neg:int->int)
            (if (F:bool)
             then (int_sub:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))) div
                  (int_of_num:num->int)2
             else (int_add:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))
                  ((int_mul:int->int->int)
                   ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)) rem
                    (int_of_num:num->int)2)
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))) div
                  (int_of_num:num->int)2) [16]
        proof
          assume ~((int_ge:int->int->bool)
                   ((divstep_d:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)))
                   ((int_of_num:num->int)0) /\
                   (divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2 =
                   (int_of_num:num->int)1) [17];
          (if ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)) rem
               (int_of_num:num->int)2 =
               (int_of_num:num->int)0) =
              ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)) rem
               (int_of_num:num->int)2 =
               (int_of_num:num->int)0 \/
               (int_of_num:num->int)1 = (int_of_num:num->int)0)
           then (int_neg:int->int)
                ((int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2)
           else (int_sub:int->int->int)
                ((int_neg:int->int)
                ((int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2))
                ((int_sgn:int->int) ((int_of_num:num->int)2))) =
          (int_neg:int->int)
          ((int_add:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((int_mul:int->int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)) rem
             (int_of_num:num->int)2)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) div
           (int_of_num:num->int)2) [18]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC INT_REDUCE_CONV),4,7,17;
          (if ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)) rem
               (int_of_num:num->int)2 =
               (int_of_num:num->int)0) =
              ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)) rem
               (int_of_num:num->int)2 rem
               (int_of_num:num->int)2 =
               (int_of_num:num->int)0 \/
               (divstep_f:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)) rem
               (int_of_num:num->int)2 =
               (int_of_num:num->int)0)
           then (int_neg:int->int)
                ((int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2)
           else (int_sub:int->int->int)
                ((int_neg:int->int)
                ((int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2))
                ((int_sgn:int->int) ((int_of_num:num->int)2))) =
          (int_neg:int->int)
          ((int_add:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((int_mul:int->int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)) rem
             (int_of_num:num->int)2)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) div
           (int_of_num:num->int)2) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [INT_REM_REM; DIVSTEP_F_ODD]),4,7,17,18;
          (if (int_divides:int->int->bool) ((int_of_num:num->int)2)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))) =
              ((int_divides:int->int->bool) ((int_of_num:num->int)2)
               ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)) rem
                (int_of_num:num->int)2) \/
               (int_divides:int->int->bool) ((int_of_num:num->int)2)
               ((divstep_f:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int))))
           then (int_neg:int->int)
                ((int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2)
           else (int_sub:int->int->int)
                ((int_neg:int->int)
                ((int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2))
                ((int_sgn:int->int) ((int_of_num:num->int)2))) =
          (int_neg:int->int)
          ((int_add:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((int_mul:int->int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)) rem
             (int_of_num:num->int)2)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) div
           (int_of_num:num->int)2) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM (CONJUNCT1 INT_REM_2_DIVIDES)]),4,7,17,19;
          (if (int_divides:int->int->bool) ((int_of_num:num->int)2)
              ((int_add:int->int->int)
               ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))
              ((int_mul:int->int->int)
               ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)) rem
                (int_of_num:num->int)2)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))))
           then (int_neg:int->int)
                ((int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2)
           else (int_sub:int->int->int)
                ((int_neg:int->int)
                ((int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2))
                ((int_sgn:int->int) ((int_of_num:num->int)2))) =
          (int_neg:int->int)
          ((int_add:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((int_mul:int->int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)) rem
             (int_of_num:num->int)2)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) div
           (int_of_num:num->int)2) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INT_2_DIVIDES_ADD; INT_2_DIVIDES_SUB; INT_2_DIVIDES_MUL]),4,7,17,20;
          (if (int_add:int->int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
              ((int_mul:int->int->int)
               ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)) rem
                (int_of_num:num->int)2)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))) rem
              (int_of_num:num->int)2 =
              (int_of_num:num->int)0
           then (int_neg:int->int)
                ((int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2)
           else (int_sub:int->int->int)
                ((int_neg:int->int)
                ((int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2))
                ((int_sgn:int->int) ((int_of_num:num->int)2))) =
          (int_neg:int->int)
          ((int_add:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((int_mul:int->int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)) rem
             (int_of_num:num->int)2)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) div
           (int_of_num:num->int)2) [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INT_REM_2_DIVIDES]),4,7,17,21;
          (int_neg:int->int)
          ((int_add:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
          ((int_mul:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2)
          ((divstep_f:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int))))) div
          (int_of_num:num->int)2 =
          (int_neg:int->int)
          ((int_add:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((int_mul:int->int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)) rem
             (int_of_num:num->int)2)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) div
           (int_of_num:num->int)2) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [INT_DIV_LNEG]),4,7,17,22;
          (int_add:int->int->int)
          ((int_neg:int->int)
          ((divstep_g:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int))))
          ((int_mul:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2)
          ((int_neg:int->int)
          ((divstep_f:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int))))) div
          (int_of_num:num->int)2 =
          (int_neg:int->int)
          ((int_add:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((int_mul:int->int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)) rem
             (int_of_num:num->int)2)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) div
           (int_of_num:num->int)2) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INT_ARITH (parse_term "--x + y * --z:int = --(x + y * z)")]),4,7,17,23;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,7,17,24;
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (int_neg:int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
         else (int_neg:int->int)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))) =
        (int_neg:int->int)
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))
         else (divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))) /\
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (int_sub:int->int->int)
              ((int_neg:int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))))
              ((int_neg:int->int)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))) div
              (int_of_num:num->int)2
         else (int_add:int->int->int)
              ((int_neg:int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))))
              ((int_mul:int->int->int)
               ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)) rem
                (int_of_num:num->int)2)
              ((int_neg:int->int)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))))) div
              (int_of_num:num->int)2) =
        (int_neg:int->int)
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (int_sub:int->int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))) div
              (int_of_num:num->int)2
         else (int_add:int->int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
              ((int_mul:int->int->int)
               ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)) rem
                (int_of_num:num->int)2)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))) div
              (int_of_num:num->int)2) [25]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),4,7,8,16;
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (int_neg:int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (int_sub:int->int->int) ((int_of_num:num->int)2)
              ((divstep_d:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
         else (int_add:int->int->int) ((int_of_num:num->int)2)
              ((divstep_d:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))) =
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (int_sub:int->int->int) ((int_of_num:num->int)2)
              ((divstep_d:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
         else (int_add:int->int->int) ((int_of_num:num->int)2)
              ((divstep_d:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))) /\
        (imat_mul:int^2^2->int^2^2->int^2^2)
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (int_neg:int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (vector:(int^2)list->int^2^2)
              [(vector:(int)list->int^2)
               [(int_of_num:num->int)0; (int_of_num:num->int)2];
               (vector:(int)list->int^2)
               [(int_neg:int->int) ((int_of_num:num->int)1);
                (int_of_num:num->int)1]]
         else (vector:(int^2)list->int^2^2)
              [(vector:(int)list->int^2)
               [(int_of_num:num->int)2; (int_of_num:num->int)0];
               (vector:(int)list->int^2)
               [(int_neg:int->int)
                ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int))) rem
                (int_of_num:num->int)2; (int_of_num:num->int)1]])
        ((divstep_mat:num->int#int#int->int^2^2) (n:num)
        ((d:int),(f:int),(g:int))) =
        (imat_mul:int^2^2->int^2^2->int^2^2)
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (vector:(int^2)list->int^2^2)
              [(vector:(int)list->int^2)
               [(int_of_num:num->int)0; (int_of_num:num->int)2];
               (vector:(int)list->int^2)
               [(int_neg:int->int) ((int_of_num:num->int)1);
                (int_of_num:num->int)1]]
         else (vector:(int^2)list->int^2^2)
              [(vector:(int)list->int^2)
               [(int_of_num:num->int)2; (int_of_num:num->int)0];
               (vector:(int)list->int^2)
               [(divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)) rem
                (int_of_num:num->int)2; (int_of_num:num->int)1]])
        ((divstep_mat:num->int#int#int->int^2^2) (n:num)
        ((d:int),(f:int),(g:int))) /\
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (int_neg:int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (int_neg:int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
         else (int_neg:int->int)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))) =
        (int_neg:int->int)
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))
         else (divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))) /\
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (int_neg:int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (int_sub:int->int->int)
              ((int_neg:int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))))
              ((int_neg:int->int)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))) div
              (int_of_num:num->int)2
         else (int_add:int->int->int)
              ((int_neg:int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))))
              ((int_mul:int->int->int)
               ((int_neg:int->int)
                ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int))) rem
                (int_of_num:num->int)2)
              ((int_neg:int->int)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))))) div
              (int_of_num:num->int)2) =
        (int_neg:int->int)
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (int_sub:int->int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))) div
              (int_of_num:num->int)2
         else (int_add:int->int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
              ((int_mul:int->int->int)
               ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)) rem
                (int_of_num:num->int)2)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))) div
              (int_of_num:num->int)2) [26]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [INT_REM_2_NEG]),4,7,25;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [DIVSTEP_D; DIVSTEP_F; DIVSTEP_G; divstep_mat]),4,7,26;
      !(n:num).
          (divstep_d:num->int#int#int->int) (n:num)
          ((d:int),
           (int_neg:int->int) (f:int),
           (int_neg:int->int) (g:int)) =
          (divstep_d:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int)) /\
          (divstep_mat:num->int#int#int->int^2^2) (n:num)
          ((d:int),
           (int_neg:int->int) (f:int),
           (int_neg:int->int) (g:int)) =
          (divstep_mat:num->int#int#int->int^2^2) (n:num)
          ((d:int),(f:int),(g:int)) /\
          (divstep_f:num->int#int#int->int) (n:num)
          ((d:int),
           (int_neg:int->int) (f:int),
           (int_neg:int->int) (g:int)) =
          (int_neg:int->int)
          ((divstep_f:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int))) /\
          (divstep_g:num->int#int#int->int) (n:num)
          ((d:int),
           (int_neg:int->int) (f:int),
           (int_neg:int->int) (g:int)) =
          (int_neg:int->int)
          ((divstep_g:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int))) [27]
        by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),4,5,6;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,27;
    ~((f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1)
    ==> (!(n:num).
             ((f:int) rem (int_of_num:num->int)2 =
              (int_of_num:num->int)1
              ==> (divstep_d:num->int#int#int->int) (n:num)
                  ((d:int),
                   (int_neg:int->int) (f:int),
                   (int_neg:int->int) (g:int)) =
                  (divstep_d:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))) /\
             ((f:int) rem (int_of_num:num->int)2 =
              (int_of_num:num->int)1
              ==> (divstep_mat:num->int#int#int->int^2^2) (n:num)
                  ((d:int),
                   (int_neg:int->int) (f:int),
                   (int_neg:int->int) (g:int)) =
                  (divstep_mat:num->int#int#int->int^2^2) (n:num)
                  ((d:int),(f:int),(g:int))) /\
             ((f:int) rem (int_of_num:num->int)2 =
              (int_of_num:num->int)1
              ==> (divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),
                   (int_neg:int->int) (f:int),
                   (int_neg:int->int) (g:int)) =
                  (int_neg:int->int)
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))) /\
             ((f:int) rem (int_of_num:num->int)2 =
              (int_of_num:num->int)1
              ==> (divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),
                   (int_neg:int->int) (f:int),
                   (int_neg:int->int) (g:int)) =
                  (int_neg:int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))))) [28]
    proof
      assume ~((f:int) rem (int_of_num:num->int)2 =
               (int_of_num:num->int)1) [29];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),29;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "f rem &2 = &1")),3,28;
  !(n:num) (d:int) (f:int) (g:int).
      ((f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_d:num->int#int#int->int) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (divstep_d:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) /\
      ((f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_mat:num->int#int#int->int^2^2) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (divstep_mat:num->int#int#int->int^2^2) (n:num)
           ((d:int),(f:int),(g:int))) /\
      ((f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_f:num->int#int#int->int) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (int_neg:int->int)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) /\
      ((f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_g:num->int#int#int->int) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (int_neg:int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) [30]
    by MIZ3_HOL_BRANCHES [] 1 (REPLICATE_TAC 3 (then_ (GEN_REWRITE_TAC I [SWAP_FORALL_THM]) GEN_TAC)),2;
  (!(n:num) (d:int) (f:int) (g:int).
       (f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_d:num->int#int#int->int) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (divstep_d:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) /\
  (!(n:num) (d:int) (f:int) (g:int).
       (f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_mat:num->int#int#int->int^2^2) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (divstep_mat:num->int#int#int->int^2^2) (n:num)
           ((d:int),(f:int),(g:int))) /\
  (!(n:num) (d:int) (f:int) (g:int).
       (f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_f:num->int#int#int->int) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (int_neg:int->int)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) /\
  (!(n:num) (d:int) (f:int) (g:int).
       (f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_g:num->int#int#int->int) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (int_neg:int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) [31]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),30;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!n d f g.\n      f rem &2 = &1 ==> divstep_d n (d,--f,--g) = divstep_d n (d,f,g)) /\\\n   (!n d f g.\n      f rem &2 = &1 ==>  divstep_mat n (d,--f,--g) = divstep_mat n (d,f,g)) /\\\n   (!n d f g.\n      f rem &2 = &1 ==> divstep_f n (d,--f,--g) = --(divstep_f n (d,f,g))) /\\\n   (!n d f g.\n      f rem &2 = &1 ==> divstep_g n (d,--f,--g) = --(divstep_g n (d,f,g)))") (fun th -> ACCEPT_TAC (List.nth (CONJUNCTS th) 0))),31;
|miz});(Miz3_inline.theorem "@binding:Divstep/idivstep.ml:455:20:DIVSTEP_MAT_NEG:0" {miz|!(n:num) (d:int) (f:int) (g:int).
    (f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
    ==> (divstep_mat:num->int#int#int->int^2^2) (n:num)
        ((d:int),(int_neg:int->int) (f:int),(int_neg:int->int) (g:int)) =
        (divstep_mat:num->int#int#int->int^2^2) (n:num)
        ((d:int),(f:int),(g:int)) [1]
proof
  !(d:int) (f:int) (g:int) (n:num).
      ((f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_d:num->int#int#int->int) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (divstep_d:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) /\
      ((f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_mat:num->int#int#int->int^2^2) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (divstep_mat:num->int#int#int->int^2^2) (n:num)
           ((d:int),(f:int),(g:int))) /\
      ((f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_f:num->int#int#int->int) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (int_neg:int->int)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) /\
      ((f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_g:num->int#int#int->int) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (int_neg:int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) [2]
  proof
    let d f g be int;
    (f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
    ==> (!(n:num).
             ((f:int) rem (int_of_num:num->int)2 =
              (int_of_num:num->int)1
              ==> (divstep_d:num->int#int#int->int) (n:num)
                  ((d:int),
                   (int_neg:int->int) (f:int),
                   (int_neg:int->int) (g:int)) =
                  (divstep_d:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))) /\
             ((f:int) rem (int_of_num:num->int)2 =
              (int_of_num:num->int)1
              ==> (divstep_mat:num->int#int#int->int^2^2) (n:num)
                  ((d:int),
                   (int_neg:int->int) (f:int),
                   (int_neg:int->int) (g:int)) =
                  (divstep_mat:num->int#int#int->int^2^2) (n:num)
                  ((d:int),(f:int),(g:int))) /\
             ((f:int) rem (int_of_num:num->int)2 =
              (int_of_num:num->int)1
              ==> (divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),
                   (int_neg:int->int) (f:int),
                   (int_neg:int->int) (g:int)) =
                  (int_neg:int->int)
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))) /\
             ((f:int) rem (int_of_num:num->int)2 =
              (int_of_num:num->int)1
              ==> (divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),
                   (int_neg:int->int) (f:int),
                   (int_neg:int->int) (g:int)) =
                  (int_neg:int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))))) [3]
    proof
      assume (f:int) rem (int_of_num:num->int)2 =
             (int_of_num:num->int)1 [4];
      (divstep_d:num->int#int#int->int) 0
      ((d:int),(int_neg:int->int) (f:int),(int_neg:int->int) (g:int)) =
      (divstep_d:num->int#int#int->int) 0 ((d:int),(f:int),(g:int)) /\
      (divstep_mat:num->int#int#int->int^2^2) 0
      ((d:int),(int_neg:int->int) (f:int),(int_neg:int->int) (g:int)) =
      (divstep_mat:num->int#int#int->int^2^2) 0
      ((d:int),(f:int),(g:int)) /\
      (divstep_f:num->int#int#int->int) 0
      ((d:int),(int_neg:int->int) (f:int),(int_neg:int->int) (g:int)) =
      (int_neg:int->int)
      ((divstep_f:num->int#int#int->int) 0 ((d:int),(f:int),(g:int))) /\
      (divstep_g:num->int#int#int->int) 0
      ((d:int),(int_neg:int->int) (f:int),(int_neg:int->int) (g:int)) =
      (int_neg:int->int)
      ((divstep_g:num->int#int#int->int) 0 ((d:int),(f:int),(g:int))) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [DIVSTEP_D; DIVSTEP_F; DIVSTEP_G; divstep_mat]),4;
      !(n:num).
          (divstep_d:num->int#int#int->int) (n:num)
          ((d:int),
           (int_neg:int->int) (f:int),
           (int_neg:int->int) (g:int)) =
          (divstep_d:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int)) /\
          (divstep_mat:num->int#int#int->int^2^2) (n:num)
          ((d:int),
           (int_neg:int->int) (f:int),
           (int_neg:int->int) (g:int)) =
          (divstep_mat:num->int#int#int->int^2^2) (n:num)
          ((d:int),(f:int),(g:int)) /\
          (divstep_f:num->int#int#int->int) (n:num)
          ((d:int),
           (int_neg:int->int) (f:int),
           (int_neg:int->int) (g:int)) =
          (int_neg:int->int)
          ((divstep_f:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int))) /\
          (divstep_g:num->int#int#int->int) (n:num)
          ((d:int),
           (int_neg:int->int) (f:int),
           (int_neg:int->int) (g:int)) =
          (int_neg:int->int)
          ((divstep_g:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int)))
          ==> (divstep_d:num->int#int#int->int)
              ((SUC:num->num) (n:num))
              ((d:int),
               (int_neg:int->int) (f:int),
               (int_neg:int->int) (g:int)) =
              (divstep_d:num->int#int#int->int)
              ((SUC:num->num) (n:num))
              ((d:int),(f:int),(g:int)) /\
              (divstep_mat:num->int#int#int->int^2^2)
              ((SUC:num->num) (n:num))
              ((d:int),
               (int_neg:int->int) (f:int),
               (int_neg:int->int) (g:int)) =
              (divstep_mat:num->int#int#int->int^2^2)
              ((SUC:num->num) (n:num))
              ((d:int),(f:int),(g:int)) /\
              (divstep_f:num->int#int#int->int)
              ((SUC:num->num) (n:num))
              ((d:int),
               (int_neg:int->int) (f:int),
               (int_neg:int->int) (g:int)) =
              (int_neg:int->int)
              ((divstep_f:num->int#int#int->int)
               ((SUC:num->num) (n:num))
              ((d:int),(f:int),(g:int))) /\
              (divstep_g:num->int#int#int->int)
              ((SUC:num->num) (n:num))
              ((d:int),
               (int_neg:int->int) (f:int),
               (int_neg:int->int) (g:int)) =
              (int_neg:int->int)
              ((divstep_g:num->int#int#int->int)
               ((SUC:num->num) (n:num))
              ((d:int),(f:int),(g:int))) [6]
      proof
        let n be num;
        assume (divstep_d:num->int#int#int->int) (n:num)
               ((d:int),
                (int_neg:int->int) (f:int),
                (int_neg:int->int) (g:int)) =
               (divstep_d:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)) /\
               (divstep_mat:num->int#int#int->int^2^2) (n:num)
               ((d:int),
                (int_neg:int->int) (f:int),
                (int_neg:int->int) (g:int)) =
               (divstep_mat:num->int#int#int->int^2^2) (n:num)
               ((d:int),(f:int),(g:int)) /\
               (divstep_f:num->int#int#int->int) (n:num)
               ((d:int),
                (int_neg:int->int) (f:int),
                (int_neg:int->int) (g:int)) =
               (int_neg:int->int)
               ((divstep_f:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int))) /\
               (divstep_g:num->int#int#int->int) (n:num)
               ((d:int),
                (int_neg:int->int) (f:int),
                (int_neg:int->int) (g:int)) =
               (int_neg:int->int)
               ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int))) [7];
        (int_ge:int->int->bool)
        ((divstep_d:num->int#int#int->int) (n:num)
        ((d:int),(f:int),(g:int)))
        ((int_of_num:num->int)0) /\
        (divstep_g:num->int#int#int->int) (n:num)
        ((d:int),(f:int),(g:int)) rem
        (int_of_num:num->int)2 =
        (int_of_num:num->int)1
        ==> (int_neg:int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))) =
            (int_neg:int->int)
            (if (T:bool)
             then (divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))
             else (divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))) /\
            (if (T:bool)
             then (int_sub:int->int->int)
                  ((int_neg:int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))))
                  ((int_neg:int->int)
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))) div
                  (int_of_num:num->int)2
             else (int_add:int->int->int)
                  ((int_neg:int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))))
                  ((int_mul:int->int->int)
                   ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)) rem
                    (int_of_num:num->int)2)
                  ((int_neg:int->int)
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))))) div
                  (int_of_num:num->int)2) =
            (int_neg:int->int)
            (if (T:bool)
             then (int_sub:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))) div
                  (int_of_num:num->int)2
             else (int_add:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))
                  ((int_mul:int->int->int)
                   ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)) rem
                    (int_of_num:num->int)2)
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))) div
                  (int_of_num:num->int)2) [8]
        proof
          assume (int_ge:int->int->bool)
                 ((divstep_d:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_of_num:num->int)0) /\
                 (divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)) rem
                 (int_of_num:num->int)2 =
                 (int_of_num:num->int)1 [9];
          (if ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)) rem
               (int_of_num:num->int)2 =
               (int_of_num:num->int)0) =
              (divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)) rem
              (int_of_num:num->int)2 =
              (int_of_num:num->int)0
           then (int_neg:int->int)
                ((int_sub:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) div
                 (int_of_num:num->int)2)
           else (int_sub:int->int->int)
                ((int_neg:int->int)
                ((int_sub:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) div
                 (int_of_num:num->int)2))
                ((int_sgn:int->int) ((int_of_num:num->int)2))) =
          (int_neg:int->int)
          ((int_sub:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) div
           (int_of_num:num->int)2) [10]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [INT_REM_REM; DIVSTEP_F_ODD]),4,7,9;
          (if (int_divides:int->int->bool) ((int_of_num:num->int)2)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))) =
              (int_divides:int->int->bool) ((int_of_num:num->int)2)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
           then (int_neg:int->int)
                ((int_sub:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) div
                 (int_of_num:num->int)2)
           else (int_sub:int->int->int)
                ((int_neg:int->int)
                ((int_sub:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) div
                 (int_of_num:num->int)2))
                ((int_sgn:int->int) ((int_of_num:num->int)2))) =
          (int_neg:int->int)
          ((int_sub:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) div
           (int_of_num:num->int)2) [11]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM (CONJUNCT1 INT_REM_2_DIVIDES)]),4,7,9,10;
          (if (int_divides:int->int->bool) ((int_of_num:num->int)2)
              ((int_sub:int->int->int)
               ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))))
           then (int_neg:int->int)
                ((int_sub:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) div
                 (int_of_num:num->int)2)
           else (int_sub:int->int->int)
                ((int_neg:int->int)
                ((int_sub:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) div
                 (int_of_num:num->int)2))
                ((int_sgn:int->int) ((int_of_num:num->int)2))) =
          (int_neg:int->int)
          ((int_sub:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) div
           (int_of_num:num->int)2) [12]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INT_2_DIVIDES_ADD; INT_2_DIVIDES_SUB; INT_2_DIVIDES_MUL]),4,7,9,11;
          (if (int_sub:int->int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))) rem
              (int_of_num:num->int)2 =
              (int_of_num:num->int)0
           then (int_neg:int->int)
                ((int_sub:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) div
                 (int_of_num:num->int)2)
           else (int_sub:int->int->int)
                ((int_neg:int->int)
                ((int_sub:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) div
                 (int_of_num:num->int)2))
                ((int_sgn:int->int) ((int_of_num:num->int)2))) =
          (int_neg:int->int)
          ((int_sub:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) div
           (int_of_num:num->int)2) [13]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INT_REM_2_DIVIDES]),4,7,9,12;
          (int_neg:int->int)
          ((int_sub:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
          ((divstep_f:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int)))) div
          (int_of_num:num->int)2 =
          (int_neg:int->int)
          ((int_sub:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) div
           (int_of_num:num->int)2) [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [INT_DIV_LNEG]),4,7,9,13;
          (int_sub:int->int->int)
          ((int_neg:int->int)
          ((divstep_g:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int))))
          ((int_neg:int->int)
          ((divstep_f:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int)))) div
          (int_of_num:num->int)2 =
          (int_neg:int->int)
          ((int_sub:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) div
           (int_of_num:num->int)2) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INT_ARITH (parse_term "--x - --y:int = --(x - y)")]),4,7,9,14;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,7,9,15;
        ~((int_ge:int->int->bool)
          ((divstep_d:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int)))
          ((int_of_num:num->int)0) /\
          (divstep_g:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int)) rem
          (int_of_num:num->int)2 =
          (int_of_num:num->int)1)
        ==> (int_neg:int->int)
            ((divstep_f:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))) =
            (int_neg:int->int)
            (if (F:bool)
             then (divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))
             else (divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))) /\
            (if (F:bool)
             then (int_sub:int->int->int)
                  ((int_neg:int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))))
                  ((int_neg:int->int)
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))) div
                  (int_of_num:num->int)2
             else (int_add:int->int->int)
                  ((int_neg:int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))))
                  ((int_mul:int->int->int)
                   ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)) rem
                    (int_of_num:num->int)2)
                  ((int_neg:int->int)
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))))) div
                  (int_of_num:num->int)2) =
            (int_neg:int->int)
            (if (F:bool)
             then (int_sub:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))) div
                  (int_of_num:num->int)2
             else (int_add:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))
                  ((int_mul:int->int->int)
                   ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)) rem
                    (int_of_num:num->int)2)
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))) div
                  (int_of_num:num->int)2) [16]
        proof
          assume ~((int_ge:int->int->bool)
                   ((divstep_d:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)))
                   ((int_of_num:num->int)0) /\
                   (divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2 =
                   (int_of_num:num->int)1) [17];
          (if ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)) rem
               (int_of_num:num->int)2 =
               (int_of_num:num->int)0) =
              ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)) rem
               (int_of_num:num->int)2 =
               (int_of_num:num->int)0 \/
               (int_of_num:num->int)1 = (int_of_num:num->int)0)
           then (int_neg:int->int)
                ((int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2)
           else (int_sub:int->int->int)
                ((int_neg:int->int)
                ((int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2))
                ((int_sgn:int->int) ((int_of_num:num->int)2))) =
          (int_neg:int->int)
          ((int_add:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((int_mul:int->int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)) rem
             (int_of_num:num->int)2)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) div
           (int_of_num:num->int)2) [18]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC INT_REDUCE_CONV),4,7,17;
          (if ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)) rem
               (int_of_num:num->int)2 =
               (int_of_num:num->int)0) =
              ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)) rem
               (int_of_num:num->int)2 rem
               (int_of_num:num->int)2 =
               (int_of_num:num->int)0 \/
               (divstep_f:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)) rem
               (int_of_num:num->int)2 =
               (int_of_num:num->int)0)
           then (int_neg:int->int)
                ((int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2)
           else (int_sub:int->int->int)
                ((int_neg:int->int)
                ((int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2))
                ((int_sgn:int->int) ((int_of_num:num->int)2))) =
          (int_neg:int->int)
          ((int_add:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((int_mul:int->int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)) rem
             (int_of_num:num->int)2)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) div
           (int_of_num:num->int)2) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [INT_REM_REM; DIVSTEP_F_ODD]),4,7,17,18;
          (if (int_divides:int->int->bool) ((int_of_num:num->int)2)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))) =
              ((int_divides:int->int->bool) ((int_of_num:num->int)2)
               ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)) rem
                (int_of_num:num->int)2) \/
               (int_divides:int->int->bool) ((int_of_num:num->int)2)
               ((divstep_f:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int))))
           then (int_neg:int->int)
                ((int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2)
           else (int_sub:int->int->int)
                ((int_neg:int->int)
                ((int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2))
                ((int_sgn:int->int) ((int_of_num:num->int)2))) =
          (int_neg:int->int)
          ((int_add:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((int_mul:int->int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)) rem
             (int_of_num:num->int)2)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) div
           (int_of_num:num->int)2) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM (CONJUNCT1 INT_REM_2_DIVIDES)]),4,7,17,19;
          (if (int_divides:int->int->bool) ((int_of_num:num->int)2)
              ((int_add:int->int->int)
               ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))
              ((int_mul:int->int->int)
               ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)) rem
                (int_of_num:num->int)2)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))))
           then (int_neg:int->int)
                ((int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2)
           else (int_sub:int->int->int)
                ((int_neg:int->int)
                ((int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2))
                ((int_sgn:int->int) ((int_of_num:num->int)2))) =
          (int_neg:int->int)
          ((int_add:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((int_mul:int->int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)) rem
             (int_of_num:num->int)2)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) div
           (int_of_num:num->int)2) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INT_2_DIVIDES_ADD; INT_2_DIVIDES_SUB; INT_2_DIVIDES_MUL]),4,7,17,20;
          (if (int_add:int->int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
              ((int_mul:int->int->int)
               ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)) rem
                (int_of_num:num->int)2)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))) rem
              (int_of_num:num->int)2 =
              (int_of_num:num->int)0
           then (int_neg:int->int)
                ((int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2)
           else (int_sub:int->int->int)
                ((int_neg:int->int)
                ((int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2))
                ((int_sgn:int->int) ((int_of_num:num->int)2))) =
          (int_neg:int->int)
          ((int_add:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((int_mul:int->int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)) rem
             (int_of_num:num->int)2)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) div
           (int_of_num:num->int)2) [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INT_REM_2_DIVIDES]),4,7,17,21;
          (int_neg:int->int)
          ((int_add:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
          ((int_mul:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2)
          ((divstep_f:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int))))) div
          (int_of_num:num->int)2 =
          (int_neg:int->int)
          ((int_add:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((int_mul:int->int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)) rem
             (int_of_num:num->int)2)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) div
           (int_of_num:num->int)2) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [INT_DIV_LNEG]),4,7,17,22;
          (int_add:int->int->int)
          ((int_neg:int->int)
          ((divstep_g:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int))))
          ((int_mul:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2)
          ((int_neg:int->int)
          ((divstep_f:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int))))) div
          (int_of_num:num->int)2 =
          (int_neg:int->int)
          ((int_add:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((int_mul:int->int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)) rem
             (int_of_num:num->int)2)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) div
           (int_of_num:num->int)2) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INT_ARITH (parse_term "--x + y * --z:int = --(x + y * z)")]),4,7,17,23;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,7,17,24;
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (int_neg:int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
         else (int_neg:int->int)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))) =
        (int_neg:int->int)
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))
         else (divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))) /\
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (int_sub:int->int->int)
              ((int_neg:int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))))
              ((int_neg:int->int)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))) div
              (int_of_num:num->int)2
         else (int_add:int->int->int)
              ((int_neg:int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))))
              ((int_mul:int->int->int)
               ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)) rem
                (int_of_num:num->int)2)
              ((int_neg:int->int)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))))) div
              (int_of_num:num->int)2) =
        (int_neg:int->int)
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (int_sub:int->int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))) div
              (int_of_num:num->int)2
         else (int_add:int->int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
              ((int_mul:int->int->int)
               ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)) rem
                (int_of_num:num->int)2)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))) div
              (int_of_num:num->int)2) [25]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),4,7,8,16;
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (int_neg:int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (int_sub:int->int->int) ((int_of_num:num->int)2)
              ((divstep_d:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
         else (int_add:int->int->int) ((int_of_num:num->int)2)
              ((divstep_d:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))) =
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (int_sub:int->int->int) ((int_of_num:num->int)2)
              ((divstep_d:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
         else (int_add:int->int->int) ((int_of_num:num->int)2)
              ((divstep_d:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))) /\
        (imat_mul:int^2^2->int^2^2->int^2^2)
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (int_neg:int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (vector:(int^2)list->int^2^2)
              [(vector:(int)list->int^2)
               [(int_of_num:num->int)0; (int_of_num:num->int)2];
               (vector:(int)list->int^2)
               [(int_neg:int->int) ((int_of_num:num->int)1);
                (int_of_num:num->int)1]]
         else (vector:(int^2)list->int^2^2)
              [(vector:(int)list->int^2)
               [(int_of_num:num->int)2; (int_of_num:num->int)0];
               (vector:(int)list->int^2)
               [(int_neg:int->int)
                ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int))) rem
                (int_of_num:num->int)2; (int_of_num:num->int)1]])
        ((divstep_mat:num->int#int#int->int^2^2) (n:num)
        ((d:int),(f:int),(g:int))) =
        (imat_mul:int^2^2->int^2^2->int^2^2)
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (vector:(int^2)list->int^2^2)
              [(vector:(int)list->int^2)
               [(int_of_num:num->int)0; (int_of_num:num->int)2];
               (vector:(int)list->int^2)
               [(int_neg:int->int) ((int_of_num:num->int)1);
                (int_of_num:num->int)1]]
         else (vector:(int^2)list->int^2^2)
              [(vector:(int)list->int^2)
               [(int_of_num:num->int)2; (int_of_num:num->int)0];
               (vector:(int)list->int^2)
               [(divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)) rem
                (int_of_num:num->int)2; (int_of_num:num->int)1]])
        ((divstep_mat:num->int#int#int->int^2^2) (n:num)
        ((d:int),(f:int),(g:int))) /\
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (int_neg:int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (int_neg:int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
         else (int_neg:int->int)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))) =
        (int_neg:int->int)
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))
         else (divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))) /\
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (int_neg:int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (int_sub:int->int->int)
              ((int_neg:int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))))
              ((int_neg:int->int)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))) div
              (int_of_num:num->int)2
         else (int_add:int->int->int)
              ((int_neg:int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))))
              ((int_mul:int->int->int)
               ((int_neg:int->int)
                ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int))) rem
                (int_of_num:num->int)2)
              ((int_neg:int->int)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))))) div
              (int_of_num:num->int)2) =
        (int_neg:int->int)
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (int_sub:int->int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))) div
              (int_of_num:num->int)2
         else (int_add:int->int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
              ((int_mul:int->int->int)
               ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)) rem
                (int_of_num:num->int)2)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))) div
              (int_of_num:num->int)2) [26]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [INT_REM_2_NEG]),4,7,25;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [DIVSTEP_D; DIVSTEP_F; DIVSTEP_G; divstep_mat]),4,7,26;
      !(n:num).
          (divstep_d:num->int#int#int->int) (n:num)
          ((d:int),
           (int_neg:int->int) (f:int),
           (int_neg:int->int) (g:int)) =
          (divstep_d:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int)) /\
          (divstep_mat:num->int#int#int->int^2^2) (n:num)
          ((d:int),
           (int_neg:int->int) (f:int),
           (int_neg:int->int) (g:int)) =
          (divstep_mat:num->int#int#int->int^2^2) (n:num)
          ((d:int),(f:int),(g:int)) /\
          (divstep_f:num->int#int#int->int) (n:num)
          ((d:int),
           (int_neg:int->int) (f:int),
           (int_neg:int->int) (g:int)) =
          (int_neg:int->int)
          ((divstep_f:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int))) /\
          (divstep_g:num->int#int#int->int) (n:num)
          ((d:int),
           (int_neg:int->int) (f:int),
           (int_neg:int->int) (g:int)) =
          (int_neg:int->int)
          ((divstep_g:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int))) [27]
        by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),4,5,6;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,27;
    ~((f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1)
    ==> (!(n:num).
             ((f:int) rem (int_of_num:num->int)2 =
              (int_of_num:num->int)1
              ==> (divstep_d:num->int#int#int->int) (n:num)
                  ((d:int),
                   (int_neg:int->int) (f:int),
                   (int_neg:int->int) (g:int)) =
                  (divstep_d:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))) /\
             ((f:int) rem (int_of_num:num->int)2 =
              (int_of_num:num->int)1
              ==> (divstep_mat:num->int#int#int->int^2^2) (n:num)
                  ((d:int),
                   (int_neg:int->int) (f:int),
                   (int_neg:int->int) (g:int)) =
                  (divstep_mat:num->int#int#int->int^2^2) (n:num)
                  ((d:int),(f:int),(g:int))) /\
             ((f:int) rem (int_of_num:num->int)2 =
              (int_of_num:num->int)1
              ==> (divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),
                   (int_neg:int->int) (f:int),
                   (int_neg:int->int) (g:int)) =
                  (int_neg:int->int)
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))) /\
             ((f:int) rem (int_of_num:num->int)2 =
              (int_of_num:num->int)1
              ==> (divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),
                   (int_neg:int->int) (f:int),
                   (int_neg:int->int) (g:int)) =
                  (int_neg:int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))))) [28]
    proof
      assume ~((f:int) rem (int_of_num:num->int)2 =
               (int_of_num:num->int)1) [29];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),29;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "f rem &2 = &1")),3,28;
  !(n:num) (d:int) (f:int) (g:int).
      ((f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_d:num->int#int#int->int) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (divstep_d:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) /\
      ((f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_mat:num->int#int#int->int^2^2) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (divstep_mat:num->int#int#int->int^2^2) (n:num)
           ((d:int),(f:int),(g:int))) /\
      ((f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_f:num->int#int#int->int) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (int_neg:int->int)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) /\
      ((f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_g:num->int#int#int->int) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (int_neg:int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) [30]
    by MIZ3_HOL_BRANCHES [] 1 (REPLICATE_TAC 3 (then_ (GEN_REWRITE_TAC I [SWAP_FORALL_THM]) GEN_TAC)),2;
  (!(n:num) (d:int) (f:int) (g:int).
       (f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_d:num->int#int#int->int) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (divstep_d:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) /\
  (!(n:num) (d:int) (f:int) (g:int).
       (f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_mat:num->int#int#int->int^2^2) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (divstep_mat:num->int#int#int->int^2^2) (n:num)
           ((d:int),(f:int),(g:int))) /\
  (!(n:num) (d:int) (f:int) (g:int).
       (f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_f:num->int#int#int->int) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (int_neg:int->int)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) /\
  (!(n:num) (d:int) (f:int) (g:int).
       (f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_g:num->int#int#int->int) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (int_neg:int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) [31]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),30;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!n d f g.\n      f rem &2 = &1 ==> divstep_d n (d,--f,--g) = divstep_d n (d,f,g)) /\\\n   (!n d f g.\n      f rem &2 = &1 ==>  divstep_mat n (d,--f,--g) = divstep_mat n (d,f,g)) /\\\n   (!n d f g.\n      f rem &2 = &1 ==> divstep_f n (d,--f,--g) = --(divstep_f n (d,f,g))) /\\\n   (!n d f g.\n      f rem &2 = &1 ==> divstep_g n (d,--f,--g) = --(divstep_g n (d,f,g)))") (fun th -> ACCEPT_TAC (List.nth (CONJUNCTS th) 1))),31;
|miz});(Miz3_inline.theorem "@binding:Divstep/idivstep.ml:455:37:DIVSTEP_F_NEG:0" {miz|!(n:num) (d:int) (f:int) (g:int).
    (f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
    ==> (divstep_f:num->int#int#int->int) (n:num)
        ((d:int),(int_neg:int->int) (f:int),(int_neg:int->int) (g:int)) =
        (int_neg:int->int)
        ((divstep_f:num->int#int#int->int) (n:num)
        ((d:int),(f:int),(g:int))) [1]
proof
  !(d:int) (f:int) (g:int) (n:num).
      ((f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_d:num->int#int#int->int) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (divstep_d:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) /\
      ((f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_mat:num->int#int#int->int^2^2) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (divstep_mat:num->int#int#int->int^2^2) (n:num)
           ((d:int),(f:int),(g:int))) /\
      ((f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_f:num->int#int#int->int) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (int_neg:int->int)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) /\
      ((f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_g:num->int#int#int->int) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (int_neg:int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) [2]
  proof
    let d f g be int;
    (f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
    ==> (!(n:num).
             ((f:int) rem (int_of_num:num->int)2 =
              (int_of_num:num->int)1
              ==> (divstep_d:num->int#int#int->int) (n:num)
                  ((d:int),
                   (int_neg:int->int) (f:int),
                   (int_neg:int->int) (g:int)) =
                  (divstep_d:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))) /\
             ((f:int) rem (int_of_num:num->int)2 =
              (int_of_num:num->int)1
              ==> (divstep_mat:num->int#int#int->int^2^2) (n:num)
                  ((d:int),
                   (int_neg:int->int) (f:int),
                   (int_neg:int->int) (g:int)) =
                  (divstep_mat:num->int#int#int->int^2^2) (n:num)
                  ((d:int),(f:int),(g:int))) /\
             ((f:int) rem (int_of_num:num->int)2 =
              (int_of_num:num->int)1
              ==> (divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),
                   (int_neg:int->int) (f:int),
                   (int_neg:int->int) (g:int)) =
                  (int_neg:int->int)
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))) /\
             ((f:int) rem (int_of_num:num->int)2 =
              (int_of_num:num->int)1
              ==> (divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),
                   (int_neg:int->int) (f:int),
                   (int_neg:int->int) (g:int)) =
                  (int_neg:int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))))) [3]
    proof
      assume (f:int) rem (int_of_num:num->int)2 =
             (int_of_num:num->int)1 [4];
      (divstep_d:num->int#int#int->int) 0
      ((d:int),(int_neg:int->int) (f:int),(int_neg:int->int) (g:int)) =
      (divstep_d:num->int#int#int->int) 0 ((d:int),(f:int),(g:int)) /\
      (divstep_mat:num->int#int#int->int^2^2) 0
      ((d:int),(int_neg:int->int) (f:int),(int_neg:int->int) (g:int)) =
      (divstep_mat:num->int#int#int->int^2^2) 0
      ((d:int),(f:int),(g:int)) /\
      (divstep_f:num->int#int#int->int) 0
      ((d:int),(int_neg:int->int) (f:int),(int_neg:int->int) (g:int)) =
      (int_neg:int->int)
      ((divstep_f:num->int#int#int->int) 0 ((d:int),(f:int),(g:int))) /\
      (divstep_g:num->int#int#int->int) 0
      ((d:int),(int_neg:int->int) (f:int),(int_neg:int->int) (g:int)) =
      (int_neg:int->int)
      ((divstep_g:num->int#int#int->int) 0 ((d:int),(f:int),(g:int))) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [DIVSTEP_D; DIVSTEP_F; DIVSTEP_G; divstep_mat]),4;
      !(n:num).
          (divstep_d:num->int#int#int->int) (n:num)
          ((d:int),
           (int_neg:int->int) (f:int),
           (int_neg:int->int) (g:int)) =
          (divstep_d:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int)) /\
          (divstep_mat:num->int#int#int->int^2^2) (n:num)
          ((d:int),
           (int_neg:int->int) (f:int),
           (int_neg:int->int) (g:int)) =
          (divstep_mat:num->int#int#int->int^2^2) (n:num)
          ((d:int),(f:int),(g:int)) /\
          (divstep_f:num->int#int#int->int) (n:num)
          ((d:int),
           (int_neg:int->int) (f:int),
           (int_neg:int->int) (g:int)) =
          (int_neg:int->int)
          ((divstep_f:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int))) /\
          (divstep_g:num->int#int#int->int) (n:num)
          ((d:int),
           (int_neg:int->int) (f:int),
           (int_neg:int->int) (g:int)) =
          (int_neg:int->int)
          ((divstep_g:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int)))
          ==> (divstep_d:num->int#int#int->int)
              ((SUC:num->num) (n:num))
              ((d:int),
               (int_neg:int->int) (f:int),
               (int_neg:int->int) (g:int)) =
              (divstep_d:num->int#int#int->int)
              ((SUC:num->num) (n:num))
              ((d:int),(f:int),(g:int)) /\
              (divstep_mat:num->int#int#int->int^2^2)
              ((SUC:num->num) (n:num))
              ((d:int),
               (int_neg:int->int) (f:int),
               (int_neg:int->int) (g:int)) =
              (divstep_mat:num->int#int#int->int^2^2)
              ((SUC:num->num) (n:num))
              ((d:int),(f:int),(g:int)) /\
              (divstep_f:num->int#int#int->int)
              ((SUC:num->num) (n:num))
              ((d:int),
               (int_neg:int->int) (f:int),
               (int_neg:int->int) (g:int)) =
              (int_neg:int->int)
              ((divstep_f:num->int#int#int->int)
               ((SUC:num->num) (n:num))
              ((d:int),(f:int),(g:int))) /\
              (divstep_g:num->int#int#int->int)
              ((SUC:num->num) (n:num))
              ((d:int),
               (int_neg:int->int) (f:int),
               (int_neg:int->int) (g:int)) =
              (int_neg:int->int)
              ((divstep_g:num->int#int#int->int)
               ((SUC:num->num) (n:num))
              ((d:int),(f:int),(g:int))) [6]
      proof
        let n be num;
        assume (divstep_d:num->int#int#int->int) (n:num)
               ((d:int),
                (int_neg:int->int) (f:int),
                (int_neg:int->int) (g:int)) =
               (divstep_d:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)) /\
               (divstep_mat:num->int#int#int->int^2^2) (n:num)
               ((d:int),
                (int_neg:int->int) (f:int),
                (int_neg:int->int) (g:int)) =
               (divstep_mat:num->int#int#int->int^2^2) (n:num)
               ((d:int),(f:int),(g:int)) /\
               (divstep_f:num->int#int#int->int) (n:num)
               ((d:int),
                (int_neg:int->int) (f:int),
                (int_neg:int->int) (g:int)) =
               (int_neg:int->int)
               ((divstep_f:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int))) /\
               (divstep_g:num->int#int#int->int) (n:num)
               ((d:int),
                (int_neg:int->int) (f:int),
                (int_neg:int->int) (g:int)) =
               (int_neg:int->int)
               ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int))) [7];
        (int_ge:int->int->bool)
        ((divstep_d:num->int#int#int->int) (n:num)
        ((d:int),(f:int),(g:int)))
        ((int_of_num:num->int)0) /\
        (divstep_g:num->int#int#int->int) (n:num)
        ((d:int),(f:int),(g:int)) rem
        (int_of_num:num->int)2 =
        (int_of_num:num->int)1
        ==> (int_neg:int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))) =
            (int_neg:int->int)
            (if (T:bool)
             then (divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))
             else (divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))) /\
            (if (T:bool)
             then (int_sub:int->int->int)
                  ((int_neg:int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))))
                  ((int_neg:int->int)
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))) div
                  (int_of_num:num->int)2
             else (int_add:int->int->int)
                  ((int_neg:int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))))
                  ((int_mul:int->int->int)
                   ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)) rem
                    (int_of_num:num->int)2)
                  ((int_neg:int->int)
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))))) div
                  (int_of_num:num->int)2) =
            (int_neg:int->int)
            (if (T:bool)
             then (int_sub:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))) div
                  (int_of_num:num->int)2
             else (int_add:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))
                  ((int_mul:int->int->int)
                   ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)) rem
                    (int_of_num:num->int)2)
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))) div
                  (int_of_num:num->int)2) [8]
        proof
          assume (int_ge:int->int->bool)
                 ((divstep_d:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_of_num:num->int)0) /\
                 (divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)) rem
                 (int_of_num:num->int)2 =
                 (int_of_num:num->int)1 [9];
          (if ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)) rem
               (int_of_num:num->int)2 =
               (int_of_num:num->int)0) =
              (divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)) rem
              (int_of_num:num->int)2 =
              (int_of_num:num->int)0
           then (int_neg:int->int)
                ((int_sub:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) div
                 (int_of_num:num->int)2)
           else (int_sub:int->int->int)
                ((int_neg:int->int)
                ((int_sub:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) div
                 (int_of_num:num->int)2))
                ((int_sgn:int->int) ((int_of_num:num->int)2))) =
          (int_neg:int->int)
          ((int_sub:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) div
           (int_of_num:num->int)2) [10]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [INT_REM_REM; DIVSTEP_F_ODD]),4,7,9;
          (if (int_divides:int->int->bool) ((int_of_num:num->int)2)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))) =
              (int_divides:int->int->bool) ((int_of_num:num->int)2)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
           then (int_neg:int->int)
                ((int_sub:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) div
                 (int_of_num:num->int)2)
           else (int_sub:int->int->int)
                ((int_neg:int->int)
                ((int_sub:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) div
                 (int_of_num:num->int)2))
                ((int_sgn:int->int) ((int_of_num:num->int)2))) =
          (int_neg:int->int)
          ((int_sub:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) div
           (int_of_num:num->int)2) [11]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM (CONJUNCT1 INT_REM_2_DIVIDES)]),4,7,9,10;
          (if (int_divides:int->int->bool) ((int_of_num:num->int)2)
              ((int_sub:int->int->int)
               ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))))
           then (int_neg:int->int)
                ((int_sub:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) div
                 (int_of_num:num->int)2)
           else (int_sub:int->int->int)
                ((int_neg:int->int)
                ((int_sub:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) div
                 (int_of_num:num->int)2))
                ((int_sgn:int->int) ((int_of_num:num->int)2))) =
          (int_neg:int->int)
          ((int_sub:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) div
           (int_of_num:num->int)2) [12]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INT_2_DIVIDES_ADD; INT_2_DIVIDES_SUB; INT_2_DIVIDES_MUL]),4,7,9,11;
          (if (int_sub:int->int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))) rem
              (int_of_num:num->int)2 =
              (int_of_num:num->int)0
           then (int_neg:int->int)
                ((int_sub:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) div
                 (int_of_num:num->int)2)
           else (int_sub:int->int->int)
                ((int_neg:int->int)
                ((int_sub:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) div
                 (int_of_num:num->int)2))
                ((int_sgn:int->int) ((int_of_num:num->int)2))) =
          (int_neg:int->int)
          ((int_sub:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) div
           (int_of_num:num->int)2) [13]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INT_REM_2_DIVIDES]),4,7,9,12;
          (int_neg:int->int)
          ((int_sub:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
          ((divstep_f:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int)))) div
          (int_of_num:num->int)2 =
          (int_neg:int->int)
          ((int_sub:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) div
           (int_of_num:num->int)2) [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [INT_DIV_LNEG]),4,7,9,13;
          (int_sub:int->int->int)
          ((int_neg:int->int)
          ((divstep_g:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int))))
          ((int_neg:int->int)
          ((divstep_f:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int)))) div
          (int_of_num:num->int)2 =
          (int_neg:int->int)
          ((int_sub:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) div
           (int_of_num:num->int)2) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INT_ARITH (parse_term "--x - --y:int = --(x - y)")]),4,7,9,14;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,7,9,15;
        ~((int_ge:int->int->bool)
          ((divstep_d:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int)))
          ((int_of_num:num->int)0) /\
          (divstep_g:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int)) rem
          (int_of_num:num->int)2 =
          (int_of_num:num->int)1)
        ==> (int_neg:int->int)
            ((divstep_f:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))) =
            (int_neg:int->int)
            (if (F:bool)
             then (divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))
             else (divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))) /\
            (if (F:bool)
             then (int_sub:int->int->int)
                  ((int_neg:int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))))
                  ((int_neg:int->int)
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))) div
                  (int_of_num:num->int)2
             else (int_add:int->int->int)
                  ((int_neg:int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))))
                  ((int_mul:int->int->int)
                   ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)) rem
                    (int_of_num:num->int)2)
                  ((int_neg:int->int)
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))))) div
                  (int_of_num:num->int)2) =
            (int_neg:int->int)
            (if (F:bool)
             then (int_sub:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))) div
                  (int_of_num:num->int)2
             else (int_add:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))
                  ((int_mul:int->int->int)
                   ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)) rem
                    (int_of_num:num->int)2)
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))) div
                  (int_of_num:num->int)2) [16]
        proof
          assume ~((int_ge:int->int->bool)
                   ((divstep_d:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)))
                   ((int_of_num:num->int)0) /\
                   (divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2 =
                   (int_of_num:num->int)1) [17];
          (if ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)) rem
               (int_of_num:num->int)2 =
               (int_of_num:num->int)0) =
              ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)) rem
               (int_of_num:num->int)2 =
               (int_of_num:num->int)0 \/
               (int_of_num:num->int)1 = (int_of_num:num->int)0)
           then (int_neg:int->int)
                ((int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2)
           else (int_sub:int->int->int)
                ((int_neg:int->int)
                ((int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2))
                ((int_sgn:int->int) ((int_of_num:num->int)2))) =
          (int_neg:int->int)
          ((int_add:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((int_mul:int->int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)) rem
             (int_of_num:num->int)2)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) div
           (int_of_num:num->int)2) [18]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC INT_REDUCE_CONV),4,7,17;
          (if ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)) rem
               (int_of_num:num->int)2 =
               (int_of_num:num->int)0) =
              ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)) rem
               (int_of_num:num->int)2 rem
               (int_of_num:num->int)2 =
               (int_of_num:num->int)0 \/
               (divstep_f:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)) rem
               (int_of_num:num->int)2 =
               (int_of_num:num->int)0)
           then (int_neg:int->int)
                ((int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2)
           else (int_sub:int->int->int)
                ((int_neg:int->int)
                ((int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2))
                ((int_sgn:int->int) ((int_of_num:num->int)2))) =
          (int_neg:int->int)
          ((int_add:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((int_mul:int->int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)) rem
             (int_of_num:num->int)2)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) div
           (int_of_num:num->int)2) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [INT_REM_REM; DIVSTEP_F_ODD]),4,7,17,18;
          (if (int_divides:int->int->bool) ((int_of_num:num->int)2)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))) =
              ((int_divides:int->int->bool) ((int_of_num:num->int)2)
               ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)) rem
                (int_of_num:num->int)2) \/
               (int_divides:int->int->bool) ((int_of_num:num->int)2)
               ((divstep_f:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int))))
           then (int_neg:int->int)
                ((int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2)
           else (int_sub:int->int->int)
                ((int_neg:int->int)
                ((int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2))
                ((int_sgn:int->int) ((int_of_num:num->int)2))) =
          (int_neg:int->int)
          ((int_add:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((int_mul:int->int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)) rem
             (int_of_num:num->int)2)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) div
           (int_of_num:num->int)2) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM (CONJUNCT1 INT_REM_2_DIVIDES)]),4,7,17,19;
          (if (int_divides:int->int->bool) ((int_of_num:num->int)2)
              ((int_add:int->int->int)
               ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))
              ((int_mul:int->int->int)
               ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)) rem
                (int_of_num:num->int)2)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))))
           then (int_neg:int->int)
                ((int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2)
           else (int_sub:int->int->int)
                ((int_neg:int->int)
                ((int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2))
                ((int_sgn:int->int) ((int_of_num:num->int)2))) =
          (int_neg:int->int)
          ((int_add:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((int_mul:int->int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)) rem
             (int_of_num:num->int)2)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) div
           (int_of_num:num->int)2) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INT_2_DIVIDES_ADD; INT_2_DIVIDES_SUB; INT_2_DIVIDES_MUL]),4,7,17,20;
          (if (int_add:int->int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
              ((int_mul:int->int->int)
               ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)) rem
                (int_of_num:num->int)2)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))) rem
              (int_of_num:num->int)2 =
              (int_of_num:num->int)0
           then (int_neg:int->int)
                ((int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2)
           else (int_sub:int->int->int)
                ((int_neg:int->int)
                ((int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2))
                ((int_sgn:int->int) ((int_of_num:num->int)2))) =
          (int_neg:int->int)
          ((int_add:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((int_mul:int->int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)) rem
             (int_of_num:num->int)2)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) div
           (int_of_num:num->int)2) [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INT_REM_2_DIVIDES]),4,7,17,21;
          (int_neg:int->int)
          ((int_add:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
          ((int_mul:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2)
          ((divstep_f:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int))))) div
          (int_of_num:num->int)2 =
          (int_neg:int->int)
          ((int_add:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((int_mul:int->int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)) rem
             (int_of_num:num->int)2)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) div
           (int_of_num:num->int)2) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [INT_DIV_LNEG]),4,7,17,22;
          (int_add:int->int->int)
          ((int_neg:int->int)
          ((divstep_g:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int))))
          ((int_mul:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2)
          ((int_neg:int->int)
          ((divstep_f:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int))))) div
          (int_of_num:num->int)2 =
          (int_neg:int->int)
          ((int_add:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((int_mul:int->int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)) rem
             (int_of_num:num->int)2)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) div
           (int_of_num:num->int)2) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INT_ARITH (parse_term "--x + y * --z:int = --(x + y * z)")]),4,7,17,23;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,7,17,24;
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (int_neg:int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
         else (int_neg:int->int)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))) =
        (int_neg:int->int)
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))
         else (divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))) /\
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (int_sub:int->int->int)
              ((int_neg:int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))))
              ((int_neg:int->int)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))) div
              (int_of_num:num->int)2
         else (int_add:int->int->int)
              ((int_neg:int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))))
              ((int_mul:int->int->int)
               ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)) rem
                (int_of_num:num->int)2)
              ((int_neg:int->int)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))))) div
              (int_of_num:num->int)2) =
        (int_neg:int->int)
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (int_sub:int->int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))) div
              (int_of_num:num->int)2
         else (int_add:int->int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
              ((int_mul:int->int->int)
               ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)) rem
                (int_of_num:num->int)2)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))) div
              (int_of_num:num->int)2) [25]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),4,7,8,16;
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (int_neg:int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (int_sub:int->int->int) ((int_of_num:num->int)2)
              ((divstep_d:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
         else (int_add:int->int->int) ((int_of_num:num->int)2)
              ((divstep_d:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))) =
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (int_sub:int->int->int) ((int_of_num:num->int)2)
              ((divstep_d:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
         else (int_add:int->int->int) ((int_of_num:num->int)2)
              ((divstep_d:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))) /\
        (imat_mul:int^2^2->int^2^2->int^2^2)
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (int_neg:int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (vector:(int^2)list->int^2^2)
              [(vector:(int)list->int^2)
               [(int_of_num:num->int)0; (int_of_num:num->int)2];
               (vector:(int)list->int^2)
               [(int_neg:int->int) ((int_of_num:num->int)1);
                (int_of_num:num->int)1]]
         else (vector:(int^2)list->int^2^2)
              [(vector:(int)list->int^2)
               [(int_of_num:num->int)2; (int_of_num:num->int)0];
               (vector:(int)list->int^2)
               [(int_neg:int->int)
                ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int))) rem
                (int_of_num:num->int)2; (int_of_num:num->int)1]])
        ((divstep_mat:num->int#int#int->int^2^2) (n:num)
        ((d:int),(f:int),(g:int))) =
        (imat_mul:int^2^2->int^2^2->int^2^2)
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (vector:(int^2)list->int^2^2)
              [(vector:(int)list->int^2)
               [(int_of_num:num->int)0; (int_of_num:num->int)2];
               (vector:(int)list->int^2)
               [(int_neg:int->int) ((int_of_num:num->int)1);
                (int_of_num:num->int)1]]
         else (vector:(int^2)list->int^2^2)
              [(vector:(int)list->int^2)
               [(int_of_num:num->int)2; (int_of_num:num->int)0];
               (vector:(int)list->int^2)
               [(divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)) rem
                (int_of_num:num->int)2; (int_of_num:num->int)1]])
        ((divstep_mat:num->int#int#int->int^2^2) (n:num)
        ((d:int),(f:int),(g:int))) /\
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (int_neg:int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (int_neg:int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
         else (int_neg:int->int)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))) =
        (int_neg:int->int)
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))
         else (divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))) /\
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (int_neg:int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (int_sub:int->int->int)
              ((int_neg:int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))))
              ((int_neg:int->int)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))) div
              (int_of_num:num->int)2
         else (int_add:int->int->int)
              ((int_neg:int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))))
              ((int_mul:int->int->int)
               ((int_neg:int->int)
                ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int))) rem
                (int_of_num:num->int)2)
              ((int_neg:int->int)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))))) div
              (int_of_num:num->int)2) =
        (int_neg:int->int)
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (int_sub:int->int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))) div
              (int_of_num:num->int)2
         else (int_add:int->int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
              ((int_mul:int->int->int)
               ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)) rem
                (int_of_num:num->int)2)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))) div
              (int_of_num:num->int)2) [26]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [INT_REM_2_NEG]),4,7,25;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [DIVSTEP_D; DIVSTEP_F; DIVSTEP_G; divstep_mat]),4,7,26;
      !(n:num).
          (divstep_d:num->int#int#int->int) (n:num)
          ((d:int),
           (int_neg:int->int) (f:int),
           (int_neg:int->int) (g:int)) =
          (divstep_d:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int)) /\
          (divstep_mat:num->int#int#int->int^2^2) (n:num)
          ((d:int),
           (int_neg:int->int) (f:int),
           (int_neg:int->int) (g:int)) =
          (divstep_mat:num->int#int#int->int^2^2) (n:num)
          ((d:int),(f:int),(g:int)) /\
          (divstep_f:num->int#int#int->int) (n:num)
          ((d:int),
           (int_neg:int->int) (f:int),
           (int_neg:int->int) (g:int)) =
          (int_neg:int->int)
          ((divstep_f:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int))) /\
          (divstep_g:num->int#int#int->int) (n:num)
          ((d:int),
           (int_neg:int->int) (f:int),
           (int_neg:int->int) (g:int)) =
          (int_neg:int->int)
          ((divstep_g:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int))) [27]
        by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),4,5,6;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,27;
    ~((f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1)
    ==> (!(n:num).
             ((f:int) rem (int_of_num:num->int)2 =
              (int_of_num:num->int)1
              ==> (divstep_d:num->int#int#int->int) (n:num)
                  ((d:int),
                   (int_neg:int->int) (f:int),
                   (int_neg:int->int) (g:int)) =
                  (divstep_d:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))) /\
             ((f:int) rem (int_of_num:num->int)2 =
              (int_of_num:num->int)1
              ==> (divstep_mat:num->int#int#int->int^2^2) (n:num)
                  ((d:int),
                   (int_neg:int->int) (f:int),
                   (int_neg:int->int) (g:int)) =
                  (divstep_mat:num->int#int#int->int^2^2) (n:num)
                  ((d:int),(f:int),(g:int))) /\
             ((f:int) rem (int_of_num:num->int)2 =
              (int_of_num:num->int)1
              ==> (divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),
                   (int_neg:int->int) (f:int),
                   (int_neg:int->int) (g:int)) =
                  (int_neg:int->int)
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))) /\
             ((f:int) rem (int_of_num:num->int)2 =
              (int_of_num:num->int)1
              ==> (divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),
                   (int_neg:int->int) (f:int),
                   (int_neg:int->int) (g:int)) =
                  (int_neg:int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))))) [28]
    proof
      assume ~((f:int) rem (int_of_num:num->int)2 =
               (int_of_num:num->int)1) [29];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),29;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "f rem &2 = &1")),3,28;
  !(n:num) (d:int) (f:int) (g:int).
      ((f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_d:num->int#int#int->int) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (divstep_d:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) /\
      ((f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_mat:num->int#int#int->int^2^2) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (divstep_mat:num->int#int#int->int^2^2) (n:num)
           ((d:int),(f:int),(g:int))) /\
      ((f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_f:num->int#int#int->int) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (int_neg:int->int)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) /\
      ((f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_g:num->int#int#int->int) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (int_neg:int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) [30]
    by MIZ3_HOL_BRANCHES [] 1 (REPLICATE_TAC 3 (then_ (GEN_REWRITE_TAC I [SWAP_FORALL_THM]) GEN_TAC)),2;
  (!(n:num) (d:int) (f:int) (g:int).
       (f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_d:num->int#int#int->int) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (divstep_d:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) /\
  (!(n:num) (d:int) (f:int) (g:int).
       (f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_mat:num->int#int#int->int^2^2) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (divstep_mat:num->int#int#int->int^2^2) (n:num)
           ((d:int),(f:int),(g:int))) /\
  (!(n:num) (d:int) (f:int) (g:int).
       (f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_f:num->int#int#int->int) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (int_neg:int->int)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) /\
  (!(n:num) (d:int) (f:int) (g:int).
       (f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_g:num->int#int#int->int) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (int_neg:int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) [31]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),30;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!n d f g.\n      f rem &2 = &1 ==> divstep_d n (d,--f,--g) = divstep_d n (d,f,g)) /\\\n   (!n d f g.\n      f rem &2 = &1 ==>  divstep_mat n (d,--f,--g) = divstep_mat n (d,f,g)) /\\\n   (!n d f g.\n      f rem &2 = &1 ==> divstep_f n (d,--f,--g) = --(divstep_f n (d,f,g))) /\\\n   (!n d f g.\n      f rem &2 = &1 ==> divstep_g n (d,--f,--g) = --(divstep_g n (d,f,g)))") (fun th -> ACCEPT_TAC (List.nth (CONJUNCTS th) 2))),31;
|miz});(Miz3_inline.theorem "@binding:Divstep/idivstep.ml:455:52:DIVSTEP_G_NEG:0" {miz|!(n:num) (d:int) (f:int) (g:int).
    (f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
    ==> (divstep_g:num->int#int#int->int) (n:num)
        ((d:int),(int_neg:int->int) (f:int),(int_neg:int->int) (g:int)) =
        (int_neg:int->int)
        ((divstep_g:num->int#int#int->int) (n:num)
        ((d:int),(f:int),(g:int))) [1]
proof
  !(d:int) (f:int) (g:int) (n:num).
      ((f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_d:num->int#int#int->int) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (divstep_d:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) /\
      ((f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_mat:num->int#int#int->int^2^2) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (divstep_mat:num->int#int#int->int^2^2) (n:num)
           ((d:int),(f:int),(g:int))) /\
      ((f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_f:num->int#int#int->int) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (int_neg:int->int)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) /\
      ((f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_g:num->int#int#int->int) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (int_neg:int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) [2]
  proof
    let d f g be int;
    (f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
    ==> (!(n:num).
             ((f:int) rem (int_of_num:num->int)2 =
              (int_of_num:num->int)1
              ==> (divstep_d:num->int#int#int->int) (n:num)
                  ((d:int),
                   (int_neg:int->int) (f:int),
                   (int_neg:int->int) (g:int)) =
                  (divstep_d:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))) /\
             ((f:int) rem (int_of_num:num->int)2 =
              (int_of_num:num->int)1
              ==> (divstep_mat:num->int#int#int->int^2^2) (n:num)
                  ((d:int),
                   (int_neg:int->int) (f:int),
                   (int_neg:int->int) (g:int)) =
                  (divstep_mat:num->int#int#int->int^2^2) (n:num)
                  ((d:int),(f:int),(g:int))) /\
             ((f:int) rem (int_of_num:num->int)2 =
              (int_of_num:num->int)1
              ==> (divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),
                   (int_neg:int->int) (f:int),
                   (int_neg:int->int) (g:int)) =
                  (int_neg:int->int)
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))) /\
             ((f:int) rem (int_of_num:num->int)2 =
              (int_of_num:num->int)1
              ==> (divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),
                   (int_neg:int->int) (f:int),
                   (int_neg:int->int) (g:int)) =
                  (int_neg:int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))))) [3]
    proof
      assume (f:int) rem (int_of_num:num->int)2 =
             (int_of_num:num->int)1 [4];
      (divstep_d:num->int#int#int->int) 0
      ((d:int),(int_neg:int->int) (f:int),(int_neg:int->int) (g:int)) =
      (divstep_d:num->int#int#int->int) 0 ((d:int),(f:int),(g:int)) /\
      (divstep_mat:num->int#int#int->int^2^2) 0
      ((d:int),(int_neg:int->int) (f:int),(int_neg:int->int) (g:int)) =
      (divstep_mat:num->int#int#int->int^2^2) 0
      ((d:int),(f:int),(g:int)) /\
      (divstep_f:num->int#int#int->int) 0
      ((d:int),(int_neg:int->int) (f:int),(int_neg:int->int) (g:int)) =
      (int_neg:int->int)
      ((divstep_f:num->int#int#int->int) 0 ((d:int),(f:int),(g:int))) /\
      (divstep_g:num->int#int#int->int) 0
      ((d:int),(int_neg:int->int) (f:int),(int_neg:int->int) (g:int)) =
      (int_neg:int->int)
      ((divstep_g:num->int#int#int->int) 0 ((d:int),(f:int),(g:int))) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [DIVSTEP_D; DIVSTEP_F; DIVSTEP_G; divstep_mat]),4;
      !(n:num).
          (divstep_d:num->int#int#int->int) (n:num)
          ((d:int),
           (int_neg:int->int) (f:int),
           (int_neg:int->int) (g:int)) =
          (divstep_d:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int)) /\
          (divstep_mat:num->int#int#int->int^2^2) (n:num)
          ((d:int),
           (int_neg:int->int) (f:int),
           (int_neg:int->int) (g:int)) =
          (divstep_mat:num->int#int#int->int^2^2) (n:num)
          ((d:int),(f:int),(g:int)) /\
          (divstep_f:num->int#int#int->int) (n:num)
          ((d:int),
           (int_neg:int->int) (f:int),
           (int_neg:int->int) (g:int)) =
          (int_neg:int->int)
          ((divstep_f:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int))) /\
          (divstep_g:num->int#int#int->int) (n:num)
          ((d:int),
           (int_neg:int->int) (f:int),
           (int_neg:int->int) (g:int)) =
          (int_neg:int->int)
          ((divstep_g:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int)))
          ==> (divstep_d:num->int#int#int->int)
              ((SUC:num->num) (n:num))
              ((d:int),
               (int_neg:int->int) (f:int),
               (int_neg:int->int) (g:int)) =
              (divstep_d:num->int#int#int->int)
              ((SUC:num->num) (n:num))
              ((d:int),(f:int),(g:int)) /\
              (divstep_mat:num->int#int#int->int^2^2)
              ((SUC:num->num) (n:num))
              ((d:int),
               (int_neg:int->int) (f:int),
               (int_neg:int->int) (g:int)) =
              (divstep_mat:num->int#int#int->int^2^2)
              ((SUC:num->num) (n:num))
              ((d:int),(f:int),(g:int)) /\
              (divstep_f:num->int#int#int->int)
              ((SUC:num->num) (n:num))
              ((d:int),
               (int_neg:int->int) (f:int),
               (int_neg:int->int) (g:int)) =
              (int_neg:int->int)
              ((divstep_f:num->int#int#int->int)
               ((SUC:num->num) (n:num))
              ((d:int),(f:int),(g:int))) /\
              (divstep_g:num->int#int#int->int)
              ((SUC:num->num) (n:num))
              ((d:int),
               (int_neg:int->int) (f:int),
               (int_neg:int->int) (g:int)) =
              (int_neg:int->int)
              ((divstep_g:num->int#int#int->int)
               ((SUC:num->num) (n:num))
              ((d:int),(f:int),(g:int))) [6]
      proof
        let n be num;
        assume (divstep_d:num->int#int#int->int) (n:num)
               ((d:int),
                (int_neg:int->int) (f:int),
                (int_neg:int->int) (g:int)) =
               (divstep_d:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)) /\
               (divstep_mat:num->int#int#int->int^2^2) (n:num)
               ((d:int),
                (int_neg:int->int) (f:int),
                (int_neg:int->int) (g:int)) =
               (divstep_mat:num->int#int#int->int^2^2) (n:num)
               ((d:int),(f:int),(g:int)) /\
               (divstep_f:num->int#int#int->int) (n:num)
               ((d:int),
                (int_neg:int->int) (f:int),
                (int_neg:int->int) (g:int)) =
               (int_neg:int->int)
               ((divstep_f:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int))) /\
               (divstep_g:num->int#int#int->int) (n:num)
               ((d:int),
                (int_neg:int->int) (f:int),
                (int_neg:int->int) (g:int)) =
               (int_neg:int->int)
               ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int))) [7];
        (int_ge:int->int->bool)
        ((divstep_d:num->int#int#int->int) (n:num)
        ((d:int),(f:int),(g:int)))
        ((int_of_num:num->int)0) /\
        (divstep_g:num->int#int#int->int) (n:num)
        ((d:int),(f:int),(g:int)) rem
        (int_of_num:num->int)2 =
        (int_of_num:num->int)1
        ==> (int_neg:int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))) =
            (int_neg:int->int)
            (if (T:bool)
             then (divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))
             else (divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))) /\
            (if (T:bool)
             then (int_sub:int->int->int)
                  ((int_neg:int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))))
                  ((int_neg:int->int)
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))) div
                  (int_of_num:num->int)2
             else (int_add:int->int->int)
                  ((int_neg:int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))))
                  ((int_mul:int->int->int)
                   ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)) rem
                    (int_of_num:num->int)2)
                  ((int_neg:int->int)
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))))) div
                  (int_of_num:num->int)2) =
            (int_neg:int->int)
            (if (T:bool)
             then (int_sub:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))) div
                  (int_of_num:num->int)2
             else (int_add:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))
                  ((int_mul:int->int->int)
                   ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)) rem
                    (int_of_num:num->int)2)
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))) div
                  (int_of_num:num->int)2) [8]
        proof
          assume (int_ge:int->int->bool)
                 ((divstep_d:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_of_num:num->int)0) /\
                 (divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)) rem
                 (int_of_num:num->int)2 =
                 (int_of_num:num->int)1 [9];
          (if ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)) rem
               (int_of_num:num->int)2 =
               (int_of_num:num->int)0) =
              (divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)) rem
              (int_of_num:num->int)2 =
              (int_of_num:num->int)0
           then (int_neg:int->int)
                ((int_sub:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) div
                 (int_of_num:num->int)2)
           else (int_sub:int->int->int)
                ((int_neg:int->int)
                ((int_sub:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) div
                 (int_of_num:num->int)2))
                ((int_sgn:int->int) ((int_of_num:num->int)2))) =
          (int_neg:int->int)
          ((int_sub:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) div
           (int_of_num:num->int)2) [10]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [INT_REM_REM; DIVSTEP_F_ODD]),4,7,9;
          (if (int_divides:int->int->bool) ((int_of_num:num->int)2)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))) =
              (int_divides:int->int->bool) ((int_of_num:num->int)2)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
           then (int_neg:int->int)
                ((int_sub:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) div
                 (int_of_num:num->int)2)
           else (int_sub:int->int->int)
                ((int_neg:int->int)
                ((int_sub:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) div
                 (int_of_num:num->int)2))
                ((int_sgn:int->int) ((int_of_num:num->int)2))) =
          (int_neg:int->int)
          ((int_sub:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) div
           (int_of_num:num->int)2) [11]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM (CONJUNCT1 INT_REM_2_DIVIDES)]),4,7,9,10;
          (if (int_divides:int->int->bool) ((int_of_num:num->int)2)
              ((int_sub:int->int->int)
               ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))))
           then (int_neg:int->int)
                ((int_sub:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) div
                 (int_of_num:num->int)2)
           else (int_sub:int->int->int)
                ((int_neg:int->int)
                ((int_sub:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) div
                 (int_of_num:num->int)2))
                ((int_sgn:int->int) ((int_of_num:num->int)2))) =
          (int_neg:int->int)
          ((int_sub:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) div
           (int_of_num:num->int)2) [12]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INT_2_DIVIDES_ADD; INT_2_DIVIDES_SUB; INT_2_DIVIDES_MUL]),4,7,9,11;
          (if (int_sub:int->int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))) rem
              (int_of_num:num->int)2 =
              (int_of_num:num->int)0
           then (int_neg:int->int)
                ((int_sub:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) div
                 (int_of_num:num->int)2)
           else (int_sub:int->int->int)
                ((int_neg:int->int)
                ((int_sub:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int))) div
                 (int_of_num:num->int)2))
                ((int_sgn:int->int) ((int_of_num:num->int)2))) =
          (int_neg:int->int)
          ((int_sub:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) div
           (int_of_num:num->int)2) [13]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INT_REM_2_DIVIDES]),4,7,9,12;
          (int_neg:int->int)
          ((int_sub:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
          ((divstep_f:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int)))) div
          (int_of_num:num->int)2 =
          (int_neg:int->int)
          ((int_sub:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) div
           (int_of_num:num->int)2) [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [INT_DIV_LNEG]),4,7,9,13;
          (int_sub:int->int->int)
          ((int_neg:int->int)
          ((divstep_g:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int))))
          ((int_neg:int->int)
          ((divstep_f:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int)))) div
          (int_of_num:num->int)2 =
          (int_neg:int->int)
          ((int_sub:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) div
           (int_of_num:num->int)2) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INT_ARITH (parse_term "--x - --y:int = --(x - y)")]),4,7,9,14;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,7,9,15;
        ~((int_ge:int->int->bool)
          ((divstep_d:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int)))
          ((int_of_num:num->int)0) /\
          (divstep_g:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int)) rem
          (int_of_num:num->int)2 =
          (int_of_num:num->int)1)
        ==> (int_neg:int->int)
            ((divstep_f:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))) =
            (int_neg:int->int)
            (if (F:bool)
             then (divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))
             else (divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))) /\
            (if (F:bool)
             then (int_sub:int->int->int)
                  ((int_neg:int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))))
                  ((int_neg:int->int)
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))) div
                  (int_of_num:num->int)2
             else (int_add:int->int->int)
                  ((int_neg:int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))))
                  ((int_mul:int->int->int)
                   ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)) rem
                    (int_of_num:num->int)2)
                  ((int_neg:int->int)
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))))) div
                  (int_of_num:num->int)2) =
            (int_neg:int->int)
            (if (F:bool)
             then (int_sub:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))) div
                  (int_of_num:num->int)2
             else (int_add:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))
                  ((int_mul:int->int->int)
                   ((divstep_g:num->int#int#int->int) (n:num)
                    ((d:int),(f:int),(g:int)) rem
                    (int_of_num:num->int)2)
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))) div
                  (int_of_num:num->int)2) [16]
        proof
          assume ~((int_ge:int->int->bool)
                   ((divstep_d:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)))
                   ((int_of_num:num->int)0) /\
                   (divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2 =
                   (int_of_num:num->int)1) [17];
          (if ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)) rem
               (int_of_num:num->int)2 =
               (int_of_num:num->int)0) =
              ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)) rem
               (int_of_num:num->int)2 =
               (int_of_num:num->int)0 \/
               (int_of_num:num->int)1 = (int_of_num:num->int)0)
           then (int_neg:int->int)
                ((int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2)
           else (int_sub:int->int->int)
                ((int_neg:int->int)
                ((int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2))
                ((int_sgn:int->int) ((int_of_num:num->int)2))) =
          (int_neg:int->int)
          ((int_add:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((int_mul:int->int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)) rem
             (int_of_num:num->int)2)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) div
           (int_of_num:num->int)2) [18]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC INT_REDUCE_CONV),4,7,17;
          (if ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)) rem
               (int_of_num:num->int)2 =
               (int_of_num:num->int)0) =
              ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)) rem
               (int_of_num:num->int)2 rem
               (int_of_num:num->int)2 =
               (int_of_num:num->int)0 \/
               (divstep_f:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)) rem
               (int_of_num:num->int)2 =
               (int_of_num:num->int)0)
           then (int_neg:int->int)
                ((int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2)
           else (int_sub:int->int->int)
                ((int_neg:int->int)
                ((int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2))
                ((int_sgn:int->int) ((int_of_num:num->int)2))) =
          (int_neg:int->int)
          ((int_add:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((int_mul:int->int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)) rem
             (int_of_num:num->int)2)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) div
           (int_of_num:num->int)2) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [INT_REM_REM; DIVSTEP_F_ODD]),4,7,17,18;
          (if (int_divides:int->int->bool) ((int_of_num:num->int)2)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))) =
              ((int_divides:int->int->bool) ((int_of_num:num->int)2)
               ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)) rem
                (int_of_num:num->int)2) \/
               (int_divides:int->int->bool) ((int_of_num:num->int)2)
               ((divstep_f:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int))))
           then (int_neg:int->int)
                ((int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2)
           else (int_sub:int->int->int)
                ((int_neg:int->int)
                ((int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2))
                ((int_sgn:int->int) ((int_of_num:num->int)2))) =
          (int_neg:int->int)
          ((int_add:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((int_mul:int->int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)) rem
             (int_of_num:num->int)2)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) div
           (int_of_num:num->int)2) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM (CONJUNCT1 INT_REM_2_DIVIDES)]),4,7,17,19;
          (if (int_divides:int->int->bool) ((int_of_num:num->int)2)
              ((int_add:int->int->int)
               ((divstep_g:num->int#int#int->int) (n:num)
               ((d:int),(f:int),(g:int)))
              ((int_mul:int->int->int)
               ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)) rem
                (int_of_num:num->int)2)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))))
           then (int_neg:int->int)
                ((int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2)
           else (int_sub:int->int->int)
                ((int_neg:int->int)
                ((int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2))
                ((int_sgn:int->int) ((int_of_num:num->int)2))) =
          (int_neg:int->int)
          ((int_add:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((int_mul:int->int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)) rem
             (int_of_num:num->int)2)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) div
           (int_of_num:num->int)2) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INT_2_DIVIDES_ADD; INT_2_DIVIDES_SUB; INT_2_DIVIDES_MUL]),4,7,17,20;
          (if (int_add:int->int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
              ((int_mul:int->int->int)
               ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)) rem
                (int_of_num:num->int)2)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))) rem
              (int_of_num:num->int)2 =
              (int_of_num:num->int)0
           then (int_neg:int->int)
                ((int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2)
           else (int_sub:int->int->int)
                ((int_neg:int->int)
                ((int_add:int->int->int)
                 ((divstep_g:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))
                 ((int_mul:int->int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                   ((d:int),(f:int),(g:int)) rem
                   (int_of_num:num->int)2)
                 ((divstep_f:num->int#int#int->int) (n:num)
                 ((d:int),(f:int),(g:int)))) div
                 (int_of_num:num->int)2))
                ((int_sgn:int->int) ((int_of_num:num->int)2))) =
          (int_neg:int->int)
          ((int_add:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((int_mul:int->int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)) rem
             (int_of_num:num->int)2)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) div
           (int_of_num:num->int)2) [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INT_REM_2_DIVIDES]),4,7,17,21;
          (int_neg:int->int)
          ((int_add:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
          ((int_mul:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2)
          ((divstep_f:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int))))) div
          (int_of_num:num->int)2 =
          (int_neg:int->int)
          ((int_add:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((int_mul:int->int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)) rem
             (int_of_num:num->int)2)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) div
           (int_of_num:num->int)2) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [INT_DIV_LNEG]),4,7,17,22;
          (int_add:int->int->int)
          ((int_neg:int->int)
          ((divstep_g:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int))))
          ((int_mul:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2)
          ((int_neg:int->int)
          ((divstep_f:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int))))) div
          (int_of_num:num->int)2 =
          (int_neg:int->int)
          ((int_add:int->int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))
           ((int_mul:int->int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
             ((d:int),(f:int),(g:int)) rem
             (int_of_num:num->int)2)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) div
           (int_of_num:num->int)2) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [INT_ARITH (parse_term "--x + y * --z:int = --(x + y * z)")]),4,7,17,23;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,7,17,24;
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (int_neg:int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
         else (int_neg:int->int)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))) =
        (int_neg:int->int)
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))
         else (divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))) /\
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (int_sub:int->int->int)
              ((int_neg:int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))))
              ((int_neg:int->int)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))) div
              (int_of_num:num->int)2
         else (int_add:int->int->int)
              ((int_neg:int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))))
              ((int_mul:int->int->int)
               ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)) rem
                (int_of_num:num->int)2)
              ((int_neg:int->int)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))))) div
              (int_of_num:num->int)2) =
        (int_neg:int->int)
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (int_sub:int->int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))) div
              (int_of_num:num->int)2
         else (int_add:int->int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
              ((int_mul:int->int->int)
               ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)) rem
                (int_of_num:num->int)2)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))) div
              (int_of_num:num->int)2) [25]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),4,7,8,16;
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (int_neg:int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (int_sub:int->int->int) ((int_of_num:num->int)2)
              ((divstep_d:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
         else (int_add:int->int->int) ((int_of_num:num->int)2)
              ((divstep_d:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))) =
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (int_sub:int->int->int) ((int_of_num:num->int)2)
              ((divstep_d:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
         else (int_add:int->int->int) ((int_of_num:num->int)2)
              ((divstep_d:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))) /\
        (imat_mul:int^2^2->int^2^2->int^2^2)
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (int_neg:int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (vector:(int^2)list->int^2^2)
              [(vector:(int)list->int^2)
               [(int_of_num:num->int)0; (int_of_num:num->int)2];
               (vector:(int)list->int^2)
               [(int_neg:int->int) ((int_of_num:num->int)1);
                (int_of_num:num->int)1]]
         else (vector:(int^2)list->int^2^2)
              [(vector:(int)list->int^2)
               [(int_of_num:num->int)2; (int_of_num:num->int)0];
               (vector:(int)list->int^2)
               [(int_neg:int->int)
                ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int))) rem
                (int_of_num:num->int)2; (int_of_num:num->int)1]])
        ((divstep_mat:num->int#int#int->int^2^2) (n:num)
        ((d:int),(f:int),(g:int))) =
        (imat_mul:int^2^2->int^2^2->int^2^2)
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (vector:(int^2)list->int^2^2)
              [(vector:(int)list->int^2)
               [(int_of_num:num->int)0; (int_of_num:num->int)2];
               (vector:(int)list->int^2)
               [(int_neg:int->int) ((int_of_num:num->int)1);
                (int_of_num:num->int)1]]
         else (vector:(int^2)list->int^2^2)
              [(vector:(int)list->int^2)
               [(int_of_num:num->int)2; (int_of_num:num->int)0];
               (vector:(int)list->int^2)
               [(divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)) rem
                (int_of_num:num->int)2; (int_of_num:num->int)1]])
        ((divstep_mat:num->int#int#int->int^2^2) (n:num)
        ((d:int),(f:int),(g:int))) /\
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (int_neg:int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (int_neg:int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
         else (int_neg:int->int)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))) =
        (int_neg:int->int)
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))
         else (divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))) /\
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (int_neg:int->int)
            ((divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int))) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (int_sub:int->int->int)
              ((int_neg:int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))))
              ((int_neg:int->int)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))) div
              (int_of_num:num->int)2
         else (int_add:int->int->int)
              ((int_neg:int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))))
              ((int_mul:int->int->int)
               ((int_neg:int->int)
                ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int))) rem
                (int_of_num:num->int)2)
              ((int_neg:int->int)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))))) div
              (int_of_num:num->int)2) =
        (int_neg:int->int)
        (if (int_ge:int->int->bool)
            ((divstep_d:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)))
            ((int_of_num:num->int)0) /\
            (divstep_g:num->int#int#int->int) (n:num)
            ((d:int),(f:int),(g:int)) rem
            (int_of_num:num->int)2 =
            (int_of_num:num->int)1
         then (int_sub:int->int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int))) div
              (int_of_num:num->int)2
         else (int_add:int->int->int)
              ((divstep_g:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))
              ((int_mul:int->int->int)
               ((divstep_g:num->int#int#int->int) (n:num)
                ((d:int),(f:int),(g:int)) rem
                (int_of_num:num->int)2)
              ((divstep_f:num->int#int#int->int) (n:num)
              ((d:int),(f:int),(g:int)))) div
              (int_of_num:num->int)2) [26]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [INT_REM_2_NEG]),4,7,25;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [DIVSTEP_D; DIVSTEP_F; DIVSTEP_G; divstep_mat]),4,7,26;
      !(n:num).
          (divstep_d:num->int#int#int->int) (n:num)
          ((d:int),
           (int_neg:int->int) (f:int),
           (int_neg:int->int) (g:int)) =
          (divstep_d:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int)) /\
          (divstep_mat:num->int#int#int->int^2^2) (n:num)
          ((d:int),
           (int_neg:int->int) (f:int),
           (int_neg:int->int) (g:int)) =
          (divstep_mat:num->int#int#int->int^2^2) (n:num)
          ((d:int),(f:int),(g:int)) /\
          (divstep_f:num->int#int#int->int) (n:num)
          ((d:int),
           (int_neg:int->int) (f:int),
           (int_neg:int->int) (g:int)) =
          (int_neg:int->int)
          ((divstep_f:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int))) /\
          (divstep_g:num->int#int#int->int) (n:num)
          ((d:int),
           (int_neg:int->int) (f:int),
           (int_neg:int->int) (g:int)) =
          (int_neg:int->int)
          ((divstep_g:num->int#int#int->int) (n:num)
          ((d:int),(f:int),(g:int))) [27]
        by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),4,5,6;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,27;
    ~((f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1)
    ==> (!(n:num).
             ((f:int) rem (int_of_num:num->int)2 =
              (int_of_num:num->int)1
              ==> (divstep_d:num->int#int#int->int) (n:num)
                  ((d:int),
                   (int_neg:int->int) (f:int),
                   (int_neg:int->int) (g:int)) =
                  (divstep_d:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))) /\
             ((f:int) rem (int_of_num:num->int)2 =
              (int_of_num:num->int)1
              ==> (divstep_mat:num->int#int#int->int^2^2) (n:num)
                  ((d:int),
                   (int_neg:int->int) (f:int),
                   (int_neg:int->int) (g:int)) =
                  (divstep_mat:num->int#int#int->int^2^2) (n:num)
                  ((d:int),(f:int),(g:int))) /\
             ((f:int) rem (int_of_num:num->int)2 =
              (int_of_num:num->int)1
              ==> (divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),
                   (int_neg:int->int) (f:int),
                   (int_neg:int->int) (g:int)) =
                  (int_neg:int->int)
                  ((divstep_f:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int)))) /\
             ((f:int) rem (int_of_num:num->int)2 =
              (int_of_num:num->int)1
              ==> (divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),
                   (int_neg:int->int) (f:int),
                   (int_neg:int->int) (g:int)) =
                  (int_neg:int->int)
                  ((divstep_g:num->int#int#int->int) (n:num)
                  ((d:int),(f:int),(g:int))))) [28]
    proof
      assume ~((f:int) rem (int_of_num:num->int)2 =
               (int_of_num:num->int)1) [29];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),29;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "f rem &2 = &1")),3,28;
  !(n:num) (d:int) (f:int) (g:int).
      ((f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_d:num->int#int#int->int) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (divstep_d:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) /\
      ((f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_mat:num->int#int#int->int^2^2) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (divstep_mat:num->int#int#int->int^2^2) (n:num)
           ((d:int),(f:int),(g:int))) /\
      ((f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_f:num->int#int#int->int) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (int_neg:int->int)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) /\
      ((f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_g:num->int#int#int->int) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (int_neg:int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) [30]
    by MIZ3_HOL_BRANCHES [] 1 (REPLICATE_TAC 3 (then_ (GEN_REWRITE_TAC I [SWAP_FORALL_THM]) GEN_TAC)),2;
  (!(n:num) (d:int) (f:int) (g:int).
       (f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_d:num->int#int#int->int) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (divstep_d:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int))) /\
  (!(n:num) (d:int) (f:int) (g:int).
       (f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_mat:num->int#int#int->int^2^2) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (divstep_mat:num->int#int#int->int^2^2) (n:num)
           ((d:int),(f:int),(g:int))) /\
  (!(n:num) (d:int) (f:int) (g:int).
       (f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_f:num->int#int#int->int) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (int_neg:int->int)
           ((divstep_f:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) /\
  (!(n:num) (d:int) (f:int) (g:int).
       (f:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
       ==> (divstep_g:num->int#int#int->int) (n:num)
           ((d:int),
            (int_neg:int->int) (f:int),
            (int_neg:int->int) (g:int)) =
           (int_neg:int->int)
           ((divstep_g:num->int#int#int->int) (n:num)
           ((d:int),(f:int),(g:int)))) [31]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [AND_FORALL_THM]),30;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "(!n d f g.\n      f rem &2 = &1 ==> divstep_d n (d,--f,--g) = divstep_d n (d,f,g)) /\\\n   (!n d f g.\n      f rem &2 = &1 ==>  divstep_mat n (d,--f,--g) = divstep_mat n (d,f,g)) /\\\n   (!n d f g.\n      f rem &2 = &1 ==> divstep_f n (d,--f,--g) = --(divstep_f n (d,f,g))) /\\\n   (!n d f g.\n      f rem &2 = &1 ==> divstep_g n (d,--f,--g) = --(divstep_g n (d,f,g)))") (fun th -> ACCEPT_TAC (List.nth (CONJUNCTS th) 3))),31;
|miz})];;

let DIVSTEP_CONGRUENCE_NEG = Miz3_inline.prove
 (`!m d f g f' g' n.
        (f == --f') (mod (&2 pow m)) /\ (g == --g') (mod (&2 pow m)) /\
        f rem &2 = &1 /\ n <= m
        ==> divstep_d n (d,f,g) = divstep_d n (d,f',g') /\
            divstep_mat n (d,f,g) = divstep_mat n (d,f',g') /\
            (divstep_f n (d,f,g) == --(divstep_f n (d,f',g')))
            (mod (&2 pow (m - n))) /\
            (divstep_g n (d,f,g) == --(divstep_g n (d,f',g')))
            (mod (&2 pow (m - n)))`,
  ("@binding:Divstep/idivstep.ml:479:4:DIVSTEP_CONGRUENCE_NEG:0", {miz|!m d f g f' g' n. ((f == --f') (mod (&2 pow m)) /\
(g == --g') (mod (&2 pow m)) /\
f rem &2 = &1 /\
n <= m
==> divstep_d n (d,f,g) = divstep_d n (d,f',g') /\
    divstep_mat n (d,f,g) = divstep_mat n (d,f',g') /\
    (divstep_f n (d,f,g) == --divstep_f n (d,f',g'))
    (mod (&2 pow (m - n))) /\
    (divstep_g n (d,f,g) == --divstep_g n (d,f',g'))
    (mod (&2 pow (m - n))))
proof
  let m be num;
  let d f g f' g' be int;
  let n be num;
  assume (f == --f') (mod (&2 pow m)) /\
  (g == --g') (mod (&2 pow m)) /\
  f rem &2 = &1 /\
  n <= m [hyp];
  ((--f == f') (mod (&2 pow m)) /\ (--g == g') (mod (&2 pow m))
   ==> divstep_d n (d,f,g) = divstep_d n (d,f',g') /\
       divstep_mat n (d,f,g) = divstep_mat n (d,f',g') /\
       (--divstep_f n (d,f,g) == divstep_f n (d,f',g'))
       (mod (&2 pow (m - n))) /\
       (--divstep_g n (d,f,g) == divstep_g n (d,f',g'))
       (mod (&2 pow (m - n))))
  ==> divstep_d n (d,f,g) = divstep_d n (d,f',g') /\
      divstep_mat n (d,f,g) = divstep_mat n (d,f',g') /\
      (divstep_f n (d,f,g) == --divstep_f n (d,f',g'))
      (mod (&2 pow (m - n))) /\
      (divstep_g n (d,f,g) == --divstep_g n (d,f',g'))
      (mod (&2 pow (m - n))) [sufficient2] by ASM_REWRITE_TAC
    [INTEGER_RULE `(--x:int == y) (mod p) <=> (x == --y) (mod p)`], hyp;
  ((--f == f') (mod (&2 pow m)) /\ (--g == g') (mod (&2 pow m)) /\ n <= m
   ==> divstep_d n (d,--f,--g) = divstep_d n (d,f',g') /\
       divstep_mat n (d,--f,--g) = divstep_mat n (d,f',g') /\
       (divstep_f n (d,--f,--g) == divstep_f n (d,f',g'))
       (mod (&2 pow (m - n))) /\
       (divstep_g n (d,--f,--g) == divstep_g n (d,f',g'))
       (mod (&2 pow (m - n))))
  ==> divstep_d n (d,f,g) = divstep_d n (d,f',g') /\
      divstep_mat n (d,f,g) = divstep_mat n (d,f',g') /\
      (divstep_f n (d,f,g) == --divstep_f n (d,f',g'))
      (mod (&2 pow (m - n))) /\
      (divstep_g n (d,f,g) == --divstep_g n (d,f',g'))
      (mod (&2 pow (m - n))) [sufficient] by ASM_SIMP_TAC [DIVSTEP_D_NEG; DIVSTEP_MAT_NEG; DIVSTEP_F_NEG; DIVSTEP_G_NEG], hyp, sufficient2;
qed by MP_TAC
  (SPECL
     [`m:num`;
     `d:int`;
     `--f:int`;
     `--g:int`;
     `f':int`;
     `g':int`;
     `n:num`] DIVSTEP_CONGRUENCE), hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A slightly different version called "hddivstep" and analyzed here         *)
(* https://github.com/sipa/safegcd-bounds                                    *)
(* This uses > and so corresponds more exactly to the canonical divstep      *)
(* regardless of the parity of d. But when d is odd, it is the same as       *)
(* the main "idivstep" here.                                                 *)
(* ------------------------------------------------------------------------- *)

let hdivstep = new_definition
  `hdivstep(d:int,f:int,g:int) =
        if d > &0 /\ g rem &2 = &1
        then &2 - d, g, (g - f) div &2
        else &2 + d, f, (g + (g rem &2) * f) div &2`;;

let HDIVSTEP_DIVSTEP = Miz3_inline.prove
 (`hdivstep(d,f,g) = d',f',g' <=>
   divstep(real_of_int d / &2,f,g) = real_of_int d' / &2,f',g'`,
  ("@binding:Divstep/idivstep.ml:511:4:HDIVSTEP_DIVSTEP:0", {miz|parameter d f g d' f' g' be int;
hdivstep (d,f,g) = d',f',g' <=>
divstep (real_of_int d / &2,f,g) = real_of_int d' / &2,f',g'
proof
  (if real_of_int d > &0 /\ g rem &2 = &1
   then &2 - d,g,(g - f) div &2
   else &2 + d,f,(g + g rem &2 * f) div &2) =
  d',f',g' <=>
  (if real_of_int d > &0 /\ g rem &2 = &1
   then &1 - real_of_int d / &2,g,(g - f) div &2
   else &1 + real_of_int d / &2,f,(g + g rem &2 * f) div &2) =
  real_of_int d' / &2,f',g' [sufficient3]
  proof
    cases;
    suppose real_of_int d > &0 /\ g rem &2 = &1 [case_hyp];
      &2 - d = d' <=> &1 - real_of_int d / &2 = real_of_int d' / &2 [sufficient6] by REWRITE_TAC [REAL_ARITH `&1 - x / &2 = y / &2 <=> &2 - x = y`; REAL_ARITH `&1 + x / &2 = y / &2 <=> &2 + x = y`; GSYM REAL_OF_INT_CLAUSES];
      (/\) (&2 - d = d') =
      (/\) (&1 - real_of_int d / &2 = real_of_int d' / &2) [sufficient5] by AP_TERM_TAC, sufficient6;
      &2 - d = d' /\ g = f' /\ (g - f) div &2 = g' <=>
      &1 - real_of_int d / &2 = real_of_int d' / &2 /\
      g = f' /\
      (g - f) div &2 = g' [sufficient4] by AP_THM_TAC, case_hyp, sufficient5;
      &2 - d,g,(g - f) div &2 = d',f',g' <=>
      (if true
       then &1 - real_of_int d / &2,g,(g - f) div &2
       else &1 + real_of_int d / &2,f,(g + g rem &2 * f) div &2) =
      real_of_int d' / &2,f',g' [reduced] by ASM_REWRITE_TAC [PAIR_EQ], case_hyp, sufficient4;
    qed by REWRITE_TAC, case_hyp, reduced;
    suppose ~(real_of_int d > &0 /\ g rem &2 = &1) [case_hyp2];
      &2 + d = d' <=> &1 + real_of_int d / &2 = real_of_int d' / &2 [sufficient9] by REWRITE_TAC [REAL_ARITH `&1 - x / &2 = y / &2 <=> &2 - x = y`; REAL_ARITH `&1 + x / &2 = y / &2 <=> &2 + x = y`; GSYM REAL_OF_INT_CLAUSES];
      (/\) (&2 + d = d') =
      (/\) (&1 + real_of_int d / &2 = real_of_int d' / &2) [sufficient8] by AP_TERM_TAC, sufficient9;
      &2 + d = d' /\ f = f' /\ (g + g rem &2 * f) div &2 = g' <=>
      &1 + real_of_int d / &2 = real_of_int d' / &2 /\
      f = f' /\
      (g + g rem &2 * f) div &2 = g' [sufficient7] by AP_THM_TAC, case_hyp2, sufficient8;
      &2 + d,f,(g + g rem &2 * f) div &2 = d',f',g' <=>
      (if false
       then &1 - real_of_int d / &2,g,(g - f) div &2
       else &1 + real_of_int d / &2,f,(g + g rem &2 * f) div &2) =
      real_of_int d' / &2,f',g' [reduced2] by ASM_REWRITE_TAC [PAIR_EQ], case_hyp2, sufficient7;
    qed by REWRITE_TAC, case_hyp2, reduced2;
  end;
  (if d > &0 /\ g rem &2 = &1
   then &2 - d,g,(g - f) div &2
   else &2 + d,f,(g + g rem &2 * f) div &2) =
  d',f',g' <=>
  (if real_of_int d > &0 /\ g rem &2 = &1
   then &1 - real_of_int d / &2,g,(g - f) div &2
   else &1 + real_of_int d / &2,f,(g + g rem &2 * f) div &2) =
  real_of_int d' / &2,f',g' [sufficient2] by REWRITE_TAC [int_gt; int_of_num_th], sufficient3;
  (if d > &0 /\ g rem &2 = &1
   then &2 - d,g,(g - f) div &2
   else &2 + d,f,(g + g rem &2 * f) div &2) =
  d',f',g' <=>
  (if real_of_int d / &2 > &0 /\ g rem &2 = &1
   then &1 - real_of_int d / &2,g,(g - f) div &2
   else &1 + real_of_int d / &2,f,(g + g rem &2 * f) div &2) =
  real_of_int d' / &2,f',g' [sufficient] by REWRITE_TAC [REAL_ARITH `(x:real) / &2 > &0 <=> x > &0`], sufficient2;
qed by REWRITE_TAC [hdivstep; divstep], sufficient;
|miz}));;

let HDIVSTEP_IDIVSTEP = Miz3_inline.prove
 (`!d f g. d rem &2 = &1 ==> hdivstep(d,f,g) = idivstep(d,f,g)`,
  ("@binding:Divstep/idivstep.ml:523:4:HDIVSTEP_IDIVSTEP:0", {miz|forall d f g. d rem &2 = &1 ==> hdivstep (d,f,g) = idivstep (d,f,g)
proof
  let d f g be int;
  d rem &2 = &1
  ==> (if d > &0 /\ g rem &2 = &1
       then &2 - d,g,(g - f) div &2
       else &2 + d,f,(g + g rem &2 * f) div &2) =
      (if (d = &0 \/ d > &0) /\ g rem &2 = &1
       then &2 - d,g,(g - f) div &2
       else &2 + d,f,(g + g rem &2 * f) div &2) [sufficient2]
  proof
    cases;
    suppose d = &0 [case_hyp];
    qed by (ASM_REWRITE_TAC [] THEN CONV_TAC INT_REDUCE_CONV), case_hyp;
    suppose ~(d = &0) [case_hyp2];
    qed by ASM_REWRITE_TAC [], case_hyp2;
  end;
  d rem &2 = &1
  ==> (if d > &0 /\ g rem &2 = &1
       then &2 - d,g,(g - f) div &2
       else &2 + d,f,(g + g rem &2 * f) div &2) =
      (if d >= &0 /\ g rem &2 = &1
       then &2 - d,g,(g - f) div &2
       else &2 + d,f,(g + g rem &2 * f) div &2) [sufficient] by REWRITE_TAC [INT_ARITH `d >= &0 <=> d:int = &0 \/ d > &0`], sufficient2;
qed by REWRITE_TAC [idivstep; hdivstep], sufficient;
|miz}));;

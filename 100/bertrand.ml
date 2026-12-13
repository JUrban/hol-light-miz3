(* ========================================================================= *)
(* Proof of Bertrand conjecture and weak form of prime number theorem.       *)
(* ========================================================================= *)

needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/analysis.ml";;
needs "Library/transc.ml";;
needs "Library/calc_real.ml";;
needs "Library/floor.ml";;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* A ridiculous ommission from the OCaml Num library.                        *)
(* ------------------------------------------------------------------------- *)

let num_of_float =
  let p22 = ( ** ) 2.0 22.0
  and p44 = ( ** ) 2.0 44.0
  and p66 = ( ** ) 2.0 66.0
  and q22 = pow2 22 and q44 = pow2 44 and q66 = pow2 66 in
  fun x ->
    let y0,n = frexp x in
    let u0 = int_of_float(y0 *. p22) in
    let y1 = p22 *. y0 -. float_of_int u0 in
    let u1 = int_of_float(y1 *. p22) in
    let y2 = p22 *. y1 -. float_of_int u1 in
    let u2 = int_of_float(y2 *. p22) in
    let y3 = p22 *. y2 -. float_of_int u2 in
    if y3 <> 0.0 then failwith "num_of_float: inexactness!" else
    (num u0 // q22 +/ num u1 // q44 +/ num u2 // q66) */ pow2 n;;

(* ------------------------------------------------------------------------- *)
(* Integer truncated square root                                             *)
(* ------------------------------------------------------------------------- *)

let ISQRT = new_definition
  `ISQRT n = @m. m EXP 2 <= n /\ n < (m + 1) EXP 2`;;

let ISQRT_WORKS = Miz3_inline.prove
 (`!n. ISQRT(n) EXP 2 <= n /\ n < (ISQRT(n) + 1) EXP 2`,
  ("@binding:100/bertrand.ml:41:4:ISQRT_WORKS:0", {miz|forall n. ISQRT n EXP 2 <= n /\ n < (ISQRT n + 1) EXP 2
proof
  let n be num;
  (exists m. m EXP 2 <= n) /\
  (exists a. forall m. m EXP 2 <= n ==> m <= a) [first]
  proof
    thus exists m. m EXP 2 <= n
    proof
      take 0;
    qed by REWRITE_TAC [ARITH; LE_0];
    thus exists a. forall m. m EXP 2 <= n ==> m <= a
    proof
      take n;
      let m be num;
    qed by MESON_TAC [LE_SQUARE_REFL; EXP_2; LE_TRANS];
  end;
  (exists m. m EXP 2 <= n) /\
  (exists a. forall m. m EXP 2 <= n ==> m <= a)
  ==> (exists m. m EXP 2 <= n /\ n < (m + 1) EXP 2) [second]
  proof
    forall m.
        m EXP 2 <= n /\ (forall m'. m' EXP 2 <= n ==> m' <= m)
        ==> m EXP 2 <= n /\ n < (m + 1) EXP 2 [sufficient4] by MESON_TAC [ARITH_RULE `~(m + 1 <= m)`; NOT_LE];
    (exists m. m EXP 2 <= n /\ (forall m'. m' EXP 2 <= n ==> m' <= m))
    ==> (exists m. m EXP 2 <= n /\ n < (m + 1) EXP 2) [sufficient3] by MATCH_MP_TAC MONO_EXISTS, sufficient4;
  qed by ONCE_REWRITE_TAC [num_MAX], sufficient3;
  exists m. m EXP 2 <= n /\ n < (m + 1) EXP 2 [sufficient2] by SUBGOAL_THEN
    `(?m. m EXP 2 <= n) /\ (?a. !m. m EXP 2 <= n ==> m <= a)`
    MP_TAC, first, second;
  (@m. m EXP 2 <= n /\ n < (m + 1) EXP 2) EXP 2 <= n /\
  n < ((@m. m EXP 2 <= n /\ n < (m + 1) EXP 2) + 1) EXP 2 [sufficient] by CONV_TAC SELECT_CONV, sufficient2;
qed by REWRITE_TAC [ISQRT], sufficient;
|miz}));;

let ISQRT_0 = Miz3_inline.prove
 (`ISQRT 0 = 0`,
  ("@binding:100/bertrand.ml:54:4:ISQRT_0:0", {miz|ISQRT 0 = 0 by (MP_TAC (SPEC `0` ISQRT_WORKS) THEN SIMP_TAC [ARITH_RULE `x <= 0 <=> (x = 0)`; EXP_EQ_0; ARITH_EQ]);
|miz}));;

let ISQRT_UNIQUE = Miz3_inline.prove
 (`!m n. (ISQRT n = m) <=> m EXP 2 <= n /\ n < (m + 1) EXP 2`,
  ("@binding:100/bertrand.ml:59:4:ISQRT_UNIQUE:0", {miz|forall m n. ISQRT n = m <=> m EXP 2 <= n /\ n < (m + 1) EXP 2
proof
  let m n be num;
  ISQRT n = m ==> m EXP 2 <= n /\ n < (m + 1) EXP 2 [forward] by (MP_TAC (SPEC `n:num` ISQRT_WORKS) THEN MESON_TAC []);
  m EXP 2 <= n /\ n < (m + 1) EXP 2 ==> ISQRT n = m [backward]
  proof
    ISQRT n EXP 2 <= n /\ n < (ISQRT n + 1) EXP 2
    ==> m EXP 2 <= n /\ n < (m + 1) EXP 2
    ==> ISQRT n = m [sufficient]
    proof
      assume ISQRT n EXP 2 <= n /\ n < (ISQRT n + 1) EXP 2 [hyp];
      assume m EXP 2 <= n /\ n < (m + 1) EXP 2 [hyp2];
      ISQRT n EXP 2 < (m + 1) EXP 2 /\ m EXP 2 < (ISQRT n + 1) EXP 2 [first] by ASM_MESON_TAC [LT_SUC_LE; LE_SUC_LT; LET_TRANS; LTE_TRANS], hyp, hyp2;
      ISQRT n EXP 2 < (m + 1) EXP 2 /\ m EXP 2 < (ISQRT n + 1) EXP 2
      ==> ISQRT n = m [second] by (SIMP_TAC [num_CONV `2`; EXP_MONO_LT; NOT_SUC; GSYM LE_ANTISYM] THEN ARITH_TAC), hyp, hyp2;
    qed by SUBGOAL_THEN
      `(ISQRT n) EXP 2 < (m + 1) EXP 2 /\
                    m EXP 2 < (ISQRT n + 1) EXP 2`
      MP_TAC, hyp, hyp2, first, second;
  qed by MP_TAC (SPEC `n:num` ISQRT_WORKS), sufficient;
qed by EQ_TAC, forward, backward;
|miz}));;

let ISQRT_SUC = Miz3_inline.prove
 (`!n. ISQRT(SUC n) =
       if ?m. SUC n = m EXP 2 then SUC(ISQRT n) else ISQRT n`,
  ("@binding:100/bertrand.ml:70:4:ISQRT_SUC:0", {miz|!n.
    ISQRT (SUC n) =
    (if ?m. SUC n = m EXP 2 then SUC (ISQRT n) else ISQRT n) [1]
proof
  let n be num;
  (?m. SUC n = m EXP 2)
  ==> SUC (ISQRT n) EXP 2 <= SUC n /\ SUC n < (SUC (ISQRT n) + 1) EXP 2 [2]
  proof
    assume ?m. SUC n = m EXP 2 [3];
    !m. SUC n = m EXP 2 ==> SUC (ISQRT n) EXP 2 <= SUC n [4]
    proof
      let m be num;
      assume SUC n = m EXP 2 [5];
      ISQRT n EXP 2 <= n /\ n < (ISQRT n + 1) EXP 2
      ==> ISQRT n EXP 2 < SUC n /\ SUC n <= (ISQRT n + 1) EXP 2 [6]
        from REWRITE_TAC [LT_SUC_LE; LE_SUC_LT];
      ISQRT n EXP 2 <= n /\ n < (ISQRT n + 1) EXP 2
      ==> ISQRT n EXP 2 < m EXP 2 /\ m EXP 2 <= (ISQRT n + 1) EXP 2 [7]
        by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM ((o) SUBST1_TAC SYM)),5,6;
      ISQRT n EXP 2 <= n /\ n < (ISQRT n + 1) EXP 2
      ==> ISQRT n EXP 2 < m EXP 2 /\ m EXP 2 <= SUC (ISQRT n) EXP 2 [8]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ADD1]),5,7;
      ISQRT n EXP 2 < m EXP 2 /\ m EXP 2 <= SUC (ISQRT n) EXP 2 [9]
        by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (SPEC (parse_term "n:num") ISQRT_WORKS)),5,8;
      ISQRT n < m /\ m <= SUC (ISQRT n) ==> m = SUC (ISQRT n) [10]
        by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),5;
      ISQRT n EXP 2 < m EXP 2 /\ m EXP 2 <= SUC (ISQRT n) EXP 2
      ==> m = SUC (ISQRT n) [11]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [num_CONV (parse_term "2"); EXP_MONO_LE; EXP_MONO_LT; NOT_SUC]),5,10;
      m = SUC (ISQRT n) [12] by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term "ISQRT(n) EXP 2 < m EXP 2 /\\ m EXP 2 <= SUC(ISQRT n) EXP 2")
  MP_TAC),5,9,11;
      SUC n = SUC (ISQRT n) EXP 2 ==> SUC (ISQRT n) EXP 2 <= SUC n [13]
      proof
        assume SUC n = SUC (ISQRT n) EXP 2 [14];
      qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [LE_REFL]),14;
    qed
      by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "m = SUC(ISQRT n)") SUBST_ALL_TAC),5,12,13;
    SUC (ISQRT n) EXP 2 <= SUC n [15]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM (X_CHOOSE_TAC (parse_term "m:num"))),3,4;
    n < SUC ((ISQRT n + ISQRT n * ISQRT n) + ISQRT n)
    ==> n <
    SUC
    (SUC
    (SUC (((ISQRT n + ISQRT n + ISQRT n * ISQRT n) + ISQRT n) + ISQRT n))) [16]
      by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),3;
    n < (ISQRT n + 1) EXP 2 ==> SUC n < (SUC (ISQRT n) + 1) EXP 2 [17]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXP_2; GSYM ADD1; MULT_CLAUSES; ADD_CLAUSES; LT_SUC]),3,16;
    SUC n < (SUC (ISQRT n) + 1) EXP 2 [18]
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (CONJUNCT2 (SPEC (parse_term "n:num") ISQRT_WORKS))),3,17;
  qed by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),3,15,18;
  ~(?m. SUC n = m EXP 2)
  ==> ISQRT n EXP 2 <= SUC n /\ SUC n < (ISQRT n + 1) EXP 2 [19]
  proof
    assume ~(?m. SUC n = m EXP 2) [20];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC
  [ISQRT_WORKS;
  ARITH_RULE
    (parse_term
       "a <= n /\\ n < b /\\ ~(SUC n = a) /\\ ~(SUC n = b)\n      ==> a <= SUC n /\\ SUC n < b")]),20;
  (if ?m. SUC n = m EXP 2 then SUC (ISQRT n) else ISQRT n) EXP 2 <=
  SUC n /\
  SUC n <
  ((if ?m. SUC n = m EXP 2 then SUC (ISQRT n) else ISQRT n) + 1) EXP 2 [21]
    by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,19;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ISQRT_UNIQUE]),21;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* To allow us to deal with ln(2) numerically using standard conversion.     *)
(* ------------------------------------------------------------------------- *)

let LN_2_COMPOSITION = Miz3_inline.prove
 (`ln(&2) =
   &7 * ln(&1 + inv(&8)) - &2 * ln(&1 + inv(&24)) - &4 * ln(&1 + inv(&80))`,
  ("@binding:100/bertrand.ml:98:4:LN_2_COMPOSITION:0", {miz|ln (&2) =
&7 * ln (&1 + inv (&8)) -
&2 * ln (&1 + inv (&24)) -
&4 * ln (&1 + inv (&80))
proof
  ln (&2) =
  ln
  (((&1 + inv (&8)) pow 7 * inv ((&1 + inv (&24)) pow 2)) *
   inv ((&1 + inv (&80)) pow 4)) [sufficient] by (AP_TERM_TAC THEN CONV_TAC REAL_RAT_REDUCE_CONV);
qed by CONV_TAC
  (GEN_SIMPLIFY_CONV TOP_DEPTH_SQCONV (basic_ss []) 4
     [GSYM LN_POW;
     GSYM LN_MUL;
     GSYM LN_DIV;
     REAL_POW_LT;
     real_div;
     REAL_LT_ADD;
     REAL_LT_MUL;
     REAL_LT_INV_EQ;
     REAL_OF_NUM_LT;
     ARITH]), sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Automatically process any ln(n) to allow us to use standard conversions.  *)
(* ------------------------------------------------------------------------- *)

let LN_N_CONV =
  let pth = Miz3_inline.prove
   (`x = (&1 + inv(&8)) pow n * (x / (&1 + inv(&8)) pow n)`,
    ("@binding:100/bertrand.ml:111:12:__miz3_local_4623:0", {miz|parameter x be real;
parameter n be num;
x = (&1 + inv (&8)) pow n * x / (&1 + inv (&8)) pow n
proof
  ~(&9 / &8 = &0) [sufficient4] by CONV_TAC REAL_RAT_REDUCE_CONV;
  ~((&9 / &8) pow n = &0) [sufficient3] by MATCH_MP_TAC REAL_POW_NZ, sufficient4;
  (&9 / &8) pow n * x / (&9 / &8) pow n = x [sufficient2] by MATCH_MP_TAC REAL_DIV_LMUL, sufficient3;
  x = (&9 / &8) pow n * x / (&9 / &8) pow n [sufficient] by CONV_TAC SYM_CONV, sufficient2;
qed by CONV_TAC REAL_RAT_REDUCE_CONV, sufficient;
|miz}))
  and qth = Miz3_inline.prove
   (`&0 < x
     ==> (ln((&1 + inv(&8)) pow n * x / (&1 + inv(&8)) pow n) =
          &n * ln(&1 + inv(&8)) + ln(&1 + (x / (&1 + inv(&8)) pow n - &1)))`,
    ("@binding:100/bertrand.ml:116:12:__miz3_local_4865:0", {miz|parameter x be real;
parameter n be num;
&0 < x
==> ln ((&1 + inv (&8)) pow n * x / (&1 + inv (&8)) pow n) =
    &n * ln (&1 + inv (&8)) + ln (&1 + x / (&1 + inv (&8)) pow n - &1)
proof
  &0 < x
  ==> ln ((&1 + inv (&8)) pow n * x / (&1 + inv (&8)) pow n) =
      &n * ln (&1 + inv (&8)) + ln (x / (&1 + inv (&8)) pow n) [sufficient] by SIMP_TAC
    [LN_MUL;
    LN_POW;
    REAL_LT_DIV;
    REAL_POW_LT;
    REAL_RAT_REDUCE_CONV `&0 < &1 + inv(&8)`];
qed by REWRITE_TAC [REAL_ARITH `&1 + (x - &1) = x`], sufficient;
|miz}))
  and ln_tm = `ln` and x_tm = `x:real` and n_tm = `n:num` in
  fun tm0 ->
    let ltm,tm = dest_comb tm0 in
    if ltm <> ln_tm then failwith "expected ln(ratconst)" else
    let x = rat_of_term tm in
    let rec dlog n y =
      let y' = y +/ y // num 8 in
      if y' </ x then dlog (n + 1) y' else n in
    let n = dlog 0 (num 1) in
    let th1 = INST [mk_small_numeral n,n_tm; tm,x_tm] pth in
    let th2 = AP_TERM ltm th1 in
    let th3 = PART_MATCH (lhs o rand) qth (rand(concl th2)) in
    let th4 = MP th3 (EQT_ELIM(REAL_RAT_REDUCE_CONV(lhand(concl th3)))) in
    let th5 = TRANS th2 th4 in
    CONV_RULE(funpow 4 RAND_CONV REAL_RAT_REDUCE_CONV) th5;;

(* ------------------------------------------------------------------------- *)
(* Coarser version subtracting off multiples of ln(2) first, then using it.  *)
(* ------------------------------------------------------------------------- *)

let LN_N2_CONV =
  let pth = Miz3_inline.prove
   (`x = &2 pow n * (x / &2 pow n)`,
    ("@binding:100/bertrand.ml:144:12:__miz3_local_6120:0", {miz|parameter x be real;
parameter n be num;
x = &2 pow n * x / &2 pow n
proof
  ~(&2 = &0) [sufficient3] by CONV_TAC REAL_RAT_REDUCE_CONV;
  ~(&2 pow n = &0) [sufficient2] by MATCH_MP_TAC REAL_POW_NZ, sufficient3;
  &2 pow n * x / &2 pow n = x [sufficient] by MATCH_MP_TAC REAL_DIV_LMUL, sufficient2;
qed by CONV_TAC SYM_CONV, sufficient;
|miz}))
  and qth = Miz3_inline.prove
   (`&0 < x
     ==> (ln(&2 pow n * x / &2 pow n) =
          &n * ln(&2) + ln(&1 + (x / &2 pow n - &1)))`,
    ("@binding:100/bertrand.ml:149:12:__miz3_local_6338:0", {miz|parameter x be real;
parameter n be num;
&0 < x
==> ln (&2 pow n * x / &2 pow n) =
    &n * ln (&2) + ln (&1 + x / &2 pow n - &1)
proof
  &0 < x
  ==> ln (&2 pow n * x / &2 pow n) = &n * ln (&2) + ln (x / &2 pow n) [sufficient] by SIMP_TAC
    [LN_MUL;
    LN_POW;
    REAL_LT_DIV;
    REAL_POW_LT;
    REAL_RAT_REDUCE_CONV `&0 < &2`];
qed by REWRITE_TAC [REAL_ARITH `&1 + (x - &1) = x`], sufficient;
|miz}))
  and ln_tm = `ln` and x_tm = `x:real` and n_tm = `n:num` in
  fun tm0 ->
    let ltm,tm = dest_comb tm0 in
    if ltm <> ln_tm then failwith "expected ln(ratconst)" else
    let x = rat_of_term tm in
    let rec dlog n y =
      let y' = y */ num 2 in
      if y' </ x then dlog (n + 1) y' else n in
    let n = dlog 0 (num 1) in
    let th1 = INST [mk_small_numeral n,n_tm; tm,x_tm] pth in
    let th2 = AP_TERM ltm th1 in
    let th3 = PART_MATCH (lhs o rand) qth (rand(concl th2)) in
    let th4 = MP th3 (EQT_ELIM(REAL_RAT_REDUCE_CONV(lhand(concl th3)))) in
    let th5 = TRANS th2 th4 in
    let th6 = CONV_RULE(funpow 4 RAND_CONV REAL_RAT_REDUCE_CONV) th5 in
    let th7 = CONV_RULE (funpow 3 RAND_CONV REAL_RAT_REDUCE_CONV) th6 in
    CONV_RULE(RAND_CONV(ONCE_DEPTH_CONV LN_N_CONV)) th7;;

(* ------------------------------------------------------------------------- *)
(* Lemmas about floor and frac.                                              *)
(* ------------------------------------------------------------------------- *)

let FLOOR_DOUBLE_NUM = Miz3_inline.prove
 (`!n r d.
        d < 2 /\ 0 < r
        ==> &2 * floor(&n / &r) <= floor(&(2 * n + d) / &r) /\
            floor(&(2 * n + d) / &r) <= &2 * floor(&n / &r) + &1`,
  ("@binding:100/bertrand.ml:178:4:FLOOR_DOUBLE_NUM:0", {miz|forall n r d.
    d < 2 /\ 0 < r
    ==> &2 * floor (&n / &r) <= floor (&(2 * n + d) / &r) /\
        floor (&(2 * n + d) / &r) <= &2 * floor (&n / &r) + &1
proof
  let n r d be num;
  assume d < 2 /\ 0 < r [hyp];
  floor (&n / &r) = floor ((&n + &d / &2) / &r) [first]
  proof
    now [first2]
      assume integer (floor (&n / &r)) [hyp2];
      assume floor (&n / &r) <= &n / &r [hyp3];
      assume &n / &r < floor (&n / &r) + &1 [hyp4];
      thus floor (&n / &r) <= (&n + &d / &2) / &r
      proof
        exists y. floor (&n / &r) <= y /\ y <= (&n + &d / &2) / &r [sufficient5]
        proof
          take &n / &r;
          &n / &r <= (&n + &d / &2) / &r [sufficient6] by (REWRITE_TAC [real_div; REAL_ADD_RDISTRIB; REAL_LE_ADDR] THEN SIMP_TAC [REAL_LE_MUL; REAL_POS; REAL_LE_INV_EQ]), hyp, hyp2, hyp3, hyp4;
        qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp3, hyp4, sufficient6;
      qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient5;
    end;
    now [second]
      assume integer (floor (&n / &r)) [hyp5];
      assume floor (&n / &r) <= &n / &r [hyp6];
      assume &n / &r < floor (&n / &r) + &1 [hyp7];
      thus (&n + &d / &2) / &r < floor (&n / &r) + &1
      proof
        &d / &2 < &1 [sufficient10] by ASM_SIMP_TAC [REAL_LT_LDIV_EQ; REAL_MUL_LID; REAL_OF_NUM_LT; ARITH], hyp;
        &n + &1 <= (floor (&n / &r) + &1) * &r
        ==> &n + &d / &2 < (floor (&n / &r) + &1) * &r [sufficient9] by MATCH_MP_TAC (REAL_ARITH `b < a ==> n + a <= c ==> n + b < c`), sufficient10;
        &n < (floor (&n / &r) + &1) * &r
        ==> &n + &d / &2 < (floor (&n / &r) + &1) * &r [sufficient8] by SIMP_TAC [REAL_LT_INTEGERS; FLOOR; INTEGER_CLOSED], hyp, hyp5, hyp6, sufficient9;
        &n / &r < floor (&n / &r) + &1
        ==> (&n + &d / &2) / &r < floor (&n / &r) + &1 [sufficient7] by ASM_SIMP_TAC [REAL_LT_LDIV_EQ; REAL_OF_NUM_LT], hyp, hyp5, hyp6, sufficient8;
      qed by MATCH_MP_TAC, sufficient7, hyp7;
    end;
    integer (floor (&n / &r)) /\
    floor (&n / &r) <= &n / &r /\
    &n / &r < floor (&n / &r) + &1
    ==> floor (&n / &r) <= (&n + &d / &2) / &r /\
        (&n + &d / &2) / &r < floor (&n / &r) + &1 [sufficient4] by REPEAT STRIP_TAC, hyp, first2, second;
    integer (floor (&n / &r)) /\
    floor (&n / &r) <= &n / &r /\
    &n / &r < floor (&n / &r) + &1
    ==> integer (floor (&n / &r)) /\
        floor (&n / &r) <= (&n + &d / &2) / &r /\
        (&n + &d / &2) / &r < floor (&n / &r) + &1 [sufficient3] by SIMP_TAC [], hyp, sufficient4;
    integer (floor (&n / &r)) /\
    floor (&n / &r) <= (&n + &d / &2) / &r /\
    (&n + &d / &2) / &r < floor (&n / &r) + &1 [sufficient2] by MP_TAC (SPEC `&n / &r` FLOOR), hyp, sufficient3;
    floor ((&n + &d / &2) / &r) = floor (&n / &r) [sufficient] by REWRITE_TAC [GSYM FLOOR_UNIQUE], sufficient2;
  qed by CONV_TAC SYM_CONV, hyp, sufficient;
  &2 * floor ((&n + &d / &2) / &r) <= floor (&(2 * n + d) / &r) /\
  floor (&(2 * n + d) / &r) <= &2 * floor ((&n + &d / &2) / &r) + &1 [second2]
  proof
    &2 * &n + &d = &2 * (&n + &d / &2) [first3] by SIMP_TAC [REAL_ADD_LDISTRIB; REAL_DIV_LMUL; REAL_OF_NUM_EQ; ARITH_EQ];
    &2 * floor ((&n + &d / &2) / &r) <= floor ((&2 * (&n + &d / &2)) / &r) /\
    floor ((&2 * (&n + &d / &2)) / &r) <=
    &2 * floor ((&n + &d / &2) / &r) + &1 [second3] by (REWRITE_TAC [GSYM REAL_ADD_LDISTRIB; GSYM REAL_MUL_ASSOC; real_div] THEN REWRITE_TAC [GSYM real_div; FLOOR_DOUBLE]), hyp;
    &2 * floor ((&n + &d / &2) / &r) <= floor ((&2 * &n + &d) / &r) /\
    floor ((&2 * &n + &d) / &r) <= &2 * floor ((&n + &d / &2) / &r) + &1 [sufficient11] by SUBGOAL_THEN `&2 * &n + &d = &2 * (&n + &d / &2)` SUBST1_TAC, hyp, first3, second3;
  qed by REWRITE_TAC [GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL], sufficient11;
qed by SUBGOAL_THEN `floor(&n / &r) = floor((&n + &d / &2) / &r)`
  SUBST1_TAC, hyp, first, second2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Range bounds on ln(n!).                                                   *)
(* ------------------------------------------------------------------------- *)

let LN_FACT = Miz3_inline.prove
 (`!n. ln(&(FACT n)) = sum(1,n) (\d. ln(&d))`,
  ("@binding:100/bertrand.ml:209:4:LN_FACT:0", {miz|forall n. ln (&(FACT n)) = sum (1,n) (\d. ln (&d))
proof
  ln (&(FACT 0)) = sum (1,0) (\d. ln (&d)) [base] by REWRITE_TAC [FACT; sum; LN_1];
  now [step]
    let n be num;
    assume ln (&(FACT n)) = sum (1,n) (\d. ln (&d)) [hyp];
    thus ln (&(FACT (SUC n))) = sum (1,SUC n) (\d. ln (&d))
    proof
      ln (&(SUC n)) + ln (&(FACT n)) =
      sum (1,n) (\d. ln (&d)) + ln (&(1 + n)) [sufficient2] by (ASM_REWRITE_TAC [ADD1] THEN REWRITE_TAC [ADD_AC; REAL_ADD_AC]), hyp;
      ln (&(SUC n * FACT n)) = sum (1,n) (\d. ln (&d)) + ln (&(1 + n)) [sufficient] by SIMP_TAC [GSYM REAL_OF_NUM_MUL; LN_MUL; REAL_OF_NUM_LT; FACT_LT; LT_0], hyp, sufficient2;
    qed by REWRITE_TAC [FACT; sum; LN_1], sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let LN_FACT_BOUNDS = Miz3_inline.prove
 (`!n. ~(n = 0) ==> abs(ln(&(FACT n)) - (&n * ln(&n) - &n)) <= &1 + ln(&n)`,
  ("@binding:100/bertrand.ml:215:4:LN_FACT_BOUNDS:0", {miz|!n. (~(n = 0) ==> abs (ln (&(FACT n)) - (&n * ln (&n) - &n)) <= &1 + ln (&n))
proof
  forall n.
      ~(n = 0)
      ==> (exists z.
               &n < z /\
               z < &(n + 1) /\
               &(n + 1) * ln (&(n + 1)) - &n * ln (&n) = ln z + &1) [first]
  proof
    let n be num;
    assume ~(n = 0) [hyp];
    forall x.
        &n <= x /\ x <= &n + &1 ==> ((\x. x * ln x) diffl ln x + &1) x [sufficient6]
    proof
      let x be real;
      assume &n <= x /\ x <= &n + &1 [hyp2];
      exists y. &0 < y /\ y <= x [sufficient10]
      proof
        take &n;
        ~(n = 0) ==> 0 < n [sufficient12] by ARITH_TAC, hyp2;
        0 < n [sufficient11] by MATCH_MP_TAC, sufficient12, hyp;
      qed by ASM_REWRITE_TAC [REAL_OF_NUM_LT], hyp, hyp2, sufficient11;
      &0 < x [sufficient9] by MATCH_MP_TAC REAL_LTE_TRANS, sufficient10;
      (&0 < x ==> ((\x. x * ln x) diffl ln x + &1) x)
      ==> ((\x. x * ln x) diffl ln x + &1) x [sufficient8] by DISCH_THEN MATCH_MP_TAC, hyp, hyp2, sufficient9;
      (&0 < x ==> ((\x. x * ln x) diffl &1 * ln x + (inv x * &1) * x) x)
      ==> ((\x. x * ln x) diffl ln x + &1) x [sufficient7] by SIMP_TAC [REAL_MUL_LID; REAL_MUL_RID; REAL_MUL_LINV; REAL_LT_IMP_NZ], hyp, hyp2, sufficient8;
    qed by MP_TAC (SPEC `x:real` (DIFF_CONV `\x. x * ln(x)`)), hyp, hyp2, sufficient7;
    &n < &n + &1 /\
    (forall x.
         &n <= x /\ x <= &n + &1 ==> ((\x. x * ln x) diffl ln x + &1) x) [sufficient5] by REWRITE_TAC [REAL_ARITH `a < a + &1`], sufficient6;
    (&n < &n + &1 /\
     (forall x.
          &n <= x /\ x <= &n + &1 ==> ((\x. x * ln x) diffl ln x + &1) x)
     ==> (exists z.
              &n < z /\
              z < &n + &1 /\
              (&n + &1) * ln (&n + &1) - &n * ln (&n) = ln z + &1))
    ==> (exists z.
             &n < z /\
             z < &n + &1 /\
             (&n + &1) * ln (&n + &1) - &n * ln (&n) = ln z + &1) [sufficient4] by DISCH_THEN MATCH_MP_TAC, hyp, sufficient5;
    (&n < &n + &1 /\
     (forall x.
          &n <= x /\ x <= &n + &1 ==> ((\x. x * ln x) diffl ln x + &1) x)
     ==> (exists z.
              &n < z /\
              z < &n + &1 /\
              (&n + &1) * ln (&n + &1) - &n * ln (&n) = &1 * (ln z + &1)))
    ==> (exists z.
             &n < z /\
             z < &n + &1 /\
             (&n + &1) * ln (&n + &1) - &n * ln (&n) = ln z + &1) [sufficient3] by REWRITE_TAC [REAL_MUL_LID], sufficient4;
    (&n < &n + &1 /\
     (forall x.
          &n <= x /\ x <= &n + &1 ==> ((\x. x * ln x) diffl ln x + &1) x)
     ==> (exists z.
              &n < z /\
              z < &n + &1 /\
              (&n + &1) * ln (&n + &1) - &n * ln (&n) =
              ((&n + &1) - &n) * (ln z + &1)))
    ==> (exists z.
             &n < z /\
             z < &n + &1 /\
             (&n + &1) * ln (&n + &1) - &n * ln (&n) = ln z + &1) [sufficient2] by REWRITE_TAC [REAL_ARITH `(n + &1) - n = &1`], sufficient3;
    (&n < &(n + 1) /\
     (forall x.
          &n <= x /\ x <= &(n + 1)
          ==> ((\x. x * ln x) diffl (\x. ln x + &1) x) x)
     ==> (exists z.
              &n < z /\
              z < &(n + 1) /\
              (\x. x * ln x) (&(n + 1)) - (\x. x * ln x) (&n) =
              (&(n + 1) - &n) * (\x. ln x + &1) z))
    ==> (exists z.
             &n < z /\
             z < &(n + 1) /\
             &(n + 1) * ln (&(n + 1)) - &n * ln (&n) = ln z + &1) [sufficient] by REWRITE_TAC [GSYM REAL_OF_NUM_ADD], sufficient2;
  qed by MP_TAC
    (SPECL
       [`\x. x * ln(x)`;
       `\x. ln(x) + &1`;
       `&n`;
       `&(n + 1)`] MVT_ALT), hyp, sufficient;
  (forall n.
       ~(n = 0)
       ==> (exists z.
                &n < z /\
                z < &(n + 1) /\
                &(n + 1) * ln (&(n + 1)) - &n * ln (&n) = ln z + &1))
  ==> (forall n.
           ~(n = 0)
           ==> abs (ln (&(FACT n)) - (&n * ln (&n) - &n)) <= &1 + ln (&n)) [second]
  proof
    (exists z.
         forall n.
             ~(n = 0)
             ==> &n < z n /\
                 z n < &(n + 1) /\
                 &(n + 1) * ln (&(n + 1)) - &n * ln (&n) = ln (z n) + &1)
    ==> (forall n.
             ~(n = 0)
             ==> abs (ln (&(FACT n)) - (&n * ln (&n) - &n)) <= &1 + ln (&n)) [sufficient13]
    proof
      assume exists z.
          forall n.
              ~(n = 0)
              ==> &n < z n /\
                  z n < &(n + 1) /\
                  &(n + 1) * ln (&(n + 1)) - &n * ln (&n) = ln (z n) + &1 [given];
      consider k such that forall n.
          ~(n = 0)
          ==> &n < k n /\
              k n < &(n + 1) /\
              &(n + 1) * ln (&(n + 1)) - &n * ln (&n) = ln (k n) + &1 [given_fact] by MESON_TAC, given;
      forall n. &(n + 1) * ln (&(n + 1)) = sum (1,n) (\i. ln (k i) + &1) [first2]
      proof
        &(0 + 1) * ln (&(0 + 1)) = sum (1,0) (\i. ln (k i) + &1) [base] by REWRITE_TAC [sum; ADD_CLAUSES; LN_1; REAL_MUL_RZERO];
        now [step]
          let n be num;
          assume &(n + 1) * ln (&(n + 1)) = sum (1,n) (\i. ln (k i) + &1) [hyp3];
          thus &(SUC n + 1) * ln (&(SUC n + 1)) = sum (1,SUC n) (\i. ln (k i) + &1)
          proof
            ~(n + 1 = 0)
            ==> &(n + 1) < k (n + 1) /\
                k (n + 1) < &((n + 1) + 1) /\
                &((n + 1) + 1) * ln (&((n + 1) + 1)) - &(n + 1) * ln (&(n + 1)) =
                ln (k (n + 1)) + &1 [fact] by SPEC `n + 1`, given_fact;
            &(n + 1) * ln (&(n + 1)) + ln (k (n + 1)) + &1 =
            sum (1,n) (\i. ln (k i) + &1) + ln (k (1 + n)) + &1 [sufficient20] by (ASM_REWRITE_TAC [] THEN REWRITE_TAC [ADD_AC]), hyp3;
            &(n + 2) * ln (&(n + 2)) =
            &(n + 1) * ln (&(n + 1)) + ln (k (n + 1)) + &1
            ==> &(n + 2) * ln (&(n + 2)) =
                sum (1,n) (\i. ln (k i) + &1) + ln (k (1 + n)) + &1 [sufficient19] by DISCH_THEN SUBST1_TAC, hyp3, sufficient20;
            &(n + 2) * ln (&(n + 2)) - &(n + 1) * ln (&(n + 1)) =
            ln (k (n + 1)) + &1
            ==> &(n + 2) * ln (&(n + 2)) =
                sum (1,n) (\i. ln (k i) + &1) + ln (k (1 + n)) + &1 [sufficient18] by REWRITE_TAC [REAL_ARITH `(a - b = c) <=> (a = b + c)`], sufficient19;
            &(n + 1) < k (n + 1) /\
            k (n + 1) < &(n + 2) /\
            &(n + 2) * ln (&(n + 2)) - &(n + 1) * ln (&(n + 1)) =
            ln (k (n + 1)) + &1
            ==> &(n + 2) * ln (&(n + 2)) =
                sum (1,n) (\i. ln (k i) + &1) + ln (k (1 + n)) + &1 [sufficient17] by DISCH_THEN ((o) ((o) MP_TAC last) CONJUNCTS), hyp3, sufficient18;
            &(n + 1) < k (n + 1) /\
            k (n + 1) < &((n + 1) + 1) /\
            &((n + 1) + 1) * ln (&((n + 1) + 1)) - &(n + 1) * ln (&(n + 1)) =
            ln (k (n + 1)) + &1
            ==> &(SUC (n + 1)) * ln (&(SUC (n + 1))) =
                sum (1,n) (\i. ln (k i) + &1) + ln (k (1 + n)) + &1 [sufficient16] by REWRITE_TAC
              [ARITH_RULE `(n + 1) + 1 = n + 2`;
              ARITH_RULE `SUC(n + 1) = n + 2`], sufficient17;
            (~(n + 1 = 0)
             ==> &(n + 1) < k (n + 1) /\
                 k (n + 1) < &((n + 1) + 1) /\
                 &((n + 1) + 1) * ln (&((n + 1) + 1)) - &(n + 1) * ln (&(n + 1)) =
                 ln (k (n + 1)) + &1)
            ==> &(SUC (n + 1)) * ln (&(SUC (n + 1))) =
                sum (1,n) (\i. ln (k i) + &1) + ln (k (1 + n)) + &1 [sufficient15] by REWRITE_TAC [ADD_EQ_0; ARITH_EQ], sufficient16;
            &(SUC (n + 1)) * ln (&(SUC (n + 1))) =
            sum (1,n) (\i. ln (k i) + &1) + ln (k (1 + n)) + &1 [sufficient14] by MATCH_MP_TAC, sufficient15, fact;
          qed by REWRITE_TAC [sum; ADD_CLAUSES; LN_1; REAL_MUL_RZERO], sufficient14;
        end;
      qed by INDUCT_TAC, base, step;
      (forall n. &(n + 1) * ln (&(n + 1)) = sum (1,n) (\i. ln (k i) + &1))
      ==> (forall n.
               ~(n = 0)
               ==> abs (ln (&(FACT n)) - (&n * ln (&n) - &n)) <= &1 + ln (&n)) [second2]
      proof
        (forall n. sum (1,n) (\i. ln (k i)) = &(n + 1) * ln (&(n + 1)) - &n)
        ==> (forall n.
                 ~(n = 0)
                 ==> abs (ln (&(FACT n)) - (&n * ln (&n) - &n)) <= &1 + ln (&n)) [sufficient24]
        proof
          assume forall n. sum (1,n) (\i. ln (k i)) = &(n + 1) * ln (&(n + 1)) - &n [hyp4];
          forall n.
              abs
              (sum (1,n + 1) (\i. ln (&i)) -
               (&(n + 1) * ln (&(n + 1)) - &(n + 1))) <=
              &1 + ln (&(n + 1)) [fact2]
          proof
            let n be num;
            sum (1,n + 1) (\i. ln (&i)) = sum (1,n) (\i. ln (&(i + 1))) [first3]
            proof
              sum (0 + 1,n + 1) (\i. ln (&i)) = sum (0,1 + n) (\i. ln (&(i + 1))) [sufficient30] by REWRITE_TAC [SUM_REINDEX; ADD_AC];
              sum (1,n + 1) (\i. ln (&i)) = sum (0,1 + n) (\i. ln (&(i + 1))) [sufficient29] by GEN_REWRITE_TAC (funpow 3 LAND_CONV)
                [SYM (NUM_REDUCE_CONV `0 + 1`)], given_fact, hyp4, sufficient30;
              sum (1,n + 1) (\i. ln (&i)) =
              sum (0,1 + n) (\i. ln (&(i + 1))) - sum (0,1) (\i. ln (&(i + 1))) [sufficient28] by REWRITE_TAC [SUM_1; ADD_CLAUSES; LN_1; REAL_SUB_RZERO], sufficient29;
            qed by GEN_REWRITE_TAC RAND_CONV [SUM_DIFF], given_fact, hyp4, sufficient28;
            abs (sum (1,n) (\i. ln (&(i + 1))) - sum (1,n) (\i. ln (k i))) <=
            ln (&(n + 1)) [second3]
            proof
              exists y.
                  abs (sum (1,n) (\n. ln (&(n + 1)) - ln (k n))) <= y /\
                  y <= ln (&(n + 1)) [sufficient32]
              proof
                take sum (1,n) (\n. abs (ln (&(n + 1)) - ln (k n)));
                exists y.
                    sum (1,n) (\n. abs (ln (&(n + 1)) - ln (k n))) <= y /\
                    y <= ln (&(n + 1)) [sufficient34]
                proof
                  take sum (1,n) (\i. ln (&(i + 1)) - ln (&i));
                  thus sum (1,n) (\n. abs (ln (&(n + 1)) - ln (k n))) <=
                  sum (1,n) (\i. ln (&(i + 1)) - ln (&i))
                  proof
                    forall r.
                        1 <= r /\ r < n + 1
                        ==> (\n. abs (ln (&(n + 1)) - ln (k n))) r <=
                            (\i. ln (&(i + 1)) - ln (&i)) r [sufficient41]
                    proof
                      let r be num;
                      assume 1 <= r /\ r < n + 1 [hyp6];
                      &0 < &r /\ &r < k r /\ k r < &(r + 1) [first4] by ASM_SIMP_TAC
                        [REAL_OF_NUM_LT;
                        ARITH_RULE `0 < r <=> 1 <= r`;
                        ARITH_RULE `~(r = 0) <=> 1 <= r`], given_fact, hyp6;
                      &0 < &r /\ &r < k r /\ k r < &(r + 1)
                      ==> ln (&r) < ln (k r) /\ ln (k r) < ln (&(r + 1)) [second4] by MESON_TAC [LN_MONO_LT; REAL_LT_TRANS], given_fact, hyp4, hyp6;
                      ln (&r) < ln (k r) /\ ln (k r) < ln (&(r + 1)) [sufficient43] by SUBGOAL_THEN `&0 < &r /\ &r < k r /\ k r < &(r + 1)` MP_TAC, given_fact, hyp4, hyp6, first4, second4;
                      abs (ln (&(r + 1)) - ln (k r)) <= ln (&(r + 1)) - ln (&r) [sufficient42] by MATCH_MP_TAC
                        (REAL_ARITH `a < b /\ b < c ==> abs(c - b) <= c - a`), sufficient43;
                    qed by REWRITE_TAC [], sufficient42;
                  qed by MATCH_MP_TAC SUM_LE, sufficient41;
                  thus sum (1,n) (\i. ln (&(i + 1)) - ln (&i)) <= ln (&(n + 1))
                  proof
                    (((real_le :real->real->bool)
                      (((real_sub :real->real->real)
                        (((real_sub :real->real->real)
                          (((real_add :real->real->real)
                            (((psum :num#num->(num->real)->real)
                              ((((,) :num->num->num#num) ((NUMERAL :num->num) (_0 :num)))
                               ((((+) :num->num->num)
                                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                                (n :num))))
                             (\(_201631 :num).
                              ((ln :real->real) ((real_of_num :num->real) (_201631 :num))))))
                           ((ln :real->real)
                            ((real_of_num :num->real)
                             ((((+) :num->num->num)
                               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                              (n :num))))))
                         ((ln :real->real)
                          ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))))
                       (((real_sub :real->real->real)
                         (((psum :num#num->(num->real)->real)
                           ((((,) :num->num->num#num) ((NUMERAL :num->num) (_0 :num)))
                            ((((+) :num->num->num)
                              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (n :num))))
                          (\(i :num).
                           ((ln :real->real) ((real_of_num :num->real) (i :num))))))
                        ((ln :real->real)
                         ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))))
                     ((ln :real->real)
                      ((real_of_num :num->real)
                       ((((+) :num->num->num) (n :num))
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))) [sufficient40] by REWRITE_TAC [ADD_AC; REAL_ARITH `(a + b) - c - (a - c) = b`; REAL_LE_REFL];
                    (((real_le :real->real->bool)
                      (((real_sub :real->real->real)
                        (((real_sub :real->real->real)
                          (((psum :num#num->(num->real)->real)
                            ((((,) :num->num->num#num) ((NUMERAL :num->num) (_0 :num)))
                             ((SUC :num->num)
                              ((((+) :num->num->num)
                                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                               (n :num)))))
                           (\(_201631 :num).
                            ((ln :real->real) ((real_of_num :num->real) (_201631 :num))))))
                         ((ln :real->real)
                          ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))))
                       (((real_sub :real->real->real)
                         (((psum :num#num->(num->real)->real)
                           ((((,) :num->num->num#num) ((NUMERAL :num->num) (_0 :num)))
                            ((((+) :num->num->num)
                              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (n :num))))
                          (\(i :num).
                           ((ln :real->real) ((real_of_num :num->real) (i :num))))))
                        ((ln :real->real)
                         ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))))
                     ((ln :real->real)
                      ((real_of_num :num->real)
                       ((((+) :num->num->num) (n :num))
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))) [sufficient39] by REWRITE_TAC [sum; ADD_CLAUSES], sufficient40;
                    (((real_le :real->real->bool)
                      (((real_sub :real->real->real)
                        (((real_sub :real->real->real)
                          (((psum :num#num->(num->real)->real)
                            ((((,) :num->num->num#num) ((NUMERAL :num->num) (_0 :num)))
                             ((((+) :num->num->num)
                               ((NUMERAL :num->num)
                                ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))) (n :num))))
                           (\(_201631 :num).
                            ((ln :real->real) ((real_of_num :num->real) (_201631 :num))))))
                         ((ln :real->real)
                          ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))))
                       (((real_sub :real->real->real)
                         (((psum :num#num->(num->real)->real)
                           ((((,) :num->num->num#num) ((NUMERAL :num->num) (_0 :num)))
                            ((((+) :num->num->num)
                              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (n :num))))
                          (\(i :num).
                           ((ln :real->real) ((real_of_num :num->real) (i :num))))))
                        ((ln :real->real)
                         ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))))
                     ((ln :real->real)
                      ((real_of_num :num->real)
                       ((((+) :num->num->num) (n :num))
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))) [sufficient38] by ONCE_REWRITE_TAC [ARITH_RULE `2 + n = SUC(1 + n)`], sufficient39;
                    (((real_le :real->real->bool)
                      (((real_sub :real->real->real)
                        (((real_sub :real->real->real)
                          (((psum :num#num->(num->real)->real)
                            ((((,) :num->num->num#num) ((NUMERAL :num->num) (_0 :num)))
                             ((((+) :num->num->num)
                               ((((+) :num->num->num)
                                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                              (n :num))))
                           (\(_201631 :num).
                            ((ln :real->real) ((real_of_num :num->real) (_201631 :num))))))
                         (((psum :num#num->(num->real)->real)
                           ((((,) :num->num->num#num) ((NUMERAL :num->num) (_0 :num)))
                            ((((+) :num->num->num)
                              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                          (\(_201631 :num).
                           ((ln :real->real) ((real_of_num :num->real) (_201631 :num)))))))
                       (((real_sub :real->real->real)
                         (((psum :num#num->(num->real)->real)
                           ((((,) :num->num->num#num) ((NUMERAL :num->num) (_0 :num)))
                            ((((+) :num->num->num)
                              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (n :num))))
                          (\(i :num).
                           ((ln :real->real) ((real_of_num :num->real) (i :num))))))
                        (((psum :num#num->(num->real)->real)
                          ((((,) :num->num->num#num) ((NUMERAL :num->num) (_0 :num)))
                           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                         (\(i :num).
                          ((ln :real->real) ((real_of_num :num->real) (i :num))))))))
                     ((ln :real->real)
                      ((real_of_num :num->real)
                       ((((+) :num->num->num) (n :num))
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))) [sufficient37] by REWRITE_TAC [ARITH; SUM_2; SUM_1; LN_1; REAL_ADD_RID], sufficient38;
                    (((real_le :real->real->bool)
                      (((real_sub :real->real->real)
                        (((psum :num#num->(num->real)->real)
                          ((((,) :num->num->num#num)
                            ((((+) :num->num->num)
                              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))) (n :num)))
                         (\(_201631 :num).
                          ((ln :real->real) ((real_of_num :num->real) (_201631 :num))))))
                       (((psum :num#num->(num->real)->real)
                         ((((,) :num->num->num#num)
                           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (n :num)))
                        (\(i :num). ((ln :real->real) ((real_of_num :num->real) (i :num)))))))
                     ((ln :real->real)
                      ((real_of_num :num->real)
                       ((((+) :num->num->num) (n :num))
                        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))) [sufficient36] by ONCE_REWRITE_TAC [SUM_DIFF], sufficient37;
                    sum (1,n) (\i. ln (&(i + 1))) - sum (1,n) (\i. ln (&i)) <=
                    ln (&(n + 1)) [sufficient35] by REWRITE_TAC
                      [GSYM
                         (SPECL [`f:num->real`; `m:num`; `1`]
                            SUM_REINDEX)], sufficient36;
                  qed by REWRITE_TAC [SUM_SUB], sufficient35;
                end;
                sum (1,n) (\n. abs (ln (&(n + 1)) - ln (k n))) <= ln (&(n + 1)) [sufficient33] by MATCH_MP_TAC REAL_LE_TRANS, sufficient34;
              qed by REWRITE_TAC [ABS_SUM], sufficient33;
              abs (sum (1,n) (\n. ln (&(n + 1)) - ln (k n))) <= ln (&(n + 1)) [sufficient31] by MATCH_MP_TAC REAL_LE_TRANS, sufficient32;
            qed by REWRITE_TAC [GSYM SUM_SUB], sufficient31;
            abs (sum (1,n + 1) (\i. ln (&i)) - sum (1,n) (\i. ln (k i))) <=
            ln (&(n + 1)) [sufficient27] by SUBGOAL_THEN
              `sum(1,n + 1) (\i. ln (&i)) = sum(1,n) (\i. ln(&(i + 1)))`
              SUBST1_TAC, given_fact, hyp4, first3, second3;
            abs (sum (1,n + 1) (\i. ln (&i)) - (&(n + 1) * ln (&(n + 1)) - &n)) <=
            ln (&(n + 1)) [sufficient26] by FIRST_ASSUM
              (fun th ->
                 GEN_REWRITE_TAC ((o) ((o) LAND_CONV RAND_CONV) RAND_CONV) [GSYM th]), given_fact, hyp4, sufficient27;
            abs
            (sum (1,n + 1) (\i. ln (&i)) - (&(n + 1) * ln (&(n + 1)) - (&n + &1))) <=
            &1 + ln (&(n + 1)) [sufficient25] by MATCH_MP_TAC
              (REAL_ARITH
                 `abs(x - (y - z)) <= a ==> abs(x - (y - (z + &1))) <= &1 + a`), sufficient26;
          qed by GEN_REWRITE_TAC ((o) LAND_CONV (funpow 3 RAND_CONV)) [GSYM REAL_OF_NUM_ADD], given_fact, hyp4, sufficient25;
          ~(0 = 0) ==> abs (ln (&(FACT 0)) - (&0 * ln (&0) - &0)) <= &1 + ln (&0) [base2] by REWRITE_TAC [NOT_SUC];
          now [step2]
            let n be num;
            assume ~(n = 0) ==> abs (ln (&(FACT n)) - (&n * ln (&n) - &n)) <= &1 + ln (&n) [hyp5];
            thus ~(SUC n = 0)
            ==> abs (ln (&(FACT (SUC n))) - (&(SUC n) * ln (&(SUC n)) - &(SUC n))) <=
                &1 + ln (&(SUC n)) by (REWRITE_TAC [NOT_SUC] THEN ASM_REWRITE_TAC [ADD1; LN_FACT]), given_fact, hyp4, fact2, hyp5;
          end;
        qed by INDUCT_TAC, base2, step2;
        (forall n.
             &(n + 1) * ln (&(n + 1)) = sum (1,n) (\i. ln (k i)) + &n * &1)
        ==> (forall n.
                 ~(n = 0)
                 ==> abs (ln (&(FACT n)) - (&n * ln (&n) - &n)) <= &1 + ln (&n)) [sufficient23] by ONCE_REWRITE_TAC [REAL_ARITH `(a = b + c * &1) <=> (b = a - c)`], sufficient24;
        (forall n.
             &(n + 1) * ln (&(n + 1)) =
             sum (1,n) (\i. ln (k i)) + sum (SUC 0,n) (\i. &1))
        ==> (forall n.
                 ~(n = 0)
                 ==> abs (ln (&(FACT n)) - (&n * ln (&n) - &n)) <= &1 + ln (&n)) [sufficient22] by REWRITE_TAC [ADD1; SUM_REINDEX; SUM_CONST], sufficient23;
        (forall n.
             &(n + 1) * ln (&(n + 1)) =
             sum (1,n) (\i. ln (k i)) + sum (1,n) (\i. &1))
        ==> (forall n.
                 ~(n = 0)
                 ==> abs (ln (&(FACT n)) - (&n * ln (&n) - &n)) <= &1 + ln (&n)) [sufficient21] by CONV_TAC
          (LAND_CONV
             (BINDER_CONV (RAND_CONV (RAND_CONV (LAND_CONV (LAND_CONV num_CONV)))))), given_fact, sufficient22;
      qed by REWRITE_TAC [SUM_ADD], sufficient21;
    qed by SUBGOAL_THEN
      `!n. &(n + 1) * ln(&(n + 1)) = sum(1,n) (\i. ln(k i) + &1)`
      MP_TAC, given_fact, first2, second2;
  qed by REWRITE_TAC [RIGHT_IMP_EXISTS_THM; SKOLEM_THM], sufficient13;
qed by SUBGOAL_THEN
  `!n. ~(n = 0)
        ==> ?z. &n < z /\ z < &(n + 1) /\
                (&(n + 1) * ln(&(n + 1)) - &n * ln(&n) = ln(z) + &1)`
  MP_TAC, first, second;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Some extra number-theoretic odds and ends are useful.                     *)
(* ------------------------------------------------------------------------- *)

let primepow = new_definition
  `primepow q <=> ?p k. 1 <= k /\ prime p /\ (q = p EXP k)`;;

let aprimedivisor = new_definition
  `aprimedivisor q = @p. prime p /\ p divides q`;;

let PRIMEPOW_GE_2 = Miz3_inline.prove
 (`!q. primepow q ==> 2 <= q`,
  ("@binding:100/bertrand.ml:313:4:PRIMEPOW_GE_2:0", {miz|forall q. primepow q ==> 2 <= q
proof
  forall q p k. 1 <= k /\ prime p /\ q = p EXP k ==> 2 <= q [sufficient]
  proof
    let q p k be num;
    now [sufficient2]
      assume 1 <= k [hyp];
      assume prime p [hyp2];
      thus q = p EXP k ==> 2 <= q
      proof
        exists n. 2 <= n /\ n <= p EXP k [sufficient4]
        proof
          take p;
          if p = 0 then 1 = 0 ==> k = 0 else p = 1 \/ 1 <= k [sufficient7]
          proof
            cases;
            suppose p = 0 [case_hyp];
            qed by ASM_REWRITE_TAC [ARITH], case_hyp;
            suppose ~(p = 0) [case_hyp2];
            qed by ASM_REWRITE_TAC [ARITH], hyp, case_hyp2;
          end;
          p EXP 1 <= p EXP k [sufficient6] by REWRITE_TAC [LE_EXP], sufficient7;
          p <= p EXP k [sufficient5] by GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1], hyp, hyp2, sufficient6;
        qed by ASM_SIMP_TAC [PRIME_GE_2], hyp, hyp2, sufficient5;
        2 <= p EXP k [sufficient3] by MATCH_MP_TAC LE_TRANS, sufficient4;
      qed by DISCH_THEN SUBST1_TAC, hyp, hyp2, sufficient3;
    end;
  qed by REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)), sufficient2;
qed by REWRITE_TAC [primepow; LEFT_IMP_EXISTS_THM], sufficient;
|miz}));;

let PRIMEPOW_0 = Miz3_inline.prove
 (`~(primepow 0)`,
  ("@binding:100/bertrand.ml:322:4:PRIMEPOW_0:0", {miz|~primepow 0 by MESON_TAC [NUM_REDUCE_CONV `2 <= 0`; PRIMEPOW_GE_2];
|miz}));;

let APRIMEDIVISOR_PRIMEPOW = Miz3_inline.prove
 (`!p k. prime p /\ 1 <= k ==> (aprimedivisor(p EXP k) = p)`,
  ("@binding:100/bertrand.ml:326:4:APRIMEDIVISOR_PRIMEPOW:0", {miz|forall p k. prime p /\ 1 <= k ==> aprimedivisor (p EXP k) = p
proof
  let p k be num;
  assume prime p /\ 1 <= k [hyp];
  prime p [part] by MESON_TAC, hyp;
  1 <= k [part2] by MESON_TAC, hyp;
  now [sufficient4]
    let q be num;
    thus prime q /\ q divides p EXP k <=> q = p
    proof
      prime q /\ q divides p EXP SUC (k - 1) <=> q = p [sufficient5] by (REWRITE_TAC [EXP] THEN ASM_MESON_TAC
        [DIVIDES_REFL; DIVIDES_RMUL; PRIME_DIVEXP; PRIME_DIVPROD; prime; PRIME_1]), part, part2;
    qed by FIRST_ASSUM
      ((o) SUBST1_TAC
         (MATCH_MP (ARITH_RULE `1 <= k ==> (k = SUC(k - 1))`))), part, part2, sufficient5;
  end;
  forall y. prime y /\ y divides p EXP k <=> y = p [sufficient3] by X_GEN_TAC `q:num`, part, part2, sufficient4;
  forall y. (\p'. prime p' /\ p' divides p EXP k) y <=> y = p [sufficient2] by REWRITE_TAC [], sufficient3;
  (@p'. prime p' /\ p' divides p EXP k) = p [sufficient] by MATCH_MP_TAC SELECT_UNIQUE, sufficient2;
qed by REWRITE_TAC [aprimedivisor], sufficient;
|miz}));;

let APRIMEDIVISOR = Miz3_inline.prove
 (`!n. ~(n = 1) ==> prime(aprimedivisor n) /\ (aprimedivisor n) divides n`,
  ("@binding:100/bertrand.ml:337:4:APRIMEDIVISOR:0", {miz|!n. (~(n = 1) ==> prime (aprimedivisor n) /\ aprimedivisor n divides n)
proof
  let n be num;
  assume ~(n = 1) [hyp];
  prime (@p. prime p /\ p divides n) /\
  (@p. prime p /\ p divides n) divides n [sufficient] by (CONV_TAC SELECT_CONV THEN ASM_SIMP_TAC [PRIME_FACTOR]), hyp;
qed by REWRITE_TAC [aprimedivisor], sufficient;
|miz}));;

let BIG_POWER_LEMMA = Miz3_inline.prove
 (`!m n. 2 <= m ==> ?k. n <= m EXP k`,
  ("@binding:100/bertrand.ml:342:4:BIG_POWER_LEMMA:0", {miz|forall m n. 2 <= m ==> (exists k. n <= m EXP k)
proof
  let m n be num;
  assume 2 <= m [hyp];
  take SUC n;
  exists n'. n <= n' /\ n' <= m EXP SUC n [sufficient]
  proof
    take 2 EXP SUC n;
    0 <= 2 EXP SUC 0 [base] by REWRITE_TAC [EXP; ARITH];
    now [step]
      let n be num;
      assume n <= 2 EXP SUC n [hyp2];
      thus SUC n <= 2 EXP SUC (SUC n)
      proof
        ~(2 EXP n = 0) ==> n <= 2 * 2 EXP n ==> SUC n <= 2 * 2 * 2 EXP n [sufficient8] by (SPEC_TAC (`2 EXP n`, `m:num`) THEN ARITH_TAC), hyp;
        (2 EXP n = 0 <=> 2 = 0 /\ ~(n = 0))
        ==> n <= 2 * 2 EXP n
        ==> SUC n <= 2 * 2 * 2 EXP n [sufficient7] by REWRITE_TAC [ARITH], sufficient8;
        n <= 2 * 2 EXP n ==> SUC n <= 2 * 2 * 2 EXP n [sufficient6] by MP_TAC (SPECL [`2:num`; `n:num`] EXP_EQ_0), hyp, sufficient7;
        n <= 2 EXP SUC n ==> SUC n <= 2 * 2 * 2 EXP n [sufficient5] by REWRITE_TAC [EXP], sufficient6;
        SUC n <= 2 * 2 * 2 EXP n [sufficient4] by MATCH_MP_TAC, sufficient5, hyp2;
      qed by REWRITE_TAC [EXP; ARITH], sufficient4;
    end;
    forall n. n <= 2 EXP SUC n [sufficient3] by INDUCT_TAC, base, step;
    n <= 2 EXP SUC n [sufficient2] by SPEC_TAC (`n:num`, `n:num`), hyp, sufficient3;
  qed by ASM_REWRITE_TAC [EXP_MONO_LE; NOT_SUC], hyp, sufficient2;
qed by MATCH_MP_TAC LE_TRANS, sufficient;
|miz}));;

let PRIME_PRIMEPOW = Miz3_inline.prove
 (`!p. prime p ==> primepow p`,
  ("@binding:100/bertrand.ml:353:4:PRIME_PRIMEPOW:0", {miz|forall p. prime p ==> primepow p by MESON_TAC [prime; primepow; LE_REFL; EXP_1];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Derive Bezout-type identity by finding gcd.                               *)
(* ------------------------------------------------------------------------- *)

let rec bezout (m,n) =
  if m =/ num 0 then (num 0,num 1) else if n =/ num 0 then (num 1,num 0)
  else if m <=/ n then
    let q = quo_num n m and r = mod_num n m in
    let (x,y) = bezout(m,r) in
    (x -/ q */ y,y)
  else let (x,y) = bezout(n,m) in (y,x);;

(* ------------------------------------------------------------------------- *)
(* Conversion for "primepow" applied to particular numeral.                  *)
(* ------------------------------------------------------------------------- *)

let PRIMEPOW_CONV =
  let pth0 = Miz3_inline.prove
   (`primepow 0 <=> F`,
    ("@binding:100/bertrand.ml:374:13:__miz3_local_16467:0", {miz|primepow 0 <=> false by (REWRITE_TAC [primepow] THEN MESON_TAC [EXP_EQ_0; PRIME_0]);
|miz}))
  and pth1 = Miz3_inline.prove
   (`primepow 1 <=> F`,
    ("@binding:100/bertrand.ml:377:13:__miz3_local_16571:0", {miz|primepow 1 <=> false by (REWRITE_TAC [primepow] THEN MESON_TAC [EXP_EQ_1; PRIME_1; NUM_REDUCE_CONV `1 <= 0`]);
|miz}))
  and pth2 = Miz3_inline.prove
   (`prime p ==> 1 <= k /\ (q = p EXP k) ==> (primepow q <=> T)`,
    ("@binding:100/bertrand.ml:381:13:__miz3_local_16705:0", {miz|parameter p k q be num;
prime p ==> 1 <= k /\ q = p EXP k ==> (primepow q <=> true) by MESON_TAC [primepow];
|miz}))
  and pth3 = Miz3_inline.prove
   (`(p * x = r * y + 1) /\ ~(p = 1) /\ ~(r = 1) /\ (q = p * r * d)
     ==> (primepow q <=> F)`,
    ("@binding:100/bertrand.ml:384:13:__miz3_local_16815:0", {miz|parameter x y p r d q be num;
p * x = r * y + 1 /\ ~(p = 1) /\ ~(r = 1) /\ q = p * r * d
==> primepow q = F [1]
proof
  q = p * r * d
  ==> ~(r = 1)
  ==> ~(p = 1)
  ==> p * x = r * y + 1
  ==> primepow q = F [2]
  proof
    assume q = p * r * d [3];
    assume ~(r = 1) [4];
    assume ~(p = 1) [5];
    assume p * x = r * y + 1 [6];
    !P. (?k. 1 <= k /\ prime P /\ q = P EXP k) ==> F [7]
    proof
      let P be num;
      !k. 1 <= k /\ prime P /\ q = P EXP k ==> F [8]
      proof
        let k be num;
        prime P ==> 1 <= k ==> q = P EXP k ==> F [9]
        proof
          assume prime P [10];
          assume 1 <= k [11];
          prime P ==> 1 <= k ==> P EXP k = p * r * d ==> F [12]
          proof
            assume prime P [13];
            assume 1 <= k [14];
            assume P EXP k = p * r * d [15];
            !P_p.
                prime P_p /\ num_divides P_p p
                ==> ~(?p. prime p /\ num_divides p r) [16]
            proof
              let P_p be num;
              prime P_p
              ==> (?x. p = P_p * x)
              ==> ~(?p. prime p /\ (?x. r = p * x)) [17]
              proof
                assume prime P_p [18];
                !d_p.
                    prime P_p
                    ==> prime P
                    ==> 1 <= k
                    ==> P EXP k = (P_p * d_p) * r * d
                    ==> ~(r = 1)
                    ==> ~(P_p * d_p = 1)
                    ==> (P_p * d_p) * x = r * y + 1
                    ==> ~(?p. prime p /\ (?x. r = p * x)) [19]
                proof
                  let d_p be num;
                  assume prime P_p [20];
                  assume prime P [21];
                  assume 1 <= k [22];
                  assume P EXP k = (P_p * d_p) * r * d [23];
                  assume ~(r = 1) [24];
                  assume ~(P_p * d_p = 1) [25];
                  assume (P_p * d_p) * x = r * y + 1 [26];
                  !P_r. prime P_r /\ (?x. r = P_r * x) ==> F [27]
                  proof
                    let P_r be num;
                    prime P_r ==> (?x. r = P_r * x) ==> F [28]
                    proof
                      assume prime P_r [29];
                      !d_r.
                          prime P_r
                          ==> prime P_p
                          ==> prime P
                          ==> 1 <= k
                          ==> P EXP k = (P_p * d_p) * (P_r * d_r) * d
                          ==> ~(P_r * d_r = 1)
                          ==> ~(P_p * d_p = 1)
                          ==> (P_p * d_p) * x = (P_r * d_r) * y + 1
                          ==> F [30]
                      proof
                        let d_r be num;
                        assume prime P_r [31];
                        assume prime P_p [32];
                        assume prime P [33];
                        assume 1 <= k [34];
                        assume P EXP k = (P_p * d_p) * (P_r * d_r) * d [35];
                        assume ~(P_r * d_r = 1) [36];
                        assume ~(P_p * d_p = 1) [37];
                        assume (P_p * d_p) * x = (P_r * d_r) * y + 1 [38];
                        prime P_p /\ num_divides P_p (P EXP k) [39]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [divides; MULT_AC]),38,37,36,35,34,33,32,31;
                        ?n. prime P_p /\ num_divides P_p (P EXP n) [40]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "k:num")),38,37,36,35,34,33,32,31,39;
                        num_divides P_p P [41]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PRIME_DIVEXP),38,37,36,35,34,33,32,31,40;
                        prime P_r /\ num_divides P_r (P EXP k) [42]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [divides; MULT_AC]),38,37,36,35,34,33,32,31;
                        ?n. prime P_r /\ num_divides P_r (P EXP n) [43]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "k:num")),38,37,36,35,34,33,32,31,42;
                        num_divides P_r P [44]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PRIME_DIVEXP),38,37,36,35,34,33,32,31,43;
                        num_divides P_p P /\ num_divides P_r P [45]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),38,37,36,35,34,33,32,31,41,44;
                        num_divides P_p P /\ num_divides P_r P ==> F [46]
                        proof
                          assume num_divides P_p P /\ num_divides P_r P [47];
                          P_p = P /\ P_r = P [48]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [prime]),38,37,36,35,34,33,32,31,47;
                          num_divides P P /\ num_divides P P
                          ==> prime P
                          ==> prime P
                          ==> prime P
                          ==> 1 <= k
                          ==> P EXP k = (P * d_p) * (P * d_r) * d
                          ==> ~(P * d_r = 1)
                          ==> ~(P * d_p = 1)
                          ==> (P * d_p) * x = (P * d_r) * y + 1
                          ==> F [49]
                          proof
                            assume num_divides P P /\ num_divides P P [50];
                            assume prime P [51];
                            assume prime P [52];
                            assume prime P [53];
                            assume 1 <= k [54];
                            assume P EXP k = (P * d_p) * (P * d_r) * d [55];
                            assume ~(P * d_r = 1) [56];
                            assume ~(P * d_p = 1) [57];
                            assume (P * d_p) * x = (P * d_r) * y + 1 [58];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DIVIDES_ADD_REVR; divides; MULT_AC; DIVIDES_ONE; prime]),58,57,56,55,54,53,53,53,50;
                        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(P_p = P) /\\ (P_r = P:num)")
  (CONJUNCTS_THEN SUBST_ALL_TAC)),38,37,36,35,34,33,32,31,47,48,49;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "P_p divides P /\\ P_r divides P") ASSUME_TAC),38,37,36,35,34,33,32,31,45,46;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d_r:num") SUBST_ALL_TAC)),26,25,24,23,22,21,20,29,30;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),26,25,24,23,22,21,20,28;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "P_r:num") MP_TAC)),26,25,24,23,22,21,20,27;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d_p:num") SUBST_ALL_TAC)),6,5,4,15,14,13,18,19;
              prime P_p /\ (?x. p = P_p * x)
              ==> ~(?p. prime p /\ (?x. r = p * x)) [59]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),6,5,4,15,14,13,17;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [divides]),6,5,4,15,14,13,59;
            (?p'. prime p' /\ num_divides p' p)
            ==> ~(?p. prime p /\ num_divides p r) [60]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "P_p:num") MP_TAC)),6,5,4,15,14,13,16;
            (~(p = 1) ==> (?p'. prime p' /\ num_divides p' p))
            ==> (~(r = 1) ==> (?p. prime p /\ num_divides p r))
            ==> F [61]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,15,14,13,60;
            (~(r = 1) ==> (?p. prime p /\ num_divides p r)) ==> F [62]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "p:num") PRIME_FACTOR)),6,5,4,15,14,13,61;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "r:num") PRIME_FACTOR)),6,5,4,15,14,13,62;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),6,5,4,3,11,10,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),6,5,4,3,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "k:num") MP_TAC)),6,5,4,3,8;
    ~(?p k. 1 <= k /\ prime p /\ q = p EXP k) [63]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "P:num") MP_TAC)),6,5,4,3,7;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [primepow]),6,5,4,3,63;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}))
  and p_tm = `p:num` and k_tm = `k:num` and q_tm = `q:num`
  and r_tm = `r:num` and d_tm = `d:num`
  and x_tm = `x:num` and y_tm = `y:num` and primepow_tm = `primepow` in
  fun tm0 ->
    let ptm,tm = dest_comb tm0 in
    if ptm <> primepow_tm then failwith "expected primepow(numeral)" else
    let q = dest_numeral tm in
    if q =/ num 0 then pth0
    else if q =/ num 1 then pth1 else
    match factor q with
      [] -> failwith "internal failure in PRIMEPOW_CONV"
    | [p,k] -> let th1 = INST [mk_numeral q,q_tm;
                               mk_numeral p,p_tm;
                               mk_numeral k,k_tm] pth2 in
               let th2 = MP th1 (EQT_ELIM(PRIME_CONV(lhand(concl th1)))) in
               MP th2 (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th2))))
    | (p,_)::(r,_)::_ ->
               let d = q // (p */ r) in
               let (x,y) = bezout(p,r) in
               let p,r,x,y =
                 if x </ num 0 then r,p,y,minus_num x
                 else p,r,x,minus_num y in
               let th1 = INST [mk_numeral q,q_tm;
                               mk_numeral p,p_tm;
                               mk_numeral r,r_tm;
                               mk_numeral x,x_tm;
                               mk_numeral y,y_tm;
                               mk_numeral d,d_tm] pth3 in
               MP th1 (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th1))));;

(* ------------------------------------------------------------------------- *)
(* Conversion for "aprimedivisor" applied to prime power (only).             *)
(* ------------------------------------------------------------------------- *)

let APRIMEDIVISOR_CONV =
  let pth = Miz3_inline.prove
   (`prime p ==> 1 <= k /\ (q = p EXP k) ==> (aprimedivisor q = p)`,
    ("@binding:100/bertrand.ml:443:12:__miz3_local_19700:0", {miz|parameter k q p be num;
prime p ==> 1 <= k /\ q = p EXP k ==> aprimedivisor q = p by MESON_TAC [APRIMEDIVISOR_PRIMEPOW];
|miz}))
  and p_tm = `p:num` and k_tm = `k:num` and q_tm = `q:num`
  and aprimedivisor_tm = `aprimedivisor` in
  fun tm0 ->
    let ptm,tm = dest_comb tm0 in
    if ptm <> aprimedivisor_tm then failwith "expected primepow(numeral)" else
    let q = dest_numeral tm in
    if q =/ num 0 then failwith "APRIMEDIVISOR_CONV: not a prime power" else
    match factor q with
      [p,k] -> let th1 = INST [mk_numeral q,q_tm;
                               mk_numeral p,p_tm;
                               mk_numeral k,k_tm] pth in
               let th2 = MP th1 (EQT_ELIM(PRIME_CONV(lhand(concl th1)))) in
               MP th2 (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th2))))
    | _ -> failwith "APRIMEDIVISOR_CONV: not a prime power";;

(* ------------------------------------------------------------------------- *)
(* The Mangoldt function.                                                    *)
(* ------------------------------------------------------------------------- *)

let mangoldt = new_definition
  `mangoldt d = if primepow d then ln(&(aprimedivisor d)) else &0`;;

let MANGOLDT_POS = Miz3_inline.prove
 (`!d. &0 <= mangoldt d`,
  ("@binding:100/bertrand.ml:468:4:MANGOLDT_POS:0", {miz|forall d. &0 <= mangoldt d
proof
  let d be num;
  &0 <= (if primepow d then ln (&(aprimedivisor d)) else &0) [sufficient]
  proof
    cases;
    suppose primepow d [case_hyp];
      &0 <= ln (&(aprimedivisor d)) [reduced] by ASM_MESON_TAC
        [APRIMEDIVISOR_PRIMEPOW;
        ARITH_RULE `2 <= a ==> 1 <= a`;
        PRIME_GE_2;
        LN_POS;
        REAL_OF_NUM_LE;
        primepow], case_hyp;
    qed by REWRITE_TAC, case_hyp, reduced;
    suppose ~primepow d [case_hyp2];
    qed by (ASM_REWRITE_TAC [] THEN REWRITE_TAC [REAL_LE_REFL]), case_hyp2;
  end;
qed by REWRITE_TAC [mangoldt], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The key lemma.                                                            *)
(* ------------------------------------------------------------------------- *)

let LN_PRIMEFACT = Miz3_inline.prove
 (`!n. ~(n = 0)
       ==> (ln(&n) =
            sum(1,n) (\d. if primepow d /\ d divides n
                          then ln(&(aprimedivisor d)) else &0))`,
  ("@binding:100/bertrand.ml:479:4:LN_PRIMEFACT:0", {miz|!n.
    ~(n = 0)
    ==> ln (real_of_num n) =
        psum (1,n)
        (\d.
             if primepow d /\ num_divides d n
             then ln (real_of_num (aprimedivisor d))
             else (real_of_num 0)) [1]
proof
  !n.
      (!m.
           m < n
           ==> ~(m = 0)
           ==> ln (real_of_num m) =
               psum (1,m)
               (\d.
                    if primepow d /\ num_divides d m
                    then ln (real_of_num (aprimedivisor d))
                    else (real_of_num 0)))
      ==> ~(n = 0)
      ==> ln (real_of_num n) =
          psum (1,n)
          (\d.
               if primepow d /\ num_divides d n
               then ln (real_of_num (aprimedivisor d))
               else (real_of_num 0)) [2]
  proof
    let n be num;
    ~(n = 0)
    ==> (!m.
    m < n
    ==> ~(m = 0)
    ==> ln (real_of_num m) =
       psum (1,m)
       (\d.
            if primepow d /\ num_divides d m
            then ln (real_of_num (aprimedivisor d))
            else (real_of_num 0)))
    ==> ln (real_of_num n) =
    psum (1,n)
    (\d.
    if primepow d /\ num_divides d n
     then ln (real_of_num (aprimedivisor d))
     else (real_of_num 0)) [3]
    proof
      assume ~(n = 0) [4];
      assume !m.
                 m < n
                 ==> ~(m = 0)
                 ==> ln (real_of_num m) =
                     psum (1,m)
                     (\d.
                          if primepow d /\ num_divides d m
                          then ln (real_of_num (aprimedivisor d))
                          else (real_of_num 0)) [5];
      n = 1
      ==> ln (real_of_num n) =
          psum (1,n)
          (\d.
               if primepow d /\ num_divides d n
               then ln (real_of_num (aprimedivisor d))
               else (real_of_num 0)) [6]
      proof
        assume n = 1 [7];
        ln (real_of_num n) = psum (1,n) (\d. (real_of_num 0)) [8]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [SUM_0; LN_1]),5,4,7;
        !r.
            1 <= r /\ r < n + 1
            ==> (\d. (real_of_num 0)) r =
                (\d.
                     if primepow d /\ num_divides d n
                     then ln (real_of_num (aprimedivisor d))
                     else (real_of_num 0))
                r [9]
        proof
          let r be num;
          r < n + 1
          ==> 1 <= r
          ==> (\d. (real_of_num 0)) r =
              (\d.
                   if primepow d /\ num_divides d n
                   then ln (real_of_num (aprimedivisor d))
                   else (real_of_num 0))
              r [10]
          proof
            assume r < n + 1 [11];
            assume 1 <= r [12];
            primepow r /\ num_divides r n
            ==> (real_of_num 0) = ln (real_of_num (aprimedivisor r)) [13]
            proof
              assume primepow r /\ num_divides r n [14];
            qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [PRIMEPOW_GE_2;
  DIVIDES_LE;
  NUM_REDUCE_CONV (parse_term "2 <= 1");
  LE_TRANS]),5,4,7,12,11,14;
            ~(primepow r /\ num_divides r n)
            ==> (real_of_num 0) = (real_of_num 0) [15]
            proof
              assume ~(primepow r /\ num_divides r n) [16];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,7,12,11,16;
            (real_of_num 0) =
            (if primepow r /\ num_divides r n
             then ln (real_of_num (aprimedivisor r))
             else (real_of_num 0)) [17]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (COND_CASES_TAC),5,4,7,12,11,13,15;
          qed
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),5,4,7,12,11,17;
        qed
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC)),5,4,7,10;
        psum (1,n) (\d. (real_of_num 0)) =
        psum (1,n)
        (\d.
             if primepow d /\ num_divides d n
             then ln (real_of_num (aprimedivisor d))
             else (real_of_num 0)) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC SUM_EQ),5,4,7,9;
        ln (real_of_num n) = psum (1,n) (\d. (real_of_num 0)) /\
        psum (1,n) (\d. (real_of_num 0)) =
        psum (1,n)
        (\d.
             if primepow d /\ num_divides d n
             then ln (real_of_num (aprimedivisor d))
             else (real_of_num 0)) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),5,4,7,8,18;
        ?y.
            ln (real_of_num n) = y /\
            y =
            psum (1,n)
            (\d.
                 if primepow d /\ num_divides d n
                 then ln (real_of_num (aprimedivisor d))
                 else (real_of_num 0)) [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "sum(1,n) (\\d. &0)")),5,4,7,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC EQ_TRANS),5,4,7,20;
      ~(n = 1)
      ==> ln (real_of_num n) =
          psum (1,n)
          (\d.
               if primepow d /\ num_divides d n
               then ln (real_of_num (aprimedivisor d))
               else (real_of_num 0)) [21]
      proof
        assume ~(n = 1) [22];
        !p.
            prime p /\ num_divides p n
            ==> ln (real_of_num n) =
                psum (1,n)
                (\d.
                     if primepow d /\ num_divides d n
                     then ln (real_of_num (aprimedivisor d))
                     else (real_of_num 0)) [23]
        proof
          let p be num;
          prime p
          ==> num_divides p n
          ==> ln (real_of_num n) =
              psum (1,n)
              (\d.
                   if primepow d /\ num_divides d n
                   then ln (real_of_num (aprimedivisor d))
                   else (real_of_num 0)) [24]
          proof
            assume prime p [25];
            !m.
                prime p
                ==> ~(p * m = 1)
                ==> ~(p * m = 0)
                ==> (!m'.
                         m' < p * m
                         ==> ~(m' = 0)
                         ==> ln (real_of_num m') =
                             psum (1,m')
                             (\d.
                                  if primepow d /\ num_divides d m'
                                  then ln
                                       (real_of_num (aprimedivisor d))
                                  else (real_of_num 0)))
                ==> ln (real_of_num (p * m)) =
                    psum (1,p * m)
                    (\d.
                         if primepow d /\ num_divides d (p * m)
                         then ln (real_of_num (aprimedivisor d))
                         else (real_of_num 0)) [26]
            proof
              let m be num;
              assume prime p [27];
              assume ~(p * m = 1) [28];
              assume ~(p * m = 0) [29];
              assume !m'.
                         m' < p * m
                         ==> ~(m' = 0)
                         ==> ln (real_of_num m') =
                             psum (1,m')
                             (\d.
                                  if primepow d /\ num_divides d m'
                                  then ln
                                       (real_of_num (aprimedivisor d))
                                  else (real_of_num 0)) [30];
              prime p
              ==> ~(p * m = 1)
              ==> ~(p = 0) /\ ~(m = 0)
              ==> (m < p * m
                   ==> ~(m = 0)
                   ==> ln (real_of_num m) =
                       psum (1,m)
                       (\d.
                            if primepow d /\ num_divides d m
                            then ln (real_of_num (aprimedivisor d))
                            else (real_of_num 0)))
              ==> ln (real_of_num (p * m)) =
                  psum (1,p * m)
                  (\d.
                       if primepow d /\ num_divides d (p * m)
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0)) [31]
              proof
                assume prime p [32];
                assume ~(p * m = 1) [33];
                assume ~(p = 0) /\ ~(m = 0) [34];
                2 <= p /\ ~(m = 0) [35]
                  by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [PRIME_GE_2]),34,33,32;
                1 * m < p * m [36]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [LT_MULT_RCANCEL; ARITH_RULE (parse_term "1 < p <=> 2 <= p")]),34,33,32,35;
                m < p * m [37]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [ARITH_RULE (parse_term "m < p * m <=> 1 * m < p * m")]),34,33,32,36;
                1 <= 1 /\ num_divides (p EXP 1) (p * m) [38]
                  by MIZ3_HOL_CONTEXT [""; ""; ""] (SIMP_TAC [EXP_1; DIVIDES_RMUL; DIVIDES_REFL; LE_REFL]),34,33,32;
                ?k. 1 <= k /\ num_divides (p EXP k) (p * m) [39]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "1")),34,33,32,38;
                !k.
                    p * m <= p EXP k
                    ==> (!j.
                             1 <= j /\ num_divides (p EXP j) (p * m)
                             ==> j <= k) [40]
                proof
                  let k be num;
                  !j.
                      num_divides (p EXP j) (p * m)
                      ==> 1 <= j
                      ==> p * m <= p EXP k
                      ==> j <= k [41]
                  proof
                    let j be num;
                    assume num_divides (p EXP j) (p * m) [42];
                    assume 1 <= j [43];
                    assume p * m <= p EXP k [44];
                    k < j ==> p * m < p EXP j [45]
                    proof
                      assume k < j [46];
                      2 <= p [47]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [PRIME_GE_2]),34,33,32,44,43,46;
                      p * m <= p EXP k /\ p EXP k < p EXP j [48]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LT_EXP]),34,33,32,44,43,46,47;
                      ?n. p * m <= n /\ n < p EXP j [49]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p EXP k")),34,33,32,44,43,46,48;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LET_TRANS),34,33,32,44,43,46,49;
                    ~(j <= k) ==> ~(p EXP j <= p * m) [50]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_LE]),34,33,32,44,43,45;
                    p EXP j <= p * m ==> j <= k [51]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM]),34,33,32,44,43,50;
                    p EXP j <= p * m \/ p * m = 0 ==> j <= k [52]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MULT_EQ_0]),34,33,32,44,43,51;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (MATCH_MP DIVIDES_LE))),34,33,32,44,43,42,52;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),34,33,32,41;
                (?k. p * m <= p EXP k)
                ==> (?k.
                         !j.
                             1 <= j /\ num_divides (p EXP j) (p * m)
                             ==> j <= k) [53]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),34,33,32,40;
                (2 <= p ==> (?k. p * m <= p EXP k))
                ==> (?k.
                         !j.
                             1 <= j /\ num_divides (p EXP j) (p * m)
                             ==> j <= k) [54]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [PRIME_GE_2]),34,33,32,53;
                ?k.
                    !j.
                        1 <= j /\ num_divides (p EXP j) (p * m)
                        ==> j <= k [55]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (SPECL [parse_term "p:num"; parse_term "p * m:num"] BIG_POWER_LEMMA)),34,33,32,54;
                !k.
                    (!k'.
                         1 <= k' /\ num_divides (p EXP k') (p * m)
                         ==> k' <= k)
                    ==> num_divides (p EXP k) (p * m)
                    ==> 1 <= k
                    ==> real_add (ln (real_of_num p))
                        (psum (1,m)
                        (\d.
                             if primepow d /\ num_divides d m
                             then ln (real_of_num (aprimedivisor d))
                             else (real_of_num 0))) =
                        psum (1,p * m)
                        (\d.
                             if primepow d /\ num_divides d (p * m)
                             then ln (real_of_num (aprimedivisor d))
                             else (real_of_num 0)) [56]
                proof
                  let k be num;
                  assume !k'.
                             1 <= k' /\ num_divides (p EXP k') (p * m)
                             ==> k' <= k [57];
                  assume num_divides (p EXP k) (p * m) [58];
                  assume 1 <= k [59];
                  1 <= p \/ m = 0 [60]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_GE_2; ARITH_RULE (parse_term "2 <= p ==> 1 <= p")]),34,33,32,59,58,57;
                  1 * m <= p * m [61]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [LE_MULT_RCANCEL]),34,33,32,59,58,57,60;
                  1 + p * m = (1 + m) + p * m - m [62]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE (parse_term "1 * y <= x ==> (1 + x = (1 + y) + (x - y))"))),34,33,32,59,58,57,61;
                  !d.
                      d >= 1 + m
                      ==> (if primepow d /\ num_divides d m
                           then ln (real_of_num (aprimedivisor d))
                           else (real_of_num 0)) =
                          (real_of_num 0) [63]
                  proof
                    let d be num;
                    1 + m <= d
                    ==> (if primepow d /\ num_divides d m
                         then ln (real_of_num (aprimedivisor d))
                         else (real_of_num 0)) =
                        (real_of_num 0) [64]
                    proof
                      assume 1 + m <= d [65];
                      primepow d /\ num_divides d m
                      ==> ln (real_of_num (aprimedivisor d)) =
                          (real_of_num 0) [66]
                      proof
                        assume primepow d /\ num_divides d m [67];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [DIVIDES_LE; ARITH_RULE (parse_term "~(1 + m <= d /\\ d <= m)")]),34,33,32,59,58,57,65,67;
                      ~(primepow d /\ num_divides d m)
                      ==> (real_of_num 0) = (real_of_num 0) [68]
                      proof
                        assume ~(primepow d /\ num_divides d m) [69];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),34,33,32,59,58,57,65,69;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),34,33,32,59,58,57,65,66,68;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GE]),34,33,32,59,58,57,64;
                  1 + m >= 1 + m [70]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ARITH_TAC),34,33,32,59,58,57;
                  (!m' d.
                       m' >= 1 + m
                       ==> psum (m',d)
                           (\d.
                                if primepow d /\ num_divides d m
                                then ln (real_of_num (aprimedivisor d))
                                else (real_of_num 0)) =
                           (real_of_num 0))
                  ==> psum (1 + m,p * m - m)
                      (\d.
                           if primepow d /\ num_divides d m
                           then ln (real_of_num (aprimedivisor d))
                           else (real_of_num 0)) =
                      (real_of_num 0) [71]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),34,33,32,59,58,57,70;
                  (!d.
                       d >= 1 + m
                       ==> (if primepow d /\ num_divides d m
                            then ln (real_of_num (aprimedivisor d))
                            else (real_of_num 0)) =
                           (real_of_num 0))
                  ==> psum (1 + m,p * m - m)
                      (\d.
                           if primepow d /\ num_divides d m
                           then ln (real_of_num (aprimedivisor d))
                           else (real_of_num 0)) =
                      (real_of_num 0) [72]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP SUM_ZERO))),34,33,32,59,58,57,71;
                  psum (1 + m,p * m - m)
                  (\d.
                       if primepow d /\ num_divides d m
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0)) =
                  (real_of_num 0) [73] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!d. d >= 1 + m\n          ==> ((if primepow d /\\ d divides m then ln (&(aprimedivisor d))\n                else &0) = &0)")
  MP_TAC),34,33,32,59,58,57,63,72;
                  psum (0,1 + m)
                  (\d.
                       if primepow d /\ num_divides d m
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0)) =
                  real_add
                  (psum (0,1 + m)
                  (\d.
                       if primepow d /\ num_divides d m
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0)))
                  (psum (1 + m,p * m - m)
                  (\d.
                       if primepow d /\ num_divides d m
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0))) [74]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "(b = &0) ==> (a = a + b)"))),34,33,32,59,58,57,73;
                  psum (0,1 + m)
                  (\d.
                       if primepow d /\ num_divides d m
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0)) =
                  psum (0,(1 + m) + p * m - m)
                  (\d.
                       if primepow d /\ num_divides d m
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0)) [75]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM SUM_TWO]),34,33,32,59,58,57,74;
                  psum (0,1 + m)
                  (\d.
                       if primepow d /\ num_divides d m
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0)) =
                  psum (0,1 + p * m)
                  (\d.
                       if primepow d /\ num_divides d m
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0)) [76]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "1 + p * m = (1 + m) + (p * m - m)") SUBST1_TAC),34,33,32,59,58,57,62,75;
                  real_sub
                  (psum (0,1 + m)
                  (\d.
                       if primepow d /\ num_divides d m
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0))) =
                  real_sub
                  (psum (0,1 + p * m)
                  (\d.
                       if primepow d /\ num_divides d m
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0))) [77]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),34,33,32,59,58,57,76;
                  real_sub
                  (psum (0,1 + m)
                  (\d.
                       if primepow d /\ num_divides d m
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0)))
                  (psum (0,1)
                  (\d.
                       if primepow d /\ num_divides d m
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0))) =
                  real_sub
                  (psum (0,1 + p * m)
                  (\d.
                       if primepow d /\ num_divides d m
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0)))
                  (psum (0,1)
                  (\d.
                       if primepow d /\ num_divides d m
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0))) [78]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (AP_THM_TAC),34,33,32,59,58,57,77;
                  psum (1,m)
                  (\d.
                       if primepow d /\ num_divides d m
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0)) =
                  psum (1,p * m)
                  (\d.
                       if primepow d /\ num_divides d m
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0)) [79]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SUM_DIFF]),34,33,32,59,58,57,78;
                  p EXP k <= p * m [80]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DIVIDES_LE; MULT_EQ_0]),34,33,32,59,58,57;
                  1 + p * m = p EXP k + 1 + p * m - p EXP k [81]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "k <= p ==> (1 + p = k + 1 + (p - k))"))),34,33,32,59,58,57,80;
                  !d.
                      0 <= d /\ d < p EXP k + 0
                      ==> (\d.
                               if primepow d /\ num_divides d m
                               then ln (real_of_num (aprimedivisor d))
                               else (real_of_num 0))
                          d =
                          (\d.
                               if primepow d /\ num_divides d (p * m)
                               then ln (real_of_num (aprimedivisor d))
                               else (real_of_num 0))
                          d [82]
                  proof
                    let d be num;
                    d < p EXP k
                    ==> (if primepow d /\ num_divides d m
                         then ln (real_of_num (aprimedivisor d))
                         else (real_of_num 0)) =
                        (if primepow d /\ num_divides d (p * m)
                         then ln (real_of_num (aprimedivisor d))
                         else (real_of_num 0)) [83]
                    proof
                      assume d < p EXP k [84];
                      primepow d
                      ==> (if primepow d /\ num_divides d m
                           then ln (real_of_num (aprimedivisor d))
                           else (real_of_num 0)) =
                          (if primepow d /\ num_divides d (p * m)
                           then ln (real_of_num (aprimedivisor d))
                           else (real_of_num 0)) [85]
                      proof
                        assume primepow d [86];
                        !q.
                            (?k. 1 <= k /\ prime q /\ d = q EXP k)
                            ==> num_divides d (p * m) = num_divides d m [87]
                        proof
                          let q be num;
                          !j.
                              1 <= j /\ prime q /\ d = q EXP j
                              ==> num_divides d (p * m) =
                                  num_divides d m [88]
                          proof
                            let j be num;
                            prime q
                            ==> 1 <= j
                            ==> d = q EXP j
                            ==> num_divides d (p * m) = num_divides d m [89]
                            proof
                              assume prime q [90];
                              assume 1 <= j [91];
                              prime q
                              ==> 1 <= j
                              ==> q EXP j < p EXP k
                              ==> num_divides (q EXP j) (p * m) =
                                  num_divides (q EXP j) m [92]
                              proof
                                assume prime q [93];
                                assume 1 <= j [94];
                                assume q EXP j < p EXP k [95];
                                q = p
                                ==> num_divides (q EXP j) (p * m) =
                                    num_divides (q EXP j) m [96]
                                proof
                                  assume q = p [97];
                                  prime p
                                  ==> 1 <= j
                                  ==> p EXP j < p EXP k
                                  ==> num_divides (p EXP j) (p * m) =
                                      num_divides (p EXP j) m [98]
                                  proof
                                    assume prime p [99];
                                    assume 1 <= j [100];
                                    assume p EXP j < p EXP k [101];
                                    2 <= p /\ j < k
                                    ==> k - 1 = j + k - 1 - j [102]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),34,33,99,59,58,57,100,99;
                                    p EXP j < p EXP k
                                    ==> k - 1 = j + k - 1 - j [103]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LT_EXP]),34,33,99,59,58,57,100,99,102;
                                    k - 1 = j + k - 1 - j [104]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "p EXP j < p EXP k")),34,33,99,59,58,57,101,100,99,103;
                                    p EXP (k - 1) =
                                    p EXP (j + k - 1 - j) [105]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),34,33,99,59,58,57,101,100,99,104;
                                    p EXP (k - 1) =
                                    p EXP j * p EXP (k - 1 - j) [106]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM EXP_ADD]),34,33,99,59,58,57,101,100,99,105;
                                    ?x. p EXP (k - 1) = p EXP j * x [107]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p EXP ((k - 1) - j)")),34,33,99,59,58,57,101,100,99,106;
                                    num_divides (p EXP j)
                                    (p EXP (k - 1)) [108]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [divides]),34,33,99,59,58,57,101,100,99,107;
                                    !x.
                                        p = 0 \/ m = p EXP (k - 1) * x
                                        ==> m = p EXP (k - 1) * x [109]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),34,33,99,59,57,101,100,99;
                                    !x.
                                        p * m = (p * p EXP (k - 1)) * x
                                        ==> m = p EXP (k - 1) * x [110]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [GSYM MULT_ASSOC; EQ_MULT_LCANCEL]),34,33,99,59,57,101,100,99,109;
                                    (?x.
                                         p * m =
                                         (p * p EXP (k - 1)) * x)
                                    ==> (?x. m = p EXP (k - 1) * x) [111]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),34,33,99,59,57,101,100,99,110;
                                    num_divides (p EXP SUC (k - 1))
                                    (p * m)
                                    ==> num_divides (p EXP (k - 1)) m [112]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [divides; EXP]),34,33,99,59,57,101,100,99,111;
                                    num_divides (p EXP k) (p * m)
                                    ==> num_divides (p EXP (k - 1)) m [113]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) (fun th -> GEN_REWRITE_TAC ((o) (funpow 2 LAND_CONV) RAND_CONV) [th])
     (MATCH_MP (ARITH_RULE (parse_term "1 <= k ==> (k = SUC(k - 1))"))))),34,33,99,59,57,101,100,99,112;
                                    num_divides (p EXP (k - 1)) m [114]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "p EXP k divides (p * m)")),34,33,99,59,58,57,101,100,99,113;
                                    num_divides (p EXP j)
                                    (p EXP (k - 1)) /\
                                    num_divides (p EXP (k - 1)) m [115]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),34,33,99,59,58,57,101,100,99,108,114;
                                    ?b.
                                        num_divides (p EXP j) b /\
                                        num_divides b m [116]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p EXP (k - 1)")),34,33,99,59,58,57,101,100,99,115;
                                    num_divides (p EXP j) m [117]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIVIDES_TRANS),34,33,99,59,58,57,101,100,99,116;
                                    (num_divides (p EXP j) m
                                     ==> num_divides (p EXP j) (p * m)) /\
                                    num_divides (p EXP j) m [118]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [DIVIDES_LMUL]),34,33,99,59,58,57,101,100,99,117;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "(b ==> a) /\\ b ==> (a <=> b)"))),34,33,99,59,58,57,101,100,99,118;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM SUBST_ALL_TAC),34,33,32,59,58,57,95,94,93,97,98;
                                ~(q = p)
                                ==> num_divides (q EXP j) (p * m) =
                                    num_divides (q EXP j) m [119]
                                proof
                                  assume ~(q = p) [120];
                                  !r.
                                      p * m = q EXP j * r
                                      ==> (?x. m = q EXP j * x) [121]
                                  proof
                                    let r be num;
                                    p * m = q EXP j * r
                                    ==> num_divides p (p * m) =
                                        num_divides p (q EXP j * r)
                                    ==> (?x. m = q EXP j * x) [122]
                                    proof
                                      assume p * m = q EXP j * r [123];
                                      num_divides p (q EXP j * r)
                                      ==> (?x. m = q EXP j * x) [124]
                                      proof
                                        assume num_divides p
                                               (q EXP j * r) [125];
                                        num_divides p (q EXP j) \/
                                        num_divides p r [126]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_DIVPROD]),34,33,32,59,58,57,95,94,93,120,123,125;
                                        num_divides p (q EXP j)
                                        ==> (?x. m = q EXP j * x) [127]
                                        proof
                                          assume num_divides p
                                                 (q EXP j) [128];
                                          num_divides p q [129]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_DIVEXP]),34,33,32,59,58,57,95,94,93,120,123,125,128;
                                          num_divides p q
                                          ==> (?x. m = q EXP j * x) [130]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [prime; PRIME_1]),34,33,32,59,58,57,95,94,93,120,123,125,128;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "p divides q") MP_TAC),34,33,32,59,58,57,95,94,93,120,123,125,128,129,130;
                                        num_divides p r
                                        ==> (?x. m = q EXP j * x) [131]
                                        proof
                                          assume num_divides p r [132];
                                          !x.
                                              p * m = q EXP j * p * x
                                              ==> (?x. m = q EXP j * x) [133]
                                          proof
                                            let x be num;
                                            p = 0 \/ m = q EXP j * x
                                            ==> (?x. m = q EXP j * x) [134]
                                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),34,33,32,59,58,57,95,94,93,120,125;
                                            p * m = p * q EXP j * x
                                            ==> (?x. m = q EXP j * x) [135]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [EQ_MULT_LCANCEL]),34,33,32,59,58,57,95,94,93,120,125,134;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [ARITH_RULE (parse_term "a * b * c = b * a * c:num")]),34,33,32,59,58,57,95,94,93,120,125,135;
                                          (?x. r = p * x)
                                          ==> p * m = q EXP j * r
                                          ==> (?x. m = q EXP j * x) [136]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CHOOSE_THEN SUBST1_TAC)),34,33,32,59,58,57,95,94,93,120,125,133;
                                          num_divides p r
                                          ==> p * m = q EXP j * r
                                          ==> (?x. m = q EXP j * x) [137]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [divides]),34,33,32,59,58,57,95,94,93,120,125,136;
                                          p * m = q EXP j * r
                                          ==> (?x. m = q EXP j * x) [138]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "p divides r")),34,33,32,59,58,57,95,94,93,120,125,132,137;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "p * m = q EXP j * r")),34,33,32,59,58,57,95,94,93,120,123,125,132,138;
                                        num_divides p (q EXP j) \/
                                        num_divides p r
                                        ==> (?x. m = q EXP j * x) [139]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (DISCH_THEN DISJ_CASES_TAC),34,33,32,59,58,57,95,94,93,120,123,125,127,131;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "p divides (q EXP j) \\/ p divides r") MP_TAC),34,33,32,59,58,57,95,94,93,120,123,125,126,139;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [DIVIDES_RMUL; DIVIDES_REFL]),34,33,32,59,58,57,95,94,93,120,123,124;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (fun th ->
     then_ (ASSUME_TAC th) (MP_TAC (AP_TERM (parse_term "(divides) p") th)))),34,33,32,59,58,57,95,94,93,120,122;
                                  (?x. p * m = q EXP j * x)
                                  ==> (?x. m = q EXP j * x) [140]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "r:num") MP_TAC)),34,33,32,59,58,57,95,94,93,120,121;
                                  num_divides (q EXP j) (p * m)
                                  ==> num_divides (q EXP j) m [141]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [divides]),34,33,32,59,58,57,95,94,93,120,140;
                                  num_divides (q EXP j) m
                                  ==> num_divides (q EXP j) (p * m) [142]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [DIVIDES_LMUL]),34,33,32,59,58,57,95,94,93,120;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (EQ_TAC),34,33,32,59,58,57,95,94,93,120,141,142;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "q = p:num")),34,33,32,59,58,57,95,94,93,96,119;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),34,33,32,59,58,57,84,91,90,92;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),34,33,32,59,58,57,84,89;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "j:num") MP_TAC)),34,33,32,59,58,57,84,88;
                        (?p k. 1 <= k /\ prime p /\ d = p EXP k)
                        ==> num_divides d (p * m) = num_divides d m [143]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "q:num") MP_TAC)),34,33,32,59,58,57,84,87;
                        primepow d
                        ==> num_divides d (p * m) = num_divides d m [144]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [primepow]),34,33,32,59,58,57,84,143;
                        num_divides d (p * m) = num_divides d m [145]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "primepow d")),34,33,32,59,58,57,84,86,144;
                        (if num_divides d m
                         then ln (real_of_num (aprimedivisor d))
                         else (real_of_num 0)) =
                        (if num_divides d (p * m)
                         then ln (real_of_num (aprimedivisor d))
                         else (real_of_num 0)) [146] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "d divides (p * m) <=> d divides m")
  (fun th -> REWRITE_TAC [th])),34,33,32,59,58,57,84,86,145;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),34,33,32,59,58,57,84,86,146;
                      ~primepow d
                      ==> (if primepow d /\ num_divides d m
                           then ln (real_of_num (aprimedivisor d))
                           else (real_of_num 0)) =
                          (if primepow d /\ num_divides d (p * m)
                           then ln (real_of_num (aprimedivisor d))
                           else (real_of_num 0)) [147]
                      proof
                        assume ~primepow d [148];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),34,33,32,59,58,57,84,148;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "primepow d")),34,33,32,59,58,57,84,85,147;
                  qed
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD_CLAUSES; LE_0])),34,33,32,59,58,57,83;
                  !r.
                      0 <= r /\ r < p EXP k + 0
                      ==> (\d.
                               if primepow d /\ num_divides d m
                               then ln (real_of_num (aprimedivisor d))
                               else (real_of_num 0))
                          r =
                          (\d.
                               if primepow d /\ num_divides d (p * m)
                               then ln (real_of_num (aprimedivisor d))
                               else (real_of_num 0))
                          r [149]
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "d:num"))),34,33,32,59,58,57,82;
                  psum (0,p EXP k)
                  (\d.
                       if primepow d /\ num_divides d m
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0)) =
                  psum (0,p EXP k)
                  (\d.
                       if primepow d /\ num_divides d (p * m)
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0)) [150]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUM_EQ),34,33,32,59,58,57,149;
                  primepow (p EXP k) [151]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [primepow]),34,33,32,59,58,57;
                  primepow (p EXP k)
                  ==> real_add (ln (real_of_num p))
                      (if primepow (p EXP k) /\ num_divides (p EXP k) m
                       then ln (real_of_num (aprimedivisor (p EXP k)))
                       else (real_of_num 0)) =
                      (if primepow (p EXP k) /\
                          num_divides (p EXP k) (p * m)
                       then ln (real_of_num (aprimedivisor (p EXP k)))
                       else (real_of_num 0)) [152]
                  proof
                    assume primepow (p EXP k) [153];
                    !r.
                        primepow (p EXP k)
                        ==> (!k'.
                                 1 <= k' /\
                                 num_divides (p EXP k')
                                 (p * p EXP k * r)
                                 ==> k' <= k)
                        ==> num_divides (p EXP k) (p * p EXP k * r)
                        ==> 1 <= k
                        ==> prime p
                        ==> ~(p * p EXP k * r = 1)
                        ==> ~(p = 0) /\ ~(p EXP k * r = 0)
                        ==> F [154]
                    proof
                      let r be num;
                      assume primepow (p EXP k) [155];
                      assume !k'.
                                 1 <= k' /\
                                 num_divides (p EXP k')
                                 (p * p EXP k * r)
                                 ==> k' <= k [156];
                      assume num_divides (p EXP k) (p * p EXP k * r) [157];
                      assume 1 <= k [158];
                      assume prime p [159];
                      assume ~(p * p EXP k * r = 1) [160];
                      assume ~(p = 0) /\ ~(p EXP k * r = 0) [161];
                      num_divides (p * p EXP k) (p * p EXP k * r) [162]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (MESON_TAC [MULT_ASSOC; DIVIDES_REFL; DIVIDES_RMUL]),161,160,159,158,157,156,155;
                      num_divides (p EXP (1 + k)) (p * p EXP k * r) [163]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXP_ADD; EXP_1]),161,160,159,158,157,156,155,162;
                      num_divides (p EXP (k + 1)) (p * p EXP k * r) [164]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),161,160,159,158,157,156,155,163;
                      1 <= k + 1 /\
                      num_divides (p EXP (k + 1)) (p * p EXP k * r) [165]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "1 <= k + 1")]),161,160,159,158,157,156,155,164;
                      k + 1 <= k [166]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),161,160,159,158,157,156,155,165;
                      ~(k + 1 <= k) ==> F [167]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC []),161,160,159,158,157,156,155,166;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (ARITH_RULE (parse_term "~(k + 1 <= k)"))),161,160,159,158,157,156,155,167;
                    ~(?x. m = p EXP k * x) [168]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "r:num") SUBST_ALL_TAC)),34,33,32,59,58,57,153,154;
                    ~num_divides (p EXP k) m [169]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [divides]),34,33,32,59,58,57,153,168;
                    ~num_divides (p EXP k) m
                    ==> real_add (ln (real_of_num p))
                        (if num_divides (p EXP k) m
                         then ln
                              (real_of_num (aprimedivisor (p EXP k)))
                         else (real_of_num 0)) =
                        ln (real_of_num (aprimedivisor (p EXP k))) [170]
                    proof
                      assume ~num_divides (p EXP k) m [171];
                      p = aprimedivisor (p EXP k) [172]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [APRIMEDIVISOR_PRIMEPOW]),34,33,32,59,58,57,153,171;
                      (real_of_num p) =
                      (real_of_num (aprimedivisor (p EXP k))) [173]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),34,33,32,59,58,57,153,171,172;
                      ln (real_of_num p) =
                      ln (real_of_num (aprimedivisor (p EXP k))) [174]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),34,33,32,59,58,57,153,171,173;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_ADD_RID]),34,33,32,59,58,57,153,171,174;
                    real_add (ln (real_of_num p))
                    (if num_divides (p EXP k) m
                     then ln (real_of_num (aprimedivisor (p EXP k)))
                     else (real_of_num 0)) =
                    ln (real_of_num (aprimedivisor (p EXP k))) [175]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~((p EXP k) divides m)") ASSUME_TAC),34,33,32,59,58,57,153,169,170;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),34,33,32,59,58,57,153,175;
                  real_add (ln (real_of_num p))
                  (if primepow (p EXP k) /\ num_divides (p EXP k) m
                   then ln (real_of_num (aprimedivisor (p EXP k)))
                   else (real_of_num 0)) =
                  (if primepow (p EXP k) /\
                      num_divides (p EXP k) (p * m)
                   then ln (real_of_num (aprimedivisor (p EXP k)))
                   else (real_of_num 0)) [176]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "primepow (p EXP k)") ASSUME_TAC),34,33,32,59,58,57,151,152;
                  !d.
                      p EXP k + 1 <= d /\
                      d < p * m - p EXP k + p EXP k + 1
                      ==> (\d.
                               if primepow d /\ num_divides d m
                               then ln (real_of_num (aprimedivisor d))
                               else (real_of_num 0))
                          d =
                          (\d.
                               if primepow d /\ num_divides d (p * m)
                               then ln (real_of_num (aprimedivisor d))
                               else (real_of_num 0))
                          d [177]
                  proof
                    let d be num;
                    d < p * m - p EXP k + p EXP k + 1
                    ==> p EXP k + 1 <= d
                    ==> (if primepow d /\ num_divides d m
                         then ln (real_of_num (aprimedivisor d))
                         else (real_of_num 0)) =
                        (if primepow d /\ num_divides d (p * m)
                         then ln (real_of_num (aprimedivisor d))
                         else (real_of_num 0)) [178]
                    proof
                      assume d < p * m - p EXP k + p EXP k + 1 [179];
                      assume p EXP k + 1 <= d [180];
                      primepow d
                      ==> (if primepow d /\ num_divides d m
                           then ln (real_of_num (aprimedivisor d))
                           else (real_of_num 0)) =
                          (if primepow d /\ num_divides d (p * m)
                           then ln (real_of_num (aprimedivisor d))
                           else (real_of_num 0)) [181]
                      proof
                        assume primepow d [182];
                        !q.
                            (?k. 1 <= k /\ prime q /\ d = q EXP k)
                            ==> num_divides d (p * m) = num_divides d m [183]
                        proof
                          let q be num;
                          !j.
                              1 <= j /\ prime q /\ d = q EXP j
                              ==> num_divides d (p * m) =
                                  num_divides d m [184]
                          proof
                            let j be num;
                            prime q
                            ==> 1 <= j
                            ==> d = q EXP j
                            ==> num_divides d (p * m) = num_divides d m [185]
                            proof
                              assume prime q [186];
                              assume 1 <= j [187];
                              q = p
                              ==> d = q EXP j
                              ==> num_divides d (p * m) =
                                  num_divides d m [188]
                              proof
                                assume q = p [189];
                                prime p
                                ==> 1 <= j
                                ==> p EXP j <
                                    p * m - p EXP k + p EXP k + 1
                                ==> p EXP k + 1 <= p EXP j
                                ==> num_divides (p EXP j) (p * m) =
                                    num_divides (p EXP j) m [190]
                                proof
                                  assume prime p [191];
                                  assume 1 <= j [192];
                                  assume p EXP j <
                                         p * m - p EXP k + p EXP k + 1 [193];
                                  assume p EXP k + 1 <= p EXP j [194];
                                  num_divides (p EXP j) (p * m) ==> F [195]
                                  proof
                                    assume num_divides (p EXP j)
                                           (p * m) [196];
                                    ~(2 <= p /\ k < j \/
                                      p = 0 /\ ~(k = 0) /\ j = 0) [197]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [PRIME_GE_2; NOT_LT]),34,33,191,59,58,57,194,193,192,191,196;
                                    p EXP k < p EXP j ==> F [198]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LT_EXP]),34,33,191,59,58,57,194,193,192,191,196,197;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) MP_TAC (MATCH_MP (ARITH_RULE (parse_term "a + 1 <= b ==> a < b"))))),34,33,191,59,58,57,194,193,192,191,196,198;
                                  ~num_divides (p EXP j) (p * m) [199]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),34,33,191,59,58,57,194,193,192,191,195;
                                  (num_divides (p EXP j) m
                                   ==> num_divides (p EXP j) (p * m)) /\
                                  ~num_divides (p EXP j) (p * m) [200]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [DIVIDES_LMUL]),34,33,191,59,58,57,194,193,192,191,199;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "(b ==> a) /\\ ~a ==> (a <=> b)"))),34,33,191,59,58,57,194,193,192,191,200;
                                d = p EXP j
                                ==> num_divides d (p * m) =
                                    num_divides d m [201]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),34,33,32,59,58,57,180,179,187,32,190;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_THEN (parse_term "q = p:num") SUBST_ALL_TAC),34,33,32,59,58,57,180,179,187,186,189,201;
                              ~(q = p)
                              ==> d = q EXP j
                              ==> num_divides d (p * m) =
                                  num_divides d m [202]
                              proof
                                assume ~(q = p) [203];
                                ~(q = p)
                                ==> prime q
                                ==> 1 <= j
                                ==> q EXP j <
                                    p * m - p EXP k + p EXP k + 1
                                ==> p EXP k + 1 <= q EXP j
                                ==> num_divides (q EXP j) (p * m) =
                                    num_divides (q EXP j) m [204]
                                proof
                                  assume ~(q = p) [205];
                                  assume prime q [206];
                                  assume 1 <= j [207];
                                  assume q EXP j <
                                         p * m - p EXP k + p EXP k + 1 [208];
                                  assume p EXP k + 1 <= q EXP j [209];
                                  !r.
                                      p * m = q EXP j * r
                                      ==> (?x. m = q EXP j * x) [210]
                                  proof
                                    let r be num;
                                    p * m = q EXP j * r
                                    ==> num_divides p (p * m) =
                                        num_divides p (q EXP j * r)
                                    ==> (?x. m = q EXP j * x) [211]
                                    proof
                                      assume p * m = q EXP j * r [212];
                                      num_divides p (q EXP j * r)
                                      ==> (?x. m = q EXP j * x) [213]
                                      proof
                                        assume num_divides p
                                               (q EXP j * r) [214];
                                        num_divides p (q EXP j) \/
                                        num_divides p r [215]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_DIVPROD]),34,33,32,59,58,57,209,208,207,206,205,212,214;
                                        num_divides p (q EXP j)
                                        ==> (?x. m = q EXP j * x) [216]
                                        proof
                                          assume num_divides p
                                                 (q EXP j) [217];
                                          num_divides p q [218]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_DIVEXP]),34,33,32,59,58,57,209,208,207,206,205,212,214,217;
                                          num_divides p q
                                          ==> (?x. m = q EXP j * x) [219]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [prime; PRIME_1]),34,33,32,59,58,57,209,208,207,206,205,212,214,217;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "p divides q") MP_TAC),34,33,32,59,58,57,209,208,207,206,205,212,214,217,218,219;
                                        num_divides p r
                                        ==> (?x. m = q EXP j * x) [220]
                                        proof
                                          assume num_divides p r [221];
                                          !x.
                                              p * m = q EXP j * p * x
                                              ==> (?x. m = q EXP j * x) [222]
                                          proof
                                            let x be num;
                                            p = 0 \/ m = q EXP j * x
                                            ==> (?x. m = q EXP j * x) [223]
                                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),34,33,32,59,58,57,209,208,207,206,205,214;
                                            p * m = p * q EXP j * x
                                            ==> (?x. m = q EXP j * x) [224]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [EQ_MULT_LCANCEL]),34,33,32,59,58,57,209,208,207,206,205,214,223;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [ARITH_RULE (parse_term "a * b * c = b * a * c:num")]),34,33,32,59,58,57,209,208,207,206,205,214,224;
                                          (?x. r = p * x)
                                          ==> p * m = q EXP j * r
                                          ==> (?x. m = q EXP j * x) [225]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CHOOSE_THEN SUBST1_TAC)),34,33,32,59,58,57,209,208,207,206,205,214,222;
                                          num_divides p r
                                          ==> p * m = q EXP j * r
                                          ==> (?x. m = q EXP j * x) [226]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [divides]),34,33,32,59,58,57,209,208,207,206,205,214,225;
                                          p * m = q EXP j * r
                                          ==> (?x. m = q EXP j * x) [227]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "p divides r")),34,33,32,59,58,57,209,208,207,206,205,214,221,226;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "p * m = q EXP j * r")),34,33,32,59,58,57,209,208,207,206,205,212,214,221,227;
                                        num_divides p (q EXP j) \/
                                        num_divides p r
                                        ==> (?x. m = q EXP j * x) [228]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (DISCH_THEN DISJ_CASES_TAC),34,33,32,59,58,57,209,208,207,206,205,212,214,216,220;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "p divides (q EXP j) \\/ p divides r") MP_TAC),34,33,32,59,58,57,209,208,207,206,205,212,214,215,228;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [DIVIDES_RMUL; DIVIDES_REFL]),34,33,32,59,58,57,209,208,207,206,205,212,213;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (fun th ->
     then_ (ASSUME_TAC th) (MP_TAC (AP_TERM (parse_term "(divides) p") th)))),34,33,32,59,58,57,209,208,207,206,205,211;
                                  (?x. p * m = q EXP j * x)
                                  ==> (?x. m = q EXP j * x) [229]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "r:num") MP_TAC)),34,33,32,59,58,57,209,208,207,206,205,210;
                                  num_divides (q EXP j) (p * m)
                                  ==> num_divides (q EXP j) m [230]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [divides]),34,33,32,59,58,57,209,208,207,206,205,229;
                                  num_divides (q EXP j) m
                                  ==> num_divides (q EXP j) (p * m) [231]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [DIVIDES_LMUL]),34,33,32,59,58,57,209,208,207,206,205;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (EQ_TAC),34,33,32,59,58,57,209,208,207,206,205,230,231;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),34,33,32,59,58,57,180,179,187,186,203,204;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "q = p:num")),34,33,32,59,58,57,180,179,187,186,188,202;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),34,33,32,59,58,57,180,179,185;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "j:num") MP_TAC)),34,33,32,59,58,57,180,179,184;
                        (?p k. 1 <= k /\ prime p /\ d = p EXP k)
                        ==> num_divides d (p * m) = num_divides d m [232]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "q:num") MP_TAC)),34,33,32,59,58,57,180,179,183;
                        primepow d
                        ==> num_divides d (p * m) = num_divides d m [233]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [primepow]),34,33,32,59,58,57,180,179,232;
                        num_divides d (p * m) = num_divides d m [234]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "primepow d")),34,33,32,59,58,57,180,179,182,233;
                        (if num_divides d m
                         then ln (real_of_num (aprimedivisor d))
                         else (real_of_num 0)) =
                        (if num_divides d (p * m)
                         then ln (real_of_num (aprimedivisor d))
                         else (real_of_num 0)) [235] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "d divides (p * m) <=> d divides m")
  (fun th -> REWRITE_TAC [th])),34,33,32,59,58,57,180,179,182,234;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),34,33,32,59,58,57,180,179,182,235;
                      ~primepow d
                      ==> (if primepow d /\ num_divides d m
                           then ln (real_of_num (aprimedivisor d))
                           else (real_of_num 0)) =
                          (if primepow d /\ num_divides d (p * m)
                           then ln (real_of_num (aprimedivisor d))
                           else (real_of_num 0)) [236]
                      proof
                        assume ~primepow d [237];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),34,33,32,59,58,57,180,179,237;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "primepow d")),34,33,32,59,58,57,180,179,181,236;
                    p EXP k + 1 <= d /\
                    d < p * m - p EXP k + p EXP k + 1
                    ==> (if primepow d /\ num_divides d m
                         then ln (real_of_num (aprimedivisor d))
                         else (real_of_num 0)) =
                        (if primepow d /\ num_divides d (p * m)
                         then ln (real_of_num (aprimedivisor d))
                         else (real_of_num 0)) [238]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),34,33,32,59,58,57,178;
                  qed
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD_CLAUSES; LE_0])),34,33,32,59,58,57,238;
                  !r.
                      p EXP k + 1 <= r /\
                      r < p * m - p EXP k + p EXP k + 1
                      ==> (\d.
                               if primepow d /\ num_divides d m
                               then ln (real_of_num (aprimedivisor d))
                               else (real_of_num 0))
                          r =
                          (\d.
                               if primepow d /\ num_divides d (p * m)
                               then ln (real_of_num (aprimedivisor d))
                               else (real_of_num 0))
                          r [239]
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "d:num"))),34,33,32,59,58,57,177;
                  psum (p EXP k + 1,p * m - p EXP k)
                  (\d.
                       if primepow d /\ num_divides d m
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0)) =
                  psum (p EXP k + 1,p * m - p EXP k)
                  (\d.
                       if primepow d /\ num_divides d (p * m)
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0)) [240]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUM_EQ),34,33,32,59,58,57,239;
                  real_add
                  (real_add (ln (real_of_num p))
                  (if primepow (p EXP k) /\ num_divides (p EXP k) m
                   then ln (real_of_num (aprimedivisor (p EXP k)))
                   else (real_of_num 0)))
                  (psum (p EXP k + 1,p * m - p EXP k)
                  (\d.
                       if primepow d /\ num_divides d m
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0))) =
                  real_add
                  (if primepow (p EXP k) /\
                      num_divides (p EXP k) (p * m)
                   then ln (real_of_num (aprimedivisor (p EXP k)))
                   else (real_of_num 0))
                  (psum (p EXP k + 1,p * m - p EXP k)
                  (\d.
                       if primepow d /\ num_divides d (p * m)
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0))) [241]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (BINOP_TAC),34,33,32,59,58,57,176,240;
                  real_add (ln (real_of_num p))
                  (real_add
                   (if primepow (p EXP k) /\ num_divides (p EXP k) m
                    then ln (real_of_num (aprimedivisor (p EXP k)))
                    else (real_of_num 0))
                  (psum (p EXP k + 1,p * m - p EXP k)
                  (\d.
                       if primepow d /\ num_divides d m
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0)))) =
                  real_add
                  (if primepow (p EXP k) /\
                      num_divides (p EXP k) (p * m)
                   then ln (real_of_num (aprimedivisor (p EXP k)))
                   else (real_of_num 0))
                  (psum (p EXP k + 1,p * m - p EXP k)
                  (\d.
                       if primepow d /\ num_divides d (p * m)
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0))) [242]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ADD_ASSOC]),34,33,32,59,58,57,241;
                  real_add (ln (real_of_num p))
                  (real_add
                   (psum (p EXP k,1)
                   (\d.
                        if primepow d /\ num_divides d m
                        then ln (real_of_num (aprimedivisor d))
                        else (real_of_num 0)))
                  (psum (p EXP k + 1,p * m - p EXP k)
                  (\d.
                       if primepow d /\ num_divides d m
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0)))) =
                  real_add
                  (psum (p EXP k,1)
                  (\d.
                       if primepow d /\ num_divides d (p * m)
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0)))
                  (psum (p EXP k + 1,p * m - p EXP k)
                  (\d.
                       if primepow d /\ num_divides d (p * m)
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0))) [243]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUM_1]),34,33,32,59,58,57,242;
                  real_add (ln (real_of_num p))
                  (psum (p EXP k,1 + p * m - p EXP k)
                  (\d.
                       if primepow d /\ num_divides d m
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0))) =
                  psum (p EXP k,1 + p * m - p EXP k)
                  (\d.
                       if primepow d /\ num_divides d (p * m)
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0)) [244]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM SUM_SPLIT]),34,33,32,59,58,57,243;
                  psum (0,p EXP k)
                  (\d.
                       if primepow d /\ num_divides d m
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0)) =
                  psum (0,p EXP k)
                  (\d.
                       if primepow d /\ num_divides d (p * m)
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0)) /\
                  real_add (ln (real_of_num p))
                  (psum (p EXP k,1 + p * m - p EXP k)
                  (\d.
                       if primepow d /\ num_divides d m
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0))) =
                  psum (p EXP k,1 + p * m - p EXP k)
                  (\d.
                       if primepow d /\ num_divides d (p * m)
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0)) [245]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),34,33,32,59,58,57,150,244;
                  real_add (ln (real_of_num p))
                  (real_add
                   (psum (0,p EXP k)
                   (\d.
                        if primepow d /\ num_divides d m
                        then ln (real_of_num (aprimedivisor d))
                        else (real_of_num 0)))
                  (psum (p EXP k,1 + p * m - p EXP k)
                  (\d.
                       if primepow d /\ num_divides d m
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0)))) =
                  real_add
                  (psum (0,p EXP k)
                  (\d.
                       if primepow d /\ num_divides d (p * m)
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0)))
                  (psum (p EXP k,1 + p * m - p EXP k)
                  (\d.
                       if primepow d /\ num_divides d (p * m)
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0))) [246]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term "(a = a') /\\ (l + b = c) ==> (l + a + b = a' + c)"))),34,33,32,59,58,57,245;
                  real_add (ln (real_of_num p))
                  (psum (0,p EXP k + 1 + p * m - p EXP k)
                  (\d.
                       if primepow d /\ num_divides d m
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0))) =
                  psum (0,p EXP k + 1 + p * m - p EXP k)
                  (\d.
                       if primepow d /\ num_divides d (p * m)
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0)) [247]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM SUM_TWO]),34,33,32,59,58,57,246;
                  real_add (ln (real_of_num p))
                  (psum (0,1 + p * m)
                  (\d.
                       if primepow d /\ num_divides d m
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0))) =
                  psum (0,1 + p * m)
                  (\d.
                       if primepow d /\ num_divides d (p * m)
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0)) [248] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "1 + p * m = p EXP k + 1 + (p * m - p EXP k)")
  SUBST1_TAC),34,33,32,59,58,57,81,247;
                  real_add (ln (real_of_num p))
                  (real_sub
                   (psum (0,1 + p * m)
                   (\d.
                        if primepow d /\ num_divides d m
                        then ln (real_of_num (aprimedivisor d))
                        else (real_of_num 0)))
                  (if primepow 0 /\ num_divides 0 m
                   then ln (real_of_num (aprimedivisor 0))
                   else (real_of_num 0))) =
                  real_sub
                  (psum (0,1 + p * m)
                  (\d.
                       if primepow d /\ num_divides d (p * m)
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0)))
                  (if primepow 0 /\ num_divides 0 (p * m)
                   then ln (real_of_num (aprimedivisor 0))
                   else (real_of_num 0)) [249]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [PRIMEPOW_0; REAL_SUB_RZERO]),34,33,32,59,58,57,248;
                  real_add (ln (real_of_num p))
                  (real_sub
                   (psum (0,1 + p * m)
                   (\d.
                        if primepow d /\ num_divides d m
                        then ln (real_of_num (aprimedivisor d))
                        else (real_of_num 0)))
                  (psum (0,1)
                  (\d.
                       if primepow d /\ num_divides d m
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0)))) =
                  real_sub
                  (psum (0,1 + p * m)
                  (\d.
                       if primepow d /\ num_divides d (p * m)
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0)))
                  (psum (0,1)
                  (\d.
                       if primepow d /\ num_divides d (p * m)
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0))) [250]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUM_1]),34,33,32,59,58,57,249;
                  real_add (ln (real_of_num p))
                  (psum (1,p * m)
                  (\d.
                       if primepow d /\ num_divides d m
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0))) =
                  psum (1,p * m)
                  (\d.
                       if primepow d /\ num_divides d (p * m)
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0)) [251]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SUM_DIFF]),34,33,32,59,58,57,250;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "sum (1,m)\n     (\\d. if primepow d /\\ d divides m then ln (&(aprimedivisor d)) else &0) =\n    sum (1,p * m)\n     (\\d. if primepow d /\\ d divides m then ln (&(aprimedivisor d)) else &0)")
  SUBST1_TAC),34,33,32,59,58,57,79,251;
                (?m'.
                     (1 <= m' /\ num_divides (p EXP m') (p * m)) /\
                     (!k.
                          1 <= k /\ num_divides (p EXP k) (p * m)
                          ==> k <= m'))
                ==> real_add (ln (real_of_num p))
                    (psum (1,m)
                    (\d.
                         if primepow d /\ num_divides d m
                         then ln (real_of_num (aprimedivisor d))
                         else (real_of_num 0))) =
                    psum (1,p * m)
                    (\d.
                         if primepow d /\ num_divides d (p * m)
                         then ln (real_of_num (aprimedivisor d))
                         else (real_of_num 0)) [252]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "k:num") STRIP_ASSUME_TAC)),34,33,32,56;
                (?k. 1 <= k /\ num_divides (p EXP k) (p * m)) /\
                (?k.
                     !j.
                         1 <= j /\ num_divides (p EXP j) (p * m)
                         ==> j <= k)
                ==> real_add (ln (real_of_num p))
                    (psum (1,m)
                    (\d.
                         if primepow d /\ num_divides d m
                         then ln (real_of_num (aprimedivisor d))
                         else (real_of_num 0))) =
                    psum (1,p * m)
                    (\d.
                         if primepow d /\ num_divides d (p * m)
                         then ln (real_of_num (aprimedivisor d))
                         else (real_of_num 0)) [253]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [num_MAX]),34,33,32,252;
                (?k.
                     !j.
                         1 <= j /\ num_divides (p EXP j) (p * m)
                         ==> j <= k)
                ==> (?k. 1 <= k /\ num_divides (p EXP k) (p * m))
                ==> real_add (ln (real_of_num p))
                    (psum (1,m)
                    (\d.
                         if primepow d /\ num_divides d m
                         then ln (real_of_num (aprimedivisor d))
                         else (real_of_num 0))) =
                    psum (1,p * m)
                    (\d.
                         if primepow d /\ num_divides d (p * m)
                         then ln (real_of_num (aprimedivisor d))
                         else (real_of_num 0)) [254]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC I [TAUT (parse_term "a ==> b ==> c <=> b /\\ a ==> c")]),34,33,32,253;
                (?k. 1 <= k /\ num_divides (p EXP k) (p * m))
                ==> real_add (ln (real_of_num p))
                    (psum (1,m)
                    (\d.
                         if primepow d /\ num_divides d m
                         then ln (real_of_num (aprimedivisor d))
                         else (real_of_num 0))) =
                    psum (1,p * m)
                    (\d.
                         if primepow d /\ num_divides d (p * m)
                         then ln (real_of_num (aprimedivisor d))
                         else (real_of_num 0)) [255] by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "?k. !j. 1 <= j /\\ (p EXP j) divides (p * m) ==> j <= k")
  MP_TAC),34,33,32,55,254;
                real_add (ln (real_of_num p))
                (psum (1,m)
                (\d.
                     if primepow d /\ num_divides d m
                     then ln (real_of_num (aprimedivisor d))
                     else (real_of_num 0))) =
                psum (1,p * m)
                (\d.
                     if primepow d /\ num_divides d (p * m)
                     then ln (real_of_num (aprimedivisor d))
                     else (real_of_num 0)) [256]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?k. 1 <= k /\\ (p EXP k) divides (p * m)") MP_TAC),34,33,32,39,255;
                ln (real_of_num m) =
                psum (1,m)
                (\d.
                     if primepow d /\ num_divides d m
                     then ln (real_of_num (aprimedivisor d))
                     else (real_of_num 0))
                ==> real_add (ln (real_of_num p))
                    (psum (1,m)
                    (\d.
                         if primepow d /\ num_divides d m
                         then ln (real_of_num (aprimedivisor d))
                         else (real_of_num 0))) =
                    psum (1,p * m)
                    (\d.
                         if primepow d /\ num_divides d (p * m)
                         then ln (real_of_num (aprimedivisor d))
                         else (real_of_num 0)) [257]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),34,33,32,256;
                ln (real_of_num m) =
                psum (1,m)
                (\d.
                     if primepow d /\ num_divides d m
                     then ln (real_of_num (aprimedivisor d))
                     else (real_of_num 0))
                ==> ln (real_mul (real_of_num p) (real_of_num m)) =
                    psum (1,p * m)
                    (\d.
                         if primepow d /\ num_divides d (p * m)
                         then ln (real_of_num (aprimedivisor d))
                         else (real_of_num 0)) [258]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC
  [LN_MUL; REAL_OF_NUM_LT; ARITH_RULE (parse_term "0 < n <=> ~(n = 0)")]),34,33,32,257;
                ln (real_of_num m) =
                psum (1,m)
                (\d.
                     if primepow d /\ num_divides d m
                     then ln (real_of_num (aprimedivisor d))
                     else (real_of_num 0))
                ==> ln (real_of_num (p * m)) =
                    psum (1,p * m)
                    (\d.
                         if primepow d /\ num_divides d (p * m)
                         then ln (real_of_num (aprimedivisor d))
                         else (real_of_num 0)) [259]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_MUL]),34,33,32,258;
                (~(m = 0)
                 ==> ln (real_of_num m) =
                     psum (1,m)
                     (\d.
                          if primepow d /\ num_divides d m
                          then ln (real_of_num (aprimedivisor d))
                          else (real_of_num 0)))
                ==> ln (real_of_num (p * m)) =
                    psum (1,p * m)
                    (\d.
                         if primepow d /\ num_divides d (p * m)
                         then ln (real_of_num (aprimedivisor d))
                         else (real_of_num 0)) [260]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),34,33,32,259;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ANTS_TAC),34,33,32,37,260;
              (m < p * m
               ==> ~(m = 0)
               ==> ln (real_of_num m) =
                   psum (1,m)
                   (\d.
                        if primepow d /\ num_divides d m
                        then ln (real_of_num (aprimedivisor d))
                        else (real_of_num 0)))
              ==> ln (real_of_num (p * m)) =
                  psum (1,p * m)
                  (\d.
                       if primepow d /\ num_divides d (p * m)
                       then ln (real_of_num (aprimedivisor d))
                       else (real_of_num 0)) [261]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [MULT_EQ_0; DE_MORGAN_THM])),29,28,27,31;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "m:num")))),30,29,28,27,261;
            (?x. n = p * x)
            ==> ln (real_of_num n) =
                psum (1,n)
                (\d.
                     if primepow d /\ num_divides d n
                     then ln (real_of_num (aprimedivisor d))
                     else (real_of_num 0)) [262]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "m:num") SUBST_ALL_TAC)),5,4,22,25,26;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [divides]),5,4,22,25,262;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),5,4,22,24;
        (?p. prime p /\ num_divides p n)
        ==> ln (real_of_num n) =
            psum (1,n)
            (\d.
                 if primepow d /\ num_divides d n
                 then ln (real_of_num (aprimedivisor d))
                 else (real_of_num 0)) [263]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "p:num") MP_TAC)),5,4,22,23;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP PRIME_FACTOR))),5,4,22,263;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "n = 1")),5,4,6,21;
  qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC num_WF),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The key expansion using the Mangoldt function.                            *)
(* ------------------------------------------------------------------------- *)

let MANGOLDT = Miz3_inline.prove
 (`!n. ln(&(FACT n)) = sum(1,n) (\d. mangoldt(d) * floor(&n / &d))`,
  ("@binding:100/bertrand.ml:668:4:MANGOLDT:0", {miz|forall n. ln (&(FACT n)) = sum (1,n) (\d. mangoldt d * floor (&n / &d))
proof
  let n be num;
  exists y.
      sum (1,n) (\d. ln (&d)) = y /\
      y = sum (1,n) (\d. mangoldt d * floor (&n / &d)) [sufficient2]
  proof
    take sum (1,n)
    (\m.
         sum (1,n)
         (\d.
              if primepow d /\ d divides m
              then ln (&(aprimedivisor d))
              else &0));
    thus sum (1,n) (\d. ln (&d)) =
    sum (1,n)
    (\m.
         sum (1,n)
         (\d.
              if primepow d /\ d divides m
              then ln (&(aprimedivisor d))
              else &0))
    proof
      now [sufficient69]
        let d be num;
        thus 1 <= d /\ d < n + 1
        ==> (\d. ln (&d)) d =
            (\m.
                 sum (1,n)
                 (\d.
                      if primepow d /\ d divides m
                      then ln (&(aprimedivisor d))
                      else &0))
            d
        proof
          assume 1 <= d /\ d < n + 1 [hyp17];
          1 <= d [part7] by MESON_TAC, hyp17;
          d < n + 1 [part8] by MESON_TAC, hyp17;
          n = d + n - d [fact4] by MATCH_MP (ARITH_RULE `d < n + 1 ==> (n = d + (n - d))`), part8;
          exists y.
              sum (1 + d,n - d)
              (\d'.
                   if primepow d' /\ d' divides d
                   then ln (&(aprimedivisor d'))
                   else &0) =
              y /\
              y = &0 [sufficient75]
          proof
            take sum (1 + d,n - d) (\k. &0);
            thus sum (1 + d,n - d)
            (\d'.
                 if primepow d' /\ d' divides d
                 then ln (&(aprimedivisor d'))
                 else &0) =
            sum (1 + d,n - d) (\k. &0)
            proof
              forall r.
                  1 + d <= r /\ r < n - d + 1 + d
                  ==> (\d'.
                           if primepow d' /\ d' divides d
                           then ln (&(aprimedivisor d'))
                           else &0)
                      r =
                      (\k. &0) r [sufficient76]
              proof
                let r be num;
                assume 1 + d <= r /\ r < n - d + 1 + d [hyp18];
                1 + d <= r [part9] by MESON_TAC, hyp18;
                r < n - d + 1 + d [part10] by MESON_TAC, hyp18;
                (if primepow r /\ r divides d then ln (&(aprimedivisor r)) else &0) =
                &0 [sufficient77]
                proof
                  cases;
                  suppose primepow r /\ r divides d [case_hyp9];
                    ln (&(aprimedivisor r)) = &0 [reduced3] by ASM_MESON_TAC
                      [DIVIDES_LE;
                      ARITH_RULE
                        `1 <= d /\ 1 + d <= r /\ (r <= d \/ (d = 0)) ==> F`], part7, part8, part9, part10, case_hyp9;
                  qed by REWRITE_TAC, case_hyp9, reduced3;
                  suppose ~(primepow r /\ r divides d) [case_hyp10];
                  qed by REWRITE_TAC, case_hyp10;
                end;
              qed by REWRITE_TAC [], sufficient77;
            qed by MATCH_MP_TAC SUM_EQ, sufficient76;
            thus sum (1 + d,n - d) (\k. &0) = &0 by REWRITE_TAC [SUM_0];
          end;
          sum (1 + d,n - d)
          (\d'.
               if primepow d' /\ d' divides d
               then ln (&(aprimedivisor d'))
               else &0) =
          &0 [sufficient74] by MATCH_MP_TAC EQ_TRANS, sufficient75;
          sum (1,d)
          (\d'.
               if primepow d' /\ d' divides d
               then ln (&(aprimedivisor d'))
               else &0) =
          sum (1,d)
          (\d'.
               if primepow d' /\ d' divides d
               then ln (&(aprimedivisor d'))
               else &0) +
          sum (1 + d,n - d)
          (\d'.
               if primepow d' /\ d' divides d
               then ln (&(aprimedivisor d'))
               else &0) [sufficient73] by REWRITE_TAC [REAL_ARITH `(a = a + b) <=> (b = &0)`], sufficient74;
          sum (1,d)
          (\d'.
               if primepow d' /\ d' divides d
               then ln (&(aprimedivisor d'))
               else &0) =
          sum (1,d + n - d)
          (\d'.
               if primepow d' /\ d' divides d
               then ln (&(aprimedivisor d'))
               else &0) [sufficient72] by REWRITE_TAC [GSYM SUM_SPLIT], sufficient73;
          n = d + n - d
          ==> sum (1,d)
              (\d'.
                   if primepow d' /\ d' divides d
                   then ln (&(aprimedivisor d'))
                   else &0) =
              sum (1,n)
              (\d'.
                   if primepow d' /\ d' divides d
                   then ln (&(aprimedivisor d'))
                   else &0) [sufficient71] by DISCH_THEN
            (fun th -> GEN_REWRITE_TAC ((o) ((o) RAND_CONV LAND_CONV) RAND_CONV) [th]), part7, part8, sufficient72;
          sum (1,d)
          (\d'.
               if primepow d' /\ d' divides d
               then ln (&(aprimedivisor d'))
               else &0) =
          sum (1,n)
          (\d'.
               if primepow d' /\ d' divides d
               then ln (&(aprimedivisor d'))
               else &0) [sufficient70] by MATCH_MP_TAC, sufficient71, fact4;
        qed by ASM_SIMP_TAC [LN_PRIMEFACT; ARITH_RULE `~(n = 0) <=> 1 <= n`], part7, part8, sufficient70;
      end;
      forall r.
          1 <= r /\ r < n + 1
          ==> (\d. ln (&d)) r =
              (\m.
                   sum (1,n)
                   (\d.
                        if primepow d /\ d divides m
                        then ln (&(aprimedivisor d))
                        else &0))
              r [sufficient68] by X_GEN_TAC `d:num`, sufficient69;
    qed by MATCH_MP_TAC SUM_EQ, sufficient68;
    thus sum (1,n)
    (\m.
         sum (1,n)
         (\d.
              if primepow d /\ d divides m
              then ln (&(aprimedivisor d))
              else &0)) =
    sum (1,n) (\d. mangoldt d * floor (&n / &d))
    proof
      now [sufficient5]
        let d be num;
        thus 1 <= d /\ d < n + 1
        ==> (\d.
                 sum (1,n)
                 (\m.
                      if primepow d /\ d divides m
                      then ln (&(aprimedivisor d))
                      else &0))
            d =
            (\d. mangoldt d * floor (&n / &d)) d
        proof
          assume 1 <= d /\ d < n + 1 [hyp];
          1 <= d [part] by MESON_TAC, hyp;
          d < n + 1 [part2] by MESON_TAC, hyp;
          sum (1,n)
          (\m. if primepow d /\ d divides m then ln (&(aprimedivisor d)) else &0) =
          (if primepow d then ln (&(aprimedivisor d)) else &0) * floor (&n / &d) [sufficient7]
          proof
            cases;
            suppose primepow d [case_hyp];
              ~(d = 0) [fact] by MATCH_MP (ARITH_RULE `1 <= d ==> ~(d = 0)`), part;
              now [sufficient12]
                let q r be num;
                assume n DIV d = q [hyp2];
                assume n MOD d = r [hyp3];
                thus n = q * d + r /\ r < d
                ==> sum (1,n) (\m. if d divides m then ln (&(aprimedivisor d)) else &0) =
                    ln (&(aprimedivisor d)) * floor (&n / &d)
                proof
                  now [sufficient13]
                    assume d < (q * d + r) + 1 [hyp4];
                    assume (q * d + r) DIV d = q [hyp5];
                    assume (q * d + r) MOD d = r [hyp6];
                    assume r < d [hyp7];
                    thus sum (1,q * d + r)
                    (\m. if d divides m then ln (&(aprimedivisor d)) else &0) =
                    ln (&(aprimedivisor d)) * floor (&(q * d + r) / &d)
                    proof
                      floor (&(q * d + r) / &d) = &q [first]
                      proof
                        r < d ==> q * d <= q * d + r /\ q * d + r < (q + 1) * d [sufficient19] by ARITH_TAC, part, hyp4, case_hyp, hyp5, hyp6;
                        q * d <= q * d + r /\ q * d + r < (q + 1) * d [sufficient18] by MATCH_MP_TAC, sufficient19, hyp7;
                        &(q * d) <= &(q * d + r) /\ &(q * d + r) < &((q + 1) * d) [sufficient17] by REWRITE_TAC [REAL_OF_NUM_LE; REAL_OF_NUM_LT], sufficient18;
                        &q * &d <= &(q * d + r) /\ &(q * d + r) < (&q + &1) * &d [sufficient16] by REWRITE_TAC [REAL_OF_NUM_ADD; REAL_OF_NUM_MUL], sufficient17;
                        &q <= &(q * d + r) / &d /\ &(q * d + r) / &d < &q + &1 [sufficient15] by ASM_SIMP_TAC
                          [REAL_LE_RDIV_EQ;
                          REAL_LT_LDIV_EQ;
                          REAL_OF_NUM_LT;
                          ARITH_RULE `0 < d <=> 1 <= d`], part, hyp4, case_hyp, hyp5, hyp6, hyp7, sufficient16;
                        integer (&q) /\ &q <= &(q * d + r) / &d /\ &(q * d + r) / &d < &q + &1 [sufficient14] by REWRITE_TAC [INTEGER_CLOSED], sufficient15;
                      qed by ONCE_REWRITE_TAC [GSYM FLOOR_UNIQUE], sufficient14;
                      sum (1,q * d + r)
                      (\m. if d divides m then ln (&(aprimedivisor d)) else &0) =
                      ln (&(aprimedivisor d)) * &q [second]
                      proof
                        sum (1 + q * d,r)
                        (\m. if d divides m then ln (&(aprimedivisor d)) else &0) =
                        &0 /\
                        sum (1,q * d) (\m. if d divides m then ln (&(aprimedivisor d)) else &0) =
                        ln (&(aprimedivisor d)) * &q [sufficient21]
                        proof
                          thus sum (1 + q * d,r)
                          (\m. if d divides m then ln (&(aprimedivisor d)) else &0) =
                          &0
                          proof
                            exists y.
                                sum (1 + q * d,r)
                                (\m. if d divides m then ln (&(aprimedivisor d)) else &0) =
                                y /\
                                y = &0 [sufficient52]
                            proof
                              take sum (1 + q * d,r) (\x. &0);
                              thus sum (1 + q * d,r)
                              (\m. if d divides m then ln (&(aprimedivisor d)) else &0) =
                              sum (1 + q * d,r) (\x. &0)
                              proof
                                now [sufficient55]
                                  let s be num;
                                  thus 1 + q * d <= s /\ s < r + 1 + q * d
                                  ==> (if d divides s then ln (&(aprimedivisor d)) else &0) = &0
                                  proof
                                    assume 1 + q * d <= s /\ s < r + 1 + q * d [hyp12];
                                    1 + q * d <= s [part5] by MESON_TAC, hyp12;
                                    s < r + 1 + q * d [part6] by MESON_TAC, hyp12;
                                    cases;
                                    suppose d divides s [case_hyp6];
                                      now [sufficient58]
                                        let t be num;
                                        assume 1 + q * d <= d * t [hyp13];
                                        assume d * t < r + 1 + q * d [hyp14];
                                        thus ln (&(aprimedivisor d)) = &0
                                        proof
                                          q * d < t * d [fact3] by MATCH_MP (ARITH_RULE `1 + x <= y * z ==> x < z * y`), hyp13;
                                          now [sufficient62]
                                            let e be num;
                                            assume d * (q + SUC e) < r + 1 + q * d [hyp15];
                                            thus ln (&(aprimedivisor d)) = &0
                                            proof
                                              ~(ln (&(aprimedivisor d)) = &0) ==> ~(d * (q + SUC e) < r + 1 + q * d) [sufficient64]
                                              proof
                                                assume ~(ln (&(aprimedivisor d)) = &0) [hyp16];
                                                d <= r ==> false [sufficient67] by ASM_REWRITE_TAC [NOT_LE], part, hyp4, case_hyp, hyp5, hyp6, hyp7, hyp16;
                                                ~(d + d * e <= r) [sufficient66] by DISCH_THEN
                                                  ((o) MP_TAC
                                                     (MATCH_MP (ARITH_RULE `a + b <= c ==> a <= c:num`))), part, hyp4, case_hyp, hyp5, hyp6, hyp7, hyp16, sufficient67;
                                                ~(d * q + d + d * e < r + 1 + q * d) [sufficient65] by REWRITE_TAC [ARITH_RULE `d * q + x < y + 1 + q * d <=> x <= y`], sufficient66;
                                              qed by REWRITE_TAC [LEFT_ADD_DISTRIB; MULT_CLAUSES; GSYM ADD_ASSOC], sufficient65;
                                              d * (q + SUC e) < r + 1 + q * d ==> ln (&(aprimedivisor d)) = &0 [sufficient63] by ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM], sufficient64;
                                            qed by MATCH_MP_TAC, sufficient63, hyp15;
                                          end;
                                          (exists d. t = q + SUC d) ==> ln (&(aprimedivisor d)) = &0 [sufficient61] by DISCH_THEN (X_CHOOSE_THEN `e:num` SUBST_ALL_TAC), part, hyp4, case_hyp, hyp5, hyp6, hyp7, hyp14, sufficient62;
                                          q < t ==> ln (&(aprimedivisor d)) = &0 [sufficient60] by REWRITE_TAC [LT_EXISTS], sufficient61;
                                          q * d < t * d ==> ln (&(aprimedivisor d)) = &0 [sufficient59] by ASM_SIMP_TAC [LT_MULT_RCANCEL; ARITH_RULE `1 <= d ==> ~(d = 0)`], part, hyp4, case_hyp, hyp5, hyp6, hyp7, hyp14, sufficient60;
                                        qed by MATCH_MP_TAC, sufficient59, fact3;
                                      end;
                                      (exists x. s = d * x) ==> ln (&(aprimedivisor d)) = &0 [sufficient57] by DISCH_THEN (X_CHOOSE_THEN `t:num` SUBST_ALL_TAC), part, hyp4, case_hyp, hyp5, hyp6, hyp7, part5, part6, sufficient58;
                                      d divides s ==> ln (&(aprimedivisor d)) = &0 [sufficient56] by REWRITE_TAC [divides], sufficient57;
                                      ln (&(aprimedivisor d)) = &0 [reduced2] by MATCH_MP_TAC, sufficient56, case_hyp6;
                                    qed by REWRITE_TAC, case_hyp6, reduced2;
                                    suppose ~(d divides s) [case_hyp7];
                                    qed by REWRITE_TAC, case_hyp7;
                                  end;
                                end;
                                forall r'.
                                    1 + q * d <= r' /\ r' < r + 1 + q * d
                                    ==> (if d divides r' then ln (&(aprimedivisor d)) else &0) = &0 [sufficient54] by X_GEN_TAC `s:num`, part, hyp4, case_hyp, hyp5, hyp6, hyp7, sufficient55;
                                forall r'.
                                    1 + q * d <= r' /\ r' < r + 1 + q * d
                                    ==> (\m. if d divides m then ln (&(aprimedivisor d)) else &0) r' =
                                        (\x. &0) r' [sufficient53] by REWRITE_TAC [], sufficient54;
                              qed by MATCH_MP_TAC SUM_EQ, sufficient53;
                              thus sum (1 + q * d,r) (\x. &0) = &0 by REWRITE_TAC [SUM_0];
                            end;
                          qed by MATCH_MP_TAC EQ_TRANS, sufficient52;
                          thus sum (1,q * d) (\m. if d divides m then ln (&(aprimedivisor d)) else &0) =
                          ln (&(aprimedivisor d)) * &q
                          proof
                            exists y.
                                sum (0,q)
                                (\m.
                                     sum (m * d,d)
                                     (\m. if d divides m then ln (&(aprimedivisor d)) else &0)) =
                                y /\
                                y = ln (&(aprimedivisor d)) * &q [sufficient28]
                            proof
                              take sum (0,q) (\x. ln (&(aprimedivisor d)));
                              thus sum (0,q)
                              (\m.
                                   sum (m * d,d)
                                   (\m. if d divides m then ln (&(aprimedivisor d)) else &0)) =
                              sum (0,q) (\x. ln (&(aprimedivisor d)))
                              proof
                                now [sufficient30]
                                  let m be num;
                                  thus 0 <= m /\ m < q + 0
                                  ==> (\m.
                                           sum (m * d,d)
                                           (\m. if d divides m then ln (&(aprimedivisor d)) else &0))
                                      m =
                                      (\x. ln (&(aprimedivisor d))) m
                                  proof
                                    assume 0 <= m /\ m < q + 0 [hyp8];
                                    0 <= m [part3] by MESON_TAC, hyp8;
                                    m < q + 0 [part4] by MESON_TAC, hyp8;
                                    d = 1 + d - 1 [fact2] by MATCH_MP (ARITH_RULE `1 <= d ==> (d = 1 + (d - 1))`), part;
                                    exists y.
                                        sum (m * d + 1,d - 1)
                                        (\m. if d divides m then ln (&(aprimedivisor d)) else &0) =
                                        y /\
                                        y = &0 [sufficient37]
                                    proof
                                      take sum (m * d + 1,d - 1) (\x. &0);
                                      thus sum (m * d + 1,d - 1)
                                      (\m. if d divides m then ln (&(aprimedivisor d)) else &0) =
                                      sum (m * d + 1,d - 1) (\x. &0)
                                      proof
                                        now [sufficient39]
                                          let s be num;
                                          thus m * d + 1 <= s /\ s < d - 1 + m * d + 1
                                          ==> (\m. if d divides m then ln (&(aprimedivisor d)) else &0) s =
                                              (\x. &0) s
                                          proof
                                            now [sufficient40]
                                              assume s < d - 1 + m * d + 1 [hyp9];
                                              thus m * d + 1 <= s
                                              ==> (\m. if d divides m then ln (&(aprimedivisor d)) else &0) s =
                                                  (\x. &0) s
                                              proof
                                                now [sufficient44]
                                                  let t be num;
                                                  assume t + m * d + 1 < d - 1 + m * d + 1 [hyp10];
                                                  thus (if d divides t + m * d + 1 then ln (&(aprimedivisor d)) else &0) = &0
                                                  proof
                                                    cases;
                                                    suppose d divides t + m * d + 1 [case_hyp2];
                                                      ~(d divides t + 1) [first2]
                                                      proof
                                                        d divides t + m * d + 1 ==> t < d - 1 ==> ~(d <= t + 1 \/ t + 1 = 0) [sufficient48]
                                                        proof
                                                          cases;
                                                          suppose t = 0 [case_hyp3];
                                                            d divides m * d + 1 ==> 0 < d - 1 ==> ~(d <= 1 \/ 1 = 0) [sufficient49] by ASM_MESON_TAC
                                                              [DIVIDES_REFL;
                                                              DIVIDES_LMUL;
                                                              DIVIDES_ADD_REVR;
                                                              DIVIDES_ONE;
                                                              PRIMEPOW_GE_2;
                                                              NUM_REDUCE_CONV `2 <= 1`], part, hyp4, case_hyp, hyp5, hyp6, hyp7, part3, part4, case_hyp3;
                                                          qed by ASM_REWRITE_TAC [ADD_CLAUSES], part, hyp4, case_hyp, hyp5, hyp6, hyp7, part3, part4, case_hyp3, sufficient49;
                                                          suppose ~(t = 0) [case_hyp4];
                                                            assume d divides t + m * d + 1 [hyp11];
                                                          qed by ARITH_TAC, part, hyp4, case_hyp, hyp5, hyp6, hyp7, part3, part4, case_hyp4, hyp11;
                                                        end;
                                                        t < d - 1 ==> ~(d <= t + 1 \/ t + 1 = 0) [sufficient47] by MATCH_MP_TAC, sufficient48, case_hyp2;
                                                        t + m * d + 1 < d - 1 + m * d + 1 ==> d <= t + 1 \/ t + 1 = 0 ==> false [sufficient46] by REWRITE_TAC [LT_ADD_RCANCEL], sufficient47;
                                                        d <= t + 1 \/ t + 1 = 0 ==> false [sufficient45] by MATCH_MP_TAC, sufficient46, hyp10;
                                                      qed by DISCH_THEN ((o) MP_TAC (MATCH_MP DIVIDES_LE)), part, hyp4, case_hyp, hyp5, hyp6, hyp7, part3, part4, hyp10, case_hyp2, sufficient45;
                                                      ~(d divides t + 1) ==> ln (&(aprimedivisor d)) = &0 [second2]
                                                      proof
                                                        d divides (t + 1) + m * d
                                                        ==> ~(d divides t + 1)
                                                        ==> ln (&(aprimedivisor d)) = &0 [sufficient51] by MESON_TAC [DIVIDES_REFL; DIVIDES_LMUL; DIVIDES_ADD_REVL], part, hyp4, case_hyp, hyp5, hyp6, hyp7, part3, part4, hyp10;
                                                        d divides t + m * d + 1
                                                        ==> ~(d divides t + 1)
                                                        ==> ln (&(aprimedivisor d)) = &0 [sufficient50] by ONCE_REWRITE_TAC [ARITH_RULE `t + m * d + 1 = (t + 1) + m * d`], sufficient51;
                                                      qed by MATCH_MP_TAC, sufficient50, case_hyp2;
                                                      ln (&(aprimedivisor d)) = &0 [reduced] by SUBGOAL_THEN `~(d divides (t + 1))` MP_TAC, part, hyp4, case_hyp, hyp5, hyp6, hyp7, part3, part4, hyp10, case_hyp2, first2, second2;
                                                    qed by REWRITE_TAC, case_hyp2, reduced;
                                                    suppose ~(d divides t + m * d + 1) [case_hyp5];
                                                    qed by REWRITE_TAC, case_hyp5;
                                                  end;
                                                end;
                                                (exists d'. s = d' + m * d + 1)
                                                ==> (if d divides s then ln (&(aprimedivisor d)) else &0) = &0 [sufficient43] by DISCH_THEN (X_CHOOSE_THEN `t:num` SUBST_ALL_TAC), part, hyp4, case_hyp, hyp5, hyp6, hyp7, part3, part4, hyp9, sufficient44;
                                                (exists d'. s = (m * d + 1) + d')
                                                ==> (if d divides s then ln (&(aprimedivisor d)) else &0) = &0 [sufficient42] by ONCE_REWRITE_TAC [ADD_SYM], sufficient43;
                                                (exists d'. s = (m * d + 1) + d')
                                                ==> (\m. if d divides m then ln (&(aprimedivisor d)) else &0) s =
                                                    (\x. &0) s [sufficient41] by REWRITE_TAC [], sufficient42;
                                              qed by GEN_REWRITE_TAC LAND_CONV [LE_EXISTS], part, hyp4, case_hyp, hyp5, hyp6, hyp7, part3, part4, hyp9, sufficient41;
                                            end;
                                          qed by DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC), part, hyp4, case_hyp, hyp5, hyp6, hyp7, part3, part4, sufficient40;
                                        end;
                                        forall r.
                                            m * d + 1 <= r /\ r < d - 1 + m * d + 1
                                            ==> (\m. if d divides m then ln (&(aprimedivisor d)) else &0) r =
                                                (\x. &0) r [sufficient38] by X_GEN_TAC `s:num`, part, hyp4, case_hyp, hyp5, hyp6, hyp7, part3, part4, sufficient39;
                                      qed by MATCH_MP_TAC SUM_EQ, sufficient38;
                                      thus sum (m * d + 1,d - 1) (\x. &0) = &0 by REWRITE_TAC [SUM_0];
                                    end;
                                    sum (m * d + 1,d - 1)
                                    (\m. if d divides m then ln (&(aprimedivisor d)) else &0) =
                                    &0 [sufficient36] by MATCH_MP_TAC EQ_TRANS, sufficient37;
                                    ln (&(aprimedivisor d)) +
                                    sum (m * d + 1,d - 1)
                                    (\m. if d divides m then ln (&(aprimedivisor d)) else &0) =
                                    ln (&(aprimedivisor d)) [sufficient35] by MATCH_MP_TAC (REAL_ARITH `(b = &0) ==> (a + b = a)`), sufficient36;
                                    (if d divides m * d then ln (&(aprimedivisor d)) else &0) +
                                    sum (m * d + 1,d - 1)
                                    (\m. if d divides m then ln (&(aprimedivisor d)) else &0) =
                                    ln (&(aprimedivisor d)) [sufficient34] by SIMP_TAC [DIVIDES_LMUL; DIVIDES_REFL], part, hyp4, case_hyp, hyp5, hyp6, hyp7, part3, part4, sufficient35;
                                    sum (m * d,1 + d - 1)
                                    (\m. if d divides m then ln (&(aprimedivisor d)) else &0) =
                                    ln (&(aprimedivisor d)) [sufficient33] by REWRITE_TAC [GSYM SUM_SPLIT; SUM_1], sufficient34;
                                    d = 1 + d - 1
                                    ==> sum (m * d,d)
                                        (\m. if d divides m then ln (&(aprimedivisor d)) else &0) =
                                        ln (&(aprimedivisor d)) [sufficient32] by DISCH_THEN
                                      (fun th -> GEN_REWRITE_TAC ((o) (funpow 2 LAND_CONV) RAND_CONV) [th]), part, hyp4, case_hyp, hyp5, hyp6, hyp7, part3, part4, sufficient33;
                                    sum (m * d,d) (\m. if d divides m then ln (&(aprimedivisor d)) else &0) =
                                    ln (&(aprimedivisor d)) [sufficient31] by MATCH_MP_TAC, sufficient32, fact2;
                                  qed by REWRITE_TAC [], sufficient31;
                                end;
                                forall r.
                                    0 <= r /\ r < q + 0
                                    ==> (\m.
                                             sum (m * d,d)
                                             (\m. if d divides m then ln (&(aprimedivisor d)) else &0))
                                        r =
                                        (\x. ln (&(aprimedivisor d))) r [sufficient29] by X_GEN_TAC `m:num`, part, hyp4, case_hyp, hyp5, hyp6, hyp7, sufficient30;
                              qed by MATCH_MP_TAC SUM_EQ, sufficient29;
                              thus sum (0,q) (\x. ln (&(aprimedivisor d))) = ln (&(aprimedivisor d)) * &q by REWRITE_TAC [SUM_CONST; REAL_MUL_AC];
                            end;
                            sum (0,q)
                            (\m.
                                 sum (m * d,d)
                                 (\m. if d divides m then ln (&(aprimedivisor d)) else &0)) =
                            ln (&(aprimedivisor d)) * &q [sufficient27] by MATCH_MP_TAC EQ_TRANS, sufficient28;
                            sum (0,q * d) (\m. if d divides m then ln (&(aprimedivisor d)) else &0) =
                            ln (&(aprimedivisor d)) * &q [sufficient26] by REWRITE_TAC [GSYM SUM_GROUP], sufficient27;
                            (sum (0,q * d)
                             (\m. if d divides m then ln (&(aprimedivisor d)) else &0) +
                             ln (&(aprimedivisor d))) -
                            ln (&(aprimedivisor d)) =
                            ln (&(aprimedivisor d)) * &q [sufficient25] by REWRITE_TAC [REAL_ARITH `(a + b) - b = a`], sufficient26;
                            (sum (0,q * d)
                             (\m. if d divides m then ln (&(aprimedivisor d)) else &0) +
                             sum (q * d,1)
                             (\m. if d divides m then ln (&(aprimedivisor d)) else &0)) -
                            sum (0,1) (\m. if d divides m then ln (&(aprimedivisor d)) else &0) =
                            ln (&(aprimedivisor d)) * &q [sufficient24] by SIMP_TAC [SUM_1; DIVIDES_0; DIVIDES_LMUL; DIVIDES_REFL], part, hyp4, case_hyp, hyp5, hyp6, hyp7, sufficient25;
                            sum (0,q * d + 1)
                            (\m. if d divides m then ln (&(aprimedivisor d)) else &0) -
                            sum (0,1) (\m. if d divides m then ln (&(aprimedivisor d)) else &0) =
                            ln (&(aprimedivisor d)) * &q [sufficient23] by REWRITE_TAC [GSYM SUM_TWO], sufficient24;
                            sum (0,1 + q * d)
                            (\m. if d divides m then ln (&(aprimedivisor d)) else &0) -
                            sum (0,1) (\m. if d divides m then ln (&(aprimedivisor d)) else &0) =
                            ln (&(aprimedivisor d)) * &q [sufficient22] by ONCE_REWRITE_TAC [ADD_SYM], sufficient23;
                          qed by ONCE_REWRITE_TAC [SUM_DIFF], sufficient22;
                        end;
                        sum (1,q * d) (\m. if d divides m then ln (&(aprimedivisor d)) else &0) +
                        sum (1 + q * d,r)
                        (\m. if d divides m then ln (&(aprimedivisor d)) else &0) =
                        ln (&(aprimedivisor d)) * &q [sufficient20] by MATCH_MP_TAC (REAL_ARITH `(b = &0) /\ (a = c) ==> (a + b = c)`), sufficient21;
                      qed by ONCE_REWRITE_TAC [GSYM SUM_SPLIT], sufficient20;
                    qed by SUBGOAL_THEN `floor (&(q * d + r) / &d) = &q` SUBST1_TAC, part, hyp4, case_hyp, hyp5, hyp6, hyp7, first, second;
                  end;
                qed by DISCH_THEN (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC), part, part2, case_hyp, hyp2, hyp3, sufficient13;
              end;
              n = n DIV d * d + n MOD d /\ n MOD d < d
              ==> sum (1,n) (\m. if d divides m then ln (&(aprimedivisor d)) else &0) =
                  ln (&(aprimedivisor d)) * floor (&n / &d) [sufficient11] by MAP_EVERY ABBREV_TAC [`q = n DIV d`; `r = n MOD d`], part, part2, case_hyp, sufficient12;
              (forall m. m = m DIV d * d + m MOD d /\ m MOD d < d)
              ==> sum (1,n) (\m. if d divides m then ln (&(aprimedivisor d)) else &0) =
                  ln (&(aprimedivisor d)) * floor (&n / &d) [sufficient10] by DISCH_THEN ((o) MP_TAC (SPEC `n:num`)), part, part2, case_hyp, sufficient11;
              ~(d = 0)
              ==> sum (1,n) (\m. if d divides m then ln (&(aprimedivisor d)) else &0) =
                  ln (&(aprimedivisor d)) * floor (&n / &d) [sufficient9] by DISCH_THEN ((o) MP_TAC (MATCH_MP DIVISION)), part, part2, case_hyp, sufficient10;
              sum (1,n) (\m. if d divides m then ln (&(aprimedivisor d)) else &0) =
              ln (&(aprimedivisor d)) * floor (&n / &d) [sufficient8] by MATCH_MP_TAC, sufficient9, fact;
            qed by ASM_REWRITE_TAC [SUM_0; REAL_MUL_LZERO], part, part2, case_hyp, sufficient8;
            suppose ~primepow d [case_hyp8];
            qed by ASM_REWRITE_TAC [SUM_0; REAL_MUL_LZERO], case_hyp8;
          end;
          sum (1,n)
          (\m. if primepow d /\ d divides m then ln (&(aprimedivisor d)) else &0) =
          mangoldt d * floor (&n / &d) [sufficient6] by REWRITE_TAC [mangoldt], sufficient7;
        qed by REWRITE_TAC [], sufficient6;
      end;
      forall r.
          1 <= r /\ r < n + 1
          ==> (\d.
                   sum (1,n)
                   (\m.
                        if primepow d /\ d divides m
                        then ln (&(aprimedivisor d))
                        else &0))
              r =
              (\d. mangoldt d * floor (&n / &d)) r [sufficient4] by X_GEN_TAC `d:num`, sufficient5;
      sum (1,n)
      (\d.
           sum (1,n)
           (\m.
                if primepow d /\ d divides m
                then ln (&(aprimedivisor d))
                else &0)) =
      sum (1,n) (\d. mangoldt d * floor (&n / &d)) [sufficient3] by MATCH_MP_TAC SUM_EQ, sufficient4;
    qed by ONCE_REWRITE_TAC [SUM_SWAP], sufficient3;
  end;
  sum (1,n) (\d. ln (&d)) = sum (1,n) (\d. mangoldt d * floor (&n / &d)) [sufficient] by MATCH_MP_TAC EQ_TRANS, sufficient2;
qed by REWRITE_TAC [LN_FACT], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The Chebyshev psi function.                                               *)
(* ------------------------------------------------------------------------- *)

let psi = new_definition
  `psi(n) = sum(1,n) (\d. mangoldt(d))`;;

(* ------------------------------------------------------------------------- *)
(* The key bounds on the psi function.                                       *)
(* ------------------------------------------------------------------------- *)

let PSI_BOUNDS_LN_FACT = Miz3_inline.prove
 (`!n. ln(&(FACT(n))) - &2 * ln(&(FACT(n DIV 2))) <= psi(n) /\
       psi(n) - psi(n DIV 2) <= ln(&(FACT(n))) - &2 * ln(&(FACT(n DIV 2)))`,
  ("@binding:100/bertrand.ml:783:4:PSI_BOUNDS_LN_FACT:0", {miz|!n.
    real_le
    (real_sub (ln (real_of_num (FACT n)))
    (real_mul (real_of_num 2) (ln (real_of_num (FACT (n DIV 2))))))
    (psi n) /\
    real_le (real_sub (psi n) (psi (n DIV 2)))
    (real_sub (ln (real_of_num (FACT n)))
    (real_mul (real_of_num 2) (ln (real_of_num (FACT (n DIV 2)))))) [1]
proof
  !k.
      real_le
      (real_sub (ln (real_of_num (FACT k)))
      (real_mul (real_of_num 2) (ln (real_of_num (FACT (k DIV 2))))))
      (psi k) /\
      real_le (real_sub (psi k) (psi (k DIV 2)))
      (real_sub (ln (real_of_num (FACT k)))
      (real_mul (real_of_num 2) (ln (real_of_num (FACT (k DIV 2)))))) [2]
  proof
    let k be num;
    !d n.
    k MOD 2 = d
    ==> k DIV 2 = n
    ==> k = n * 2 + d /\ d < 2
    ==> real_le
    (real_sub (ln (real_of_num (FACT k)))
    (real_mul (real_of_num 2) (ln (real_of_num (FACT n)))))
    (psi k) /\
    real_le (real_sub (psi k) (psi n))
    (real_sub (ln (real_of_num (FACT k)))
    (real_mul (real_of_num 2) (ln (real_of_num (FACT n))))) [3]
    proof
      let d n be num;
      assume k MOD 2 = d [4];
      assume k DIV 2 = n [5];
      d < 2
      ==> real_le
          (real_sub (ln (real_of_num (FACT (2 * n + d))))
          (real_mul (real_of_num 2) (ln (real_of_num (FACT n)))))
          (psi (2 * n + d)) /\
          real_le (real_sub (psi (2 * n + d)) (psi n))
          (real_sub (ln (real_of_num (FACT (2 * n + d))))
          (real_mul (real_of_num 2) (ln (real_of_num (FACT n))))) [6]
      proof
        assume d < 2 [7];
        !r.
            1 + n <= r /\ r < (n + d) + 1 + n
            ==> (\d.
                     real_mul (mangoldt d)
                     (floor (real_div (real_of_num n) (real_of_num d))))
                r =
                (\k. (real_of_num 0)) r [8]
        proof
          let r be num;
          r < (n + d) + 1 + n
          ==> 1 + n <= r
          ==> (\d.
                   real_mul (mangoldt d)
                   (floor (real_div (real_of_num n) (real_of_num d))))
              r =
              (\k. (real_of_num 0)) r [9]
          proof
            assume r < (n + d) + 1 + n [10];
            assume 1 + n <= r [11];
            0 < r
            ==> real_le (real_of_num 0)
                (real_div (real_of_num n) (real_of_num r)) /\
                real_lt (real_div (real_of_num n) (real_of_num r))
                (real_of_num 1) [12]
            proof
              assume 0 < r [13];
              1 + n <= r ==> n < r [14]
                by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),7,10,13;
              n < r [15]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "1 + n <= r")),7,11,10,13,14;
              real_le (real_mul (real_of_num 0) (real_of_num r))
              (real_of_num n) /\
              real_lt (real_of_num n)
              (real_mul (real_of_num 1) (real_of_num r)) [16]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_LZERO; REAL_POS; REAL_MUL_LID; REAL_OF_NUM_LT]),7,11,10,13,15;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LE_RDIV_EQ; REAL_LT_LDIV_EQ; REAL_OF_NUM_LT]),7,11,10,13,16;
            real_le (real_of_num 0)
            (real_div (real_of_num n) (real_of_num r)) /\
            real_lt (real_div (real_of_num n) (real_of_num r))
            (real_of_num 1) [17]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM
  ((o) ASSUME_TAC (MATCH_MP (ARITH_RULE (parse_term "1 + n <= r ==> 0 < r"))))),7,11,10,12;
            floor (real_div (real_of_num n) (real_of_num r)) =
            (real_of_num 0) [18]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FLOOR_EQ_0]),7,11,10,17;
            mangoldt r = (real_of_num 0) \/
            floor (real_div (real_of_num n) (real_of_num r)) =
            (real_of_num 0) [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISJ2_TAC),7,11,10,18;
          qed
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_ENTIRE])),7,11,10,19;
        qed
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC)),7,9;
        psum (1 + n,n + d)
        (\d.
             real_mul (mangoldt d)
             (floor (real_div (real_of_num n) (real_of_num d)))) =
        psum (1 + n,n + d) (\k. (real_of_num 0)) [20]
          by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC SUM_EQ),7,8;
        psum (1 + n,n + d) (\k. (real_of_num 0)) = (real_of_num 0) [21]
          by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [SUM_0]),7;
        psum (1 + n,n + d)
        (\d.
             real_mul (mangoldt d)
             (floor (real_div (real_of_num n) (real_of_num d)))) =
        psum (1 + n,n + d) (\k. (real_of_num 0)) /\
        psum (1 + n,n + d) (\k. (real_of_num 0)) = (real_of_num 0) [22]
          by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),7,20,21;
        ?y.
            psum (1 + n,n + d)
            (\d.
                 real_mul (mangoldt d)
                 (floor (real_div (real_of_num n) (real_of_num d)))) =
            y /\
            y = (real_of_num 0) [23]
          by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "sum(1 + n,n + d) (\\k. &0)")),7,22;
        psum (1 + n,n + d)
        (\d.
             real_mul (mangoldt d)
             (floor (real_div (real_of_num n) (real_of_num d)))) =
        (real_of_num 0) [24]
          by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC EQ_TRANS),7,23;
        psum (1,n)
        (\d.
             real_mul (mangoldt d)
             (floor (real_div (real_of_num n) (real_of_num d)))) =
        real_add
        (psum (1,n)
        (\d.
             real_mul (mangoldt d)
             (floor (real_div (real_of_num n) (real_of_num d)))))
        (psum (1 + n,n + d)
        (\d.
             real_mul (mangoldt d)
             (floor (real_div (real_of_num n) (real_of_num d))))) [25]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "(a = a + b) <=> (b = &0)")]),7,24;
        psum (1,n)
        (\d.
             real_mul (mangoldt d)
             (floor (real_div (real_of_num n) (real_of_num d)))) =
        psum (1,n + n + d)
        (\d.
             real_mul (mangoldt d)
             (floor (real_div (real_of_num n) (real_of_num d)))) [26]
          by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [GSYM SUM_SPLIT]),7,25;
        psum (1,n)
        (\d.
             real_mul (mangoldt d)
             (floor (real_div (real_of_num n) (real_of_num d)))) =
        psum (1,2 * n + d)
        (\d.
             real_mul (mangoldt d)
             (floor (real_div (real_of_num n) (real_of_num d)))) [27]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "2 * n + d = n + (n + d)")]),7,26;
        !r.
            1 <= r /\ r < (2 * n + d) + 1
            ==> real_le
                ((\n'.
                      real_sub
                      (real_mul (mangoldt n')
                      (floor
                      (real_div (real_of_num (2 * n + d))
                      (real_of_num n'))))
                      (real_mul (real_of_num 2)
                      (real_mul (mangoldt n')
                      (floor
                      (real_div (real_of_num n) (real_of_num n'))))))
                r)
                ((\d. mangoldt d) r) [28]
        proof
          let r be num;
          r < (2 * n + d) + 1
          ==> 1 <= r
          ==> real_le
              ((\n'.
                    real_sub
                    (real_mul (mangoldt n')
                    (floor
                    (real_div (real_of_num (2 * n + d))
                    (real_of_num n'))))
                    (real_mul (real_of_num 2)
                    (real_mul (mangoldt n')
                    (floor (real_div (real_of_num n) (real_of_num n'))))))
              r)
              ((\d. mangoldt d) r) [29]
          proof
            assume r < (2 * n + d) + 1 [30];
            assume 1 <= r [31];
            real_le
            (real_mul (real_of_num 2)
            (floor (real_div (real_of_num n) (real_of_num r))))
            (floor
            (real_div (real_of_num (2 * n + d)) (real_of_num r))) /\
            real_le
            (floor
            (real_div (real_of_num (2 * n + d)) (real_of_num r)))
            (real_add
             (real_mul (real_of_num 2)
             (floor (real_div (real_of_num n) (real_of_num r))))
            (real_of_num 1)) [32]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [FLOOR_DOUBLE_NUM; ARITH_RULE (parse_term "0 < r <=> 1 <= r")]),7,31,30;
            real_le
            (real_sub
             (floor
             (real_div (real_of_num (2 * n + d)) (real_of_num r)))
            (real_mul (real_of_num 2)
            (floor (real_div (real_of_num n) (real_of_num r)))))
            (real_of_num 1) [33]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term
        "&2 * a <= b /\\ b <= &2 * a + &1\n      ==> b - &2 * a <= &1"))),7,31,30,32;
            real_le (real_of_num 0) (mangoldt r) /\
            real_le
            (real_sub
             (floor
             (real_div (real_of_num (2 * n + d)) (real_of_num r)))
            (real_mul (real_of_num 2)
            (floor (real_div (real_of_num n) (real_of_num r)))))
            (real_of_num 1) [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [MANGOLDT_POS]),7,31,30,33;
            real_le
            (real_mul (mangoldt r)
            (real_sub
             (floor
             (real_div (real_of_num (2 * n + d)) (real_of_num r)))
            (real_mul (real_of_num 2)
            (floor (real_div (real_of_num n) (real_of_num r))))))
            (real_mul (mangoldt r) (real_of_num 1)) [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_LMUL),7,31,30,34;
            real_le
            (real_mul (mangoldt r)
            (real_sub
             (floor
             (real_div (real_of_num (2 * n + d)) (real_of_num r)))
            (real_mul (real_of_num 2)
            (floor (real_div (real_of_num n) (real_of_num r))))))
            (mangoldt r) [36]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID]),7,31,30,35;
          qed
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC
  [REAL_ARITH (parse_term "m * f - &2 * m * f' = m * (f - &2 * f')")])),7,31,30,36;
        qed
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC)),7,29;
        real_le
        (psum (1,2 * n + d)
        (\n'.
             real_sub
             (real_mul (mangoldt n')
             (floor
             (real_div (real_of_num (2 * n + d)) (real_of_num n'))))
             (real_mul (real_of_num 2)
             (real_mul (mangoldt n')
             (floor (real_div (real_of_num n) (real_of_num n')))))))
        (psum (1,2 * n + d) (\d. mangoldt d)) [37]
          by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC SUM_LE),7,28;
        real_le
        (real_sub
         (psum (1,2 * n + d)
         (\d'.
              real_mul (mangoldt d')
              (floor
              (real_div (real_of_num (2 * n + d)) (real_of_num d')))))
        (real_mul (real_of_num 2)
        (psum (1,2 * n + d)
        (\d.
             real_mul (mangoldt d)
             (floor (real_div (real_of_num n) (real_of_num d)))))))
        (psum (1,2 * n + d) (\d. mangoldt d)) [38]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM SUM_CMUL; GSYM SUM_SUB]),7,37;
        !r.
            1 <= r /\ r < n + 1
            ==> (\d. if d <= n then (real_of_num 0) else mangoldt d) r =
                (\k. (real_of_num 0)) r [39]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""] (SIMP_TAC [ARITH_RULE (parse_term "r < n + 1 <=> r <= n")])),7;
        psum (1,n) (\d. if d <= n then (real_of_num 0) else mangoldt d) =
        psum (1,n) (\k. (real_of_num 0)) [40]
          by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC SUM_EQ),7,39;
        psum (1,n) (\k. (real_of_num 0)) = (real_of_num 0) [41]
          by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [SUM_0]),7;
        psum (1,n) (\d. if d <= n then (real_of_num 0) else mangoldt d) =
        psum (1,n) (\k. (real_of_num 0)) /\
        psum (1,n) (\k. (real_of_num 0)) = (real_of_num 0) [42]
          by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),7,40,41;
        ?y.
            psum (1,n)
            (\d. if d <= n then (real_of_num 0) else mangoldt d) =
            y /\
            y = (real_of_num 0) [43]
          by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "sum(1,n) (\\k. &0)")),7,42;
        psum (1,n) (\d. if d <= n then (real_of_num 0) else mangoldt d) =
        (real_of_num 0) [44]
          by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC EQ_TRANS),7,43;
        !r.
            1 + n <= r /\ r < (n + d) + 1 + n
            ==> (\d. mangoldt d) r =
                (\d. if d <= n then (real_of_num 0) else mangoldt d) r [45]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""] (SIMP_TAC [ARITH_RULE (parse_term "1 + n <= r ==> ~(r <= n)")])),7;
        psum (1 + n,n + d) (\d. mangoldt d) =
        psum (1 + n,n + d)
        (\d. if d <= n then (real_of_num 0) else mangoldt d) [46]
          by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC SUM_EQ),7,45;
        psum (1,n) (\d. if d <= n then (real_of_num 0) else mangoldt d) =
        (real_of_num 0) /\
        psum (1 + n,n + d) (\d. mangoldt d) =
        psum (1 + n,n + d)
        (\d. if d <= n then (real_of_num 0) else mangoldt d) [47]
          by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),7,44,46;
        real_sub
        (real_add (psum (1,n) (\d. mangoldt d))
        (psum (1 + n,n + d) (\d. mangoldt d)))
        (psum (1,n) (\d. mangoldt d)) =
        real_add
        (psum (1,n)
        (\d. if d <= n then (real_of_num 0) else mangoldt d))
        (psum (1 + n,n + d)
        (\d. if d <= n then (real_of_num 0) else mangoldt d)) [48]
          by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "(c = &0) /\\ (b = d) ==> ((a + b) - a = c + d)"))),7,47;
        real_sub (psum (1,n + n + d) (\d. mangoldt d))
        (psum (1,n) (\d. mangoldt d)) =
        psum (1,n + n + d)
        (\d. if d <= n then (real_of_num 0) else mangoldt d) [49]
          by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [GSYM SUM_SPLIT]),7,48;
        real_sub (psum (1,2 * n + d) (\d. mangoldt d))
        (psum (1,n) (\d. mangoldt d)) =
        psum (1,2 * n + d)
        (\d. if d <= n then (real_of_num 0) else mangoldt d) [50]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "2 * n + d = n + (n + d)")]),7,49;
        !r.
            1 <= r /\ r < (2 * n + d) + 1
            ==> real_le
                ((\d. if d <= n then (real_of_num 0) else mangoldt d)
                r)
                ((\n'.
                      real_sub
                      (real_mul (mangoldt n')
                      (floor
                      (real_div (real_of_num (2 * n + d))
                      (real_of_num n'))))
                      (real_mul (real_of_num 2)
                      (real_mul (mangoldt n')
                      (floor
                      (real_div (real_of_num n) (real_of_num n'))))))
                r) [51]
        proof
          let r be num;
          r < (2 * n + d) + 1
          ==> 1 <= r
          ==> real_le
              ((\d. if d <= n then (real_of_num 0) else mangoldt d) r)
              ((\n'.
                    real_sub
                    (real_mul (mangoldt n')
                    (floor
                    (real_div (real_of_num (2 * n + d))
                    (real_of_num n'))))
                    (real_mul (real_of_num 2)
                    (real_mul (mangoldt n')
                    (floor (real_div (real_of_num n) (real_of_num n'))))))
              r) [52]
          proof
            assume r < (2 * n + d) + 1 [53];
            assume 1 <= r [54];
            r <= n
            ==> real_le (real_of_num 0)
                (real_mul (mangoldt r)
                (real_sub
                 (floor
                 (real_div (real_of_num (2 * n + d)) (real_of_num r)))
                (real_mul (real_of_num 2)
                (floor (real_div (real_of_num n) (real_of_num r)))))) [55]
            proof
              assume r <= n [56];
              real_le (real_of_num 0)
              (real_sub
               (floor
               (real_div (real_of_num (2 * n + d)) (real_of_num r)))
              (real_mul (real_of_num 2)
              (floor (real_div (real_of_num n) (real_of_num r))))) [57]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC
  [REAL_SUB_LE; FLOOR_DOUBLE_NUM; ARITH_RULE (parse_term "0 < r <=> 1 <= r")]),7,54,53,56;
              real_le (real_of_num 0) (mangoldt r) /\
              real_le (real_of_num 0)
              (real_sub
               (floor
               (real_div (real_of_num (2 * n + d)) (real_of_num r)))
              (real_mul (real_of_num 2)
              (floor (real_div (real_of_num n) (real_of_num r))))) [58]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [MANGOLDT_POS]),7,54,53,56,57;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL),7,54,53,56,58;
            ~(r <= n)
            ==> real_le (mangoldt r)
                (real_mul (mangoldt r)
                (real_sub
                 (floor
                 (real_div (real_of_num (2 * n + d)) (real_of_num r)))
                (real_mul (real_of_num 2)
                (floor (real_div (real_of_num n) (real_of_num r)))))) [59]
            proof
              assume ~(r <= n) [60];
              n < r [61]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [GSYM NOT_LE]),7,54,53,60;
              real_lt (real_of_num n) (real_of_num r) [62]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_OF_NUM_LT]),7,54,53,60,61;
              real_le (real_mul (real_of_num 0) (real_of_num r))
              (real_of_num n) /\
              real_lt (real_of_num n)
              (real_mul (real_of_num 1) (real_of_num r)) [63]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_LZERO; REAL_MUL_LID; REAL_POS]),7,54,53,60,62;
              real_le (real_of_num 0)
              (real_div (real_of_num n) (real_of_num r)) /\
              real_lt (real_div (real_of_num n) (real_of_num r))
              (real_of_num 1) [64] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [REAL_LE_RDIV_EQ;
  REAL_LT_LDIV_EQ;
  REAL_OF_NUM_LT;
  ARITH_RULE (parse_term "0 < r <=> 1 <= r")]),7,54,53,60,63;
              floor (real_div (real_of_num n) (real_of_num r)) =
              (real_of_num 0) [65]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [FLOOR_EQ_0]),7,54,53,60,64;
              ~(r <= n) /\ r < (2 * n + d) + 1 /\ 1 <= r /\ d < 2
              ==> 1 * r <= 2 * n + d /\ 2 * n + d < (1 + 1) * r [66]
                from ARITH_TAC;
              1 * r <= 2 * n + d /\ 2 * n + d < (1 + 1) * r [67]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),7,54,53,60,66;
              real_le (real_mul (real_of_num 1) (real_of_num r))
              (real_of_num (2 * n + d)) /\
              real_lt (real_of_num (2 * n + d))
              (real_mul (real_add (real_of_num 1) (real_of_num 1))
              (real_of_num r)) [68]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC
  [REAL_OF_NUM_LE; REAL_OF_NUM_LT; REAL_OF_NUM_MUL; REAL_OF_NUM_ADD]),7,54,53,60,67;
              real_le (real_of_num 1)
              (real_div (real_of_num (2 * n + d)) (real_of_num r)) /\
              real_lt
              (real_div (real_of_num (2 * n + d)) (real_of_num r))
              (real_add (real_of_num 1) (real_of_num 1)) [69] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [REAL_LE_RDIV_EQ;
  REAL_LT_LDIV_EQ;
  REAL_OF_NUM_LT;
  ARITH_RULE (parse_term "0 < r <=> 1 <= r")]),7,54,53,60,68;
              floor
              (real_div (real_of_num (2 * n + d)) (real_of_num r)) =
              (real_of_num 1) [70]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM FLOOR_UNIQUE; INTEGER_CLOSED]),7,54,53,60,69;
              real_le (real_of_num 1)
              (floor
              (real_div (real_of_num (2 * n + d)) (real_of_num r))) [71]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "(a = &1) ==> &1 <= a"))),7,54,53,60,70;
              floor (real_div (real_of_num n) (real_of_num r)) =
              (real_of_num 0) /\
              real_le (real_of_num 1)
              (floor
              (real_div (real_of_num (2 * n + d)) (real_of_num r))) [72]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),7,54,53,60,65,71;
              real_le (real_of_num 1)
              (real_sub
               (floor
               (real_div (real_of_num (2 * n + d)) (real_of_num r)))
              (real_mul (real_of_num 2)
              (floor (real_div (real_of_num n) (real_of_num r))))) [73]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "(b = &0) /\\ &1 <= a ==> &1 <= a - &2 * b"))),7,54,53,60,72;
              real_le (real_of_num 0) (mangoldt r) /\
              real_le (real_of_num 1)
              (real_sub
               (floor
               (real_div (real_of_num (2 * n + d)) (real_of_num r)))
              (real_mul (real_of_num 2)
              (floor (real_div (real_of_num n) (real_of_num r))))) [74]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [MANGOLDT_POS]),7,54,53,60,73;
              real_le (real_mul (mangoldt r) (real_of_num 1))
              (real_mul (mangoldt r)
              (real_sub
               (floor
               (real_div (real_of_num (2 * n + d)) (real_of_num r)))
              (real_mul (real_of_num 2)
              (floor (real_div (real_of_num n) (real_of_num r)))))) [75]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_LMUL),7,54,53,60,74;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [REAL_ARITH (parse_term "a = a * &1")]),7,54,53,60,75;
            real_le (if r <= n then (real_of_num 0) else mangoldt r)
            (real_mul (mangoldt r)
            (real_sub
             (floor
             (real_div (real_of_num (2 * n + d)) (real_of_num r)))
            (real_mul (real_of_num 2)
            (floor (real_div (real_of_num n) (real_of_num r)))))) [76]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),7,54,53,55,59;
            real_le (if r <= n then (real_of_num 0) else mangoldt r)
            (real_sub
             (real_mul (mangoldt r)
             (floor
             (real_div (real_of_num (2 * n + d)) (real_of_num r))))
            (real_mul (real_of_num 2)
            (real_mul (mangoldt r)
            (floor (real_div (real_of_num n) (real_of_num r)))))) [77]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "m * a - &2 * m * b = m * (a - &2 * b)")]),7,54,53,76;
          qed
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [])),7,54,53,77;
        qed
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC)),7,52;
        real_le
        (psum (1,2 * n + d)
        (\d. if d <= n then (real_of_num 0) else mangoldt d))
        (psum (1,2 * n + d)
        (\n'.
             real_sub
             (real_mul (mangoldt n')
             (floor
             (real_div (real_of_num (2 * n + d)) (real_of_num n'))))
             (real_mul (real_of_num 2)
             (real_mul (mangoldt n')
             (floor (real_div (real_of_num n) (real_of_num n'))))))) [78]
          by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC SUM_LE),7,51;
        real_le
        (psum (1,2 * n + d)
        (\d. if d <= n then (real_of_num 0) else mangoldt d))
        (real_sub
         (psum (1,2 * n + d)
         (\d'.
              real_mul (mangoldt d')
              (floor
              (real_div (real_of_num (2 * n + d)) (real_of_num d')))))
        (real_mul (real_of_num 2)
        (psum (1,2 * n + d)
        (\d.
             real_mul (mangoldt d)
             (floor (real_div (real_of_num n) (real_of_num d))))))) [79]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM SUM_CMUL; GSYM SUM_SUB]),7,78;
        real_le
        (real_sub (psum (1,2 * n + d) (\d. mangoldt d))
        (psum (1,n) (\d. mangoldt d)))
        (real_sub
         (psum (1,2 * n + d)
         (\d'.
              real_mul (mangoldt d')
              (floor
              (real_div (real_of_num (2 * n + d)) (real_of_num d')))))
        (real_mul (real_of_num 2)
        (psum (1,2 * n + d)
        (\d.
             real_mul (mangoldt d)
             (floor (real_div (real_of_num n) (real_of_num d))))))) [80] by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term
     "sum(1,2 * n + d) (\\d. mangoldt d) - sum(1,n) (\\d. mangoldt d) =\n    sum(1,2 * n + d) (\\d. if d <= n then &0 else mangoldt d)")
  SUBST1_TAC),7,50,79;
        real_le
        (real_sub
         (psum (1,2 * n + d)
         (\d'.
              real_mul (mangoldt d')
              (floor
              (real_div (real_of_num (2 * n + d)) (real_of_num d')))))
        (real_mul (real_of_num 2)
        (psum (1,2 * n + d)
        (\d.
             real_mul (mangoldt d)
             (floor (real_div (real_of_num n) (real_of_num d)))))))
        (psum (1,2 * n + d) (\d. mangoldt d)) /\
        real_le
        (real_sub (psum (1,2 * n + d) (\d. mangoldt d))
        (psum (1,n) (\d. mangoldt d)))
        (real_sub
         (psum (1,2 * n + d)
         (\d'.
              real_mul (mangoldt d')
              (floor
              (real_div (real_of_num (2 * n + d)) (real_of_num d')))))
        (real_mul (real_of_num 2)
        (psum (1,2 * n + d)
        (\d.
             real_mul (mangoldt d)
             (floor (real_div (real_of_num n) (real_of_num d))))))) [81]
          by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),7,38,80;
        real_le
        (real_sub
         (psum (1,2 * n + d)
         (\d'.
              real_mul (mangoldt d')
              (floor
              (real_div (real_of_num (2 * n + d)) (real_of_num d')))))
        (real_mul (real_of_num 2)
        (psum (1,n)
        (\d.
             real_mul (mangoldt d)
             (floor (real_div (real_of_num n) (real_of_num d)))))))
        (psum (1,2 * n + d) (\d. mangoldt d)) /\
        real_le
        (real_sub (psum (1,2 * n + d) (\d. mangoldt d))
        (psum (1,n) (\d. mangoldt d)))
        (real_sub
         (psum (1,2 * n + d)
         (\d'.
              real_mul (mangoldt d')
              (floor
              (real_div (real_of_num (2 * n + d)) (real_of_num d')))))
        (real_mul (real_of_num 2)
        (psum (1,n)
        (\d.
             real_mul (mangoldt d)
             (floor (real_div (real_of_num n) (real_of_num d))))))) [82] by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term
     "sum (1,n) (\\d. mangoldt d * floor (&n / &d)) =\n    sum (1,2 * n + d) (\\d. mangoldt d * floor (&n / &d))")
  SUBST1_TAC),7,27,81;
      qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [psi; MANGOLDT]),7,82;
      k = 2 * n + d /\ d < 2
      ==> real_le
          (real_sub (ln (real_of_num (FACT k)))
          (real_mul (real_of_num 2) (ln (real_of_num (FACT n)))))
          (psi k) /\
          real_le (real_sub (psi k) (psi n))
          (real_sub (ln (real_of_num (FACT k)))
          (real_mul (real_of_num 2) (ln (real_of_num (FACT n))))) [83]
        by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)),6;
      k = n * 2 + d /\ d < 2
      ==> real_le
          (real_sub (ln (real_of_num (FACT k)))
          (real_mul (real_of_num 2) (ln (real_of_num (FACT n)))))
          (psi k) /\
          real_le (real_sub (psi k) (psi n))
          (real_sub (ln (real_of_num (FACT k)))
          (real_mul (real_of_num 2) (ln (real_of_num (FACT n))))) [84]
        by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [MULT_SYM]),83;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM_LIST (K ALL_TAC)),5,4,84;
    k = k DIV 2 * 2 + k MOD 2 /\ k MOD 2 < 2
    ==> real_le
    (real_sub (ln (real_of_num (FACT k)))
    (real_mul (real_of_num 2) (ln (real_of_num (FACT (k DIV 2))))))
    (psi k) /\
    real_le (real_sub (psi k) (psi (k DIV 2)))
    (real_sub (ln (real_of_num (FACT k)))
    (real_mul (real_of_num 2) (ln (real_of_num (FACT (k DIV 2)))))) [85]
      by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY ABBREV_TAC [parse_term "n = k DIV 2"; parse_term "d = k MOD 2"]),3;
    (~(2 = 0) ==> k = k DIV 2 * 2 + k MOD 2 /\ k MOD 2 < 2)
    ==> real_le
    (real_sub (ln (real_of_num (FACT k)))
    (real_mul (real_of_num 2) (ln (real_of_num (FACT (k DIV 2))))))
    (psi k) /\
    real_le (real_sub (psi k) (psi (k DIV 2)))
    (real_sub (ln (real_of_num (FACT k)))
    (real_mul (real_of_num 2) (ln (real_of_num (FACT (k DIV 2)))))) [86]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ARITH_EQ]),85;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPECL [parse_term "k:num"; parse_term "2"] DIVISION)),86;
qed by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "k:num")),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Map the middle term into multiples of log(n).                             *)
(* ------------------------------------------------------------------------- *)

let LN_FACT_DIFF_BOUNDS = Miz3_inline.prove
 (`!n. abs((ln(&(FACT(n))) - &2 * ln(&(FACT(n DIV 2)))) - &n * ln(&2))
       <= &4 * ln(if n = 0 then &1 else &n) + &3`,
  ("@binding:100/bertrand.ml:868:4:LN_FACT_DIFF_BOUNDS:0", {miz|!n. (abs (ln (&(FACT n)) - &2 * ln (&(FACT (n DIV 2))) - &n * ln (&2)) <=
&4 * ln (if n = 0 then &1 else &n) + &3)
proof
  let n be num;
  cases;
  suppose n = 0 [case_hyp];
    abs (&0 - &2 * &0 - &0 * ln (&2)) <= &4 * &0 + &3 [sufficient] by (REWRITE_TAC [REAL_MUL_LZERO] THEN CONV_TAC REAL_RAT_REDUCE_CONV), case_hyp;
  qed by ASM_SIMP_TAC [FACT; MULT_CLAUSES; LN_1; DIV_0; ARITH_EQ], case_hyp, sufficient;
  suppose ~(n = 0) [case_hyp2];
    now [sufficient4]
      let r q be num;
      assume n DIV 2 = q [hyp];
      assume n MOD 2 = r [hyp2];
      thus n = q * 2 + r /\ r < 2
      ==> abs (ln (&(FACT n)) - &2 * ln (&(FACT q)) - &n * ln (&2)) <=
          &4 * ln (&n) + &3
      proof
        now [sufficient5]
          assume ~(q * 2 + r = 0) [hyp3];
          assume (q * 2 + r) DIV 2 = q [hyp4];
          assume (q * 2 + r) MOD 2 = r [hyp5];
          assume r < 2 [hyp6];
          thus abs
          (ln (&(FACT (q * 2 + r))) -
           &2 * ln (&(FACT q)) -
           &(q * 2 + r) * ln (&2)) <=
          &4 * ln (&(q * 2 + r)) + &3
          proof
            cases;
            suppose q = 0 [case_hyp3];
              now [sufficient9]
                assume (q * 2 + 1) DIV 2 = q [hyp7];
                assume (q * 2 + 1) MOD 2 = 1 [hyp8];
                assume 1 < 2 [hyp9];
                thus abs (ln (&(FACT 1)) - &2 * ln (&(FACT 0)) - &1 * ln (&2)) <=
                &4 * ln (&1) + &3
                proof
                  &0 <= ln (&1 + &1) /\ ln (&1 + &1) <= &1 [sufficient18] by ASM_SIMP_TAC [LN_POS; LN_LE; REAL_OF_NUM_LE; ARITH; REAL_LE_ADDL];
                  abs (ln (&1 + &1)) <= &1 + &1 [sufficient17] by MATCH_MP_TAC
                    (REAL_ARITH `&0 <= x /\ x <= &1 ==> abs(x) <= &1 + &1`), sufficient18;
                  abs (ln (&2)) <= &2 [sufficient16] by SUBST1_TAC (REAL_ARITH `&2 = &1 + &1`), hyp7, hyp8, hyp9, case_hyp3, sufficient17;
                  abs (ln (&2)) <= &3 [sufficient15] by MATCH_MP_TAC (REAL_ARITH `x <= &2 ==> x <= &3`), sufficient16;
                  abs (--ln (&2)) <= &3 [sufficient14] by REWRITE_TAC [REAL_ABS_NEG], sufficient15;
                  abs (-- &0 - &1 * ln (&2)) <= &0 + &3 [sufficient13] by REWRITE_TAC [REAL_NEG_0; REAL_SUB_LZERO; REAL_ADD_LID; REAL_MUL_LID], sufficient14;
                  abs (&0 - &2 * &0 - &1 * ln (&2)) <= &4 * &0 + &3 [sufficient12] by REWRITE_TAC [REAL_MUL_RZERO; REAL_SUB_LZERO; REAL_SUB_RZERO], sufficient13;
                  abs (ln (&1) - &2 * ln (&1) - &1 * ln (&2)) <= &4 * ln (&1) + &3 [sufficient11] by REWRITE_TAC [LN_1], sufficient12;
                  abs (ln (&(0 + SUC 0)) - &2 * ln (&(SUC 0)) - &(SUC 0) * ln (&2)) <=
                  &4 * ln (&(SUC 0)) + &3 [sufficient10] by CONV_TAC NUM_REDUCE_CONV, hyp7, hyp8, hyp9, case_hyp3, sufficient11;
                qed by REWRITE_TAC [num_CONV `1`; FACT; MULT_CLAUSES], sufficient10;
              end;
              r = 1
              ==> abs (ln (&(FACT 1)) - &2 * ln (&(FACT 0)) - &1 * ln (&2)) <=
                  &4 * ln (&1) + &3 [sufficient8] by DISCH_THEN SUBST_ALL_TAC, hyp4, hyp5, hyp6, case_hyp3, sufficient9;
              ~(r = 0)
              ==> abs (ln (&(FACT r)) - &2 * ln (&(FACT 0)) - &r * ln (&2)) <=
                  &4 * ln (&r) + &3 [sufficient7] by ASM_SIMP_TAC [ARITH_RULE `r < 2 ==> ((r = 0) <=> ~(r = 1))`], hyp4, hyp5, hyp6, case_hyp3, sufficient8;
              ~(q * 2 + r = 0)
              ==> abs
                  (ln (&(FACT (q * 2 + r))) -
                   &2 * ln (&(FACT q)) -
                   &(q * 2 + r) * ln (&2)) <=
                  &4 * ln (&(q * 2 + r)) + &3 [sufficient6] by ASM_REWRITE_TAC [MULT_CLAUSES; ADD_CLAUSES], hyp4, hyp5, hyp6, case_hyp3, sufficient7;
            qed by MATCH_MP_TAC, sufficient6, hyp3;
            suppose ~(q = 0) [case_hyp4];
              exists a'.
                  abs (a' - &2 * ln (&(FACT q)) - &(q * 2 + r) * ln (&2)) <=
                  (&4 * ln (&(q * 2 + r)) + &3) - abs (a' - ln (&(FACT (q * 2 + r)))) [sufficient19]
              proof
                take ln (&(FACT (q * 2)));
                exists y.
                    abs (&r * ln (&2)) +
                    abs (ln (&(FACT (q * 2))) - ln (&(FACT (q * 2 + r)))) <=
                    y /\
                    y <=
                    (&4 * ln (&q * &2 + &r) + &3) -
                    &2 * (&1 + ln (&q)) -
                    (&1 + ln (&q) + ln (&2)) [sufficient28]
                proof
                  take ln (&2) + ln (&q * &2 + &r);
                  thus abs (&r * ln (&2)) +
                  abs (ln (&(FACT (q * 2))) - ln (&(FACT (q * 2 + r)))) <=
                  ln (&2) + ln (&q * &2 + &r)
                  proof
                    abs (&r * ln (&2)) <= ln (&2) /\
                    abs (ln (&(FACT (q * 2))) - ln (&(FACT (q * 2 + r)))) <=
                    ln (&q * &2 + &r) [sufficient36]
                    proof
                      thus abs (&r * ln (&2)) <= ln (&2)
                      proof
                        r < 2 ==> r <= 1 [sufficient50] by ARITH_TAC, hyp3, hyp4, hyp5, case_hyp4;
                        r <= 1 [sufficient49] by MATCH_MP_TAC, sufficient50, hyp6;
                        &r <= &1 [sufficient48] by REWRITE_TAC [REAL_OF_NUM_LE], sufficient49;
                        &0 <= &r * ln (&2) /\ &r * ln (&2) <= &1 * ln (&2) [sufficient47] by SIMP_TAC
                          [LN_POS_LT;
                          REAL_LT_IMP_LE;
                          REAL_LE_RMUL_EQ;
                          REAL_LE_MUL;
                          REAL_POS;
                          REAL_OF_NUM_LT;
                          ARITH], hyp3, hyp4, hyp5, hyp6, case_hyp4, sufficient48;
                      qed by MATCH_MP_TAC
                        (REAL_ARITH `&0 <= x /\ x <= &1 * y ==> abs(x) <= y`), sufficient47;
                      thus abs (ln (&(FACT (q * 2))) - ln (&(FACT (q * 2 + r)))) <=
                      ln (&q * &2 + &r)
                      proof
                        abs (ln (&(FACT (q * 2))) - ln (&(FACT (q * 2 + 0)))) <=
                        ln (&q * &2 + &0) [first]
                        proof
                          ~(q = 0) ==> 1 <= q * 2 [sufficient40] by ARITH_TAC, hyp3, hyp4, hyp5, hyp6;
                          1 <= q * 2 [sufficient39] by MATCH_MP_TAC, sufficient40, case_hyp4;
                          &1 <= &q * &2 [sufficient38] by REWRITE_TAC [REAL_OF_NUM_LE; REAL_OF_NUM_MUL], sufficient39;
                          &0 <= ln (&q * &2) [sufficient37] by MATCH_MP_TAC LN_POS, sufficient38;
                        qed by REWRITE_TAC [ADD_CLAUSES; REAL_SUB_REFL; REAL_ADD_RID; REAL_ABS_NUM], sufficient37;
                        abs (ln (&(FACT (q * 2))) - ln (&(FACT (q * 2 + 1)))) <=
                        ln (&q * &2 + &1) [second]
                        proof
                          &1 <= &q * &2 + &1 [sufficient46] by (REWRITE_TAC [REAL_OF_NUM_ADD; REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN ARITH_TAC), hyp3, hyp4, hyp5, hyp6, case_hyp4;
                          &0 <= ln (&q * &2 + &1) [sufficient45] by MATCH_MP_TAC LN_POS, sufficient46;
                          abs (ln (&q * &2 + &1)) <= ln (&q * &2 + &1) [sufficient44] by MATCH_MP_TAC (REAL_ARITH `&0 <= x ==> abs(x) <= x`), sufficient45;
                          abs (ln (&(SUC (q * 2)))) <= ln (&q * &2 + &1) [sufficient43] by REWRITE_TAC
                            [ADD1; GSYM REAL_OF_NUM_SUC; GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL], sufficient44;
                          abs
                          (ln (&(FACT (q * 2))) - (ln (&(SUC (q * 2))) + ln (&(FACT (q * 2))))) <=
                          ln (&q * &2 + &1) [sufficient42] by REWRITE_TAC [REAL_ARITH `abs(b - (a + b)) = abs a`], sufficient43;
                          abs (ln (&(FACT (q * 2))) - ln (&(SUC (q * 2) * FACT (q * 2)))) <=
                          ln (&q * &2 + &1) [sufficient41] by SIMP_TAC [GSYM REAL_OF_NUM_MUL; LN_MUL; REAL_OF_NUM_LT; FACT_LT; LT_0], hyp3, hyp4, hyp5, hyp6, case_hyp4, sufficient42;
                        qed by REWRITE_TAC [GSYM ADD1; FACT], sufficient41;
                      qed by FIRST_ASSUM
                        ((o) (DISJ_CASES_THEN SUBST1_TAC)
                           (MATCH_MP (ARITH_RULE `r < 2 ==> (r = 0) \/ (r = 1)`))), hyp3, hyp4, hyp5, hyp6, case_hyp4, first, second;
                    end;
                  qed by MATCH_MP_TAC REAL_LE_ADD2, sufficient36;
                  thus ln (&2) + ln (&q * &2 + &r) <=
                  (&4 * ln (&q * &2 + &r) + &3) -
                  &2 * (&1 + ln (&q)) -
                  (&1 + ln (&q) + ln (&2))
                  proof
                    exists y.
                        &2 * (&1 + ln (&q)) + (&1 + ln (&q) + ln (&2)) + ln (&2) <= y /\
                        y <= &3 * ln (&q * &2 + &r) + &3 [sufficient30]
                    proof
                      take &3 * ln (&q * &2) + &3;
                      thus &2 * (&1 + ln (&q)) + (&1 + ln (&q) + ln (&2)) + ln (&2) <=
                      &3 * ln (&q * &2) + &3
                      proof
                        &1 <= &2 [sufficient35] by REWRITE_TAC [REAL_OF_NUM_LE; ARITH];
                        &0 <= ln (&2) [sufficient34] by MATCH_MP_TAC LN_POS, sufficient35;
                        &2 * (&1 + ln (&q)) + (&1 + ln (&q) + ln (&2)) + ln (&2) <=
                        &3 * (ln (&q) + ln (&2)) + &3 [sufficient33] by SUBGOAL_THEN `&0 <= ln(&2)`
                          (fun th -> then_ (MP_TAC th) REAL_ARITH_TAC), hyp3, hyp4, hyp5, hyp6, case_hyp4, sufficient34;
                      qed by ASM_SIMP_TAC
                        [LN_MUL;
                        REAL_OF_NUM_LT;
                        ARITH;
                        ARITH_RULE `0 < q <=> ~(q = 0)`], hyp3, hyp4, hyp5, hyp6, case_hyp4, sufficient33;
                      thus &3 * ln (&q * &2) + &3 <= &3 * ln (&q * &2 + &r) + &3
                      proof
                        &q * &2 <= &q * &2 + &r [sufficient32] by REWRITE_TAC [REAL_LE_ADDR; REAL_POS];
                        ln (&q * &2) <= ln (&q * &2 + &r) [sufficient31] by ASM_SIMP_TAC
                          [LN_MONO_LE;
                          REAL_POS;
                          REAL_OF_NUM_LT;
                          ARITH_RULE `0 < q <=> ~(q = 0)`;
                          REAL_ARITH `&0 < q /\ &0 <= r ==> &0 < q * &2 + r`;
                          REAL_ARITH `&0 < q ==> &0 < q * &2`], hyp3, hyp4, hyp5, hyp6, case_hyp4, sufficient32;
                      qed by SIMP_TAC [REAL_LE_RADD; REAL_LE_LMUL_EQ; REAL_OF_NUM_LT; ARITH], hyp3, hyp4, hyp5, hyp6, case_hyp4, sufficient31;
                    end;
                    &2 * (&1 + ln (&q)) + (&1 + ln (&q) + ln (&2)) + ln (&2) <=
                    &3 * ln (&q * &2 + &r) + &3 [sufficient29] by MATCH_MP_TAC REAL_LE_TRANS, sufficient30;
                  qed by REWRITE_TAC
                    [REAL_ARITH
                       `l2 + lnn <= (&4 * lnn + &3) - a - b
                      <=> a + b + l2 <= &3 * lnn + &3`], sufficient29;
                end;
                abs (&r * ln (&2)) +
                abs (ln (&(FACT (q * 2))) - ln (&(FACT (q * 2 + r)))) <=
                (&4 * ln (&q * &2 + &r) + &3) -
                &2 * (&1 + ln (&q)) -
                (&1 + ln (&q) + ln (&2)) [sufficient27] by MATCH_MP_TAC REAL_LE_TRANS, sufficient28;
                abs (&r * ln (&2)) <=
                (&4 * ln (&q * &2 + &r) + &3) -
                abs (ln (&(FACT (q * 2))) - ln (&(FACT (q * 2 + r)))) -
                &2 * (&1 + ln (&q)) -
                (&1 + ln (&q) + ln (&2)) [sufficient26] by ONCE_REWRITE_TAC
                  [REAL_ARITH `x <= a - b - c - d <=> x + b <= a - c - d`], sufficient27;
                abs
                ((&q * &2 + &r) * ln (&2) -
                 ((&q * &2) * (ln (&q) + ln (&2)) - &q * &2 - &2 * (&q * ln (&q) - &q))) <=
                (&4 * ln (&q * &2 + &r) + &3) -
                abs (ln (&(FACT (q * 2))) - ln (&(FACT (q * 2 + r)))) -
                &2 * (&1 + ln (&q)) -
                (&1 + ln (&q) + ln (&2)) [sufficient25] by REWRITE_TAC
                  [REAL_ARITH
                     `(q * &2 + r) * l2 - ((q * &2) * (lq + l2) - q * &2 - &2 * (q * lq - q)) =
                    r * l2`], sufficient26;
                abs
                ((&q * &2 + &r) * ln (&2) -
                 ((&q * &2) * ln (&q * &2) - &q * &2 - &2 * (&q * ln (&q) - &q))) <=
                (&4 * ln (&q * &2 + &r) + &3) -
                abs (ln (&(FACT (q * 2))) - ln (&(FACT (q * 2 + r)))) -
                &2 * (&1 + ln (&q)) -
                (&1 + ln (&q * &2)) [sufficient24] by ASM_SIMP_TAC
                  [LN_MUL;
                  REAL_OF_NUM_LT;
                  ARITH;
                  ARITH_RULE `0 < q <=> ~(q = 0)`], hyp3, hyp4, hyp5, hyp6, case_hyp4, sufficient25;
                abs
                (&(q * 2 + r) * ln (&2) -
                 (&(q * 2) * ln (&(q * 2)) - &(q * 2) - &2 * (&q * ln (&q) - &q))) <=
                (&4 * ln (&(q * 2 + r)) + &3) -
                abs (ln (&(FACT (q * 2))) - ln (&(FACT (q * 2 + r)))) -
                &2 * (&1 + ln (&q)) -
                (&1 + ln (&(q * 2))) [sufficient23] by REWRITE_TAC [GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL], sufficient24;
                abs (ln (&(FACT (q * 2))) - (&(q * 2) * ln (&(q * 2)) - &(q * 2))) <=
                &1 + ln (&(q * 2))
                ==> abs (ln (&(FACT q)) - (&q * ln (&q) - &q)) <= &1 + ln (&q)
                ==> abs
                    (ln (&(FACT (q * 2))) -
                     &2 * ln (&(FACT q)) -
                     &(q * 2 + r) * ln (&2)) <=
                    (&4 * ln (&(q * 2 + r)) + &3) -
                    abs (ln (&(FACT (q * 2))) - ln (&(FACT (q * 2 + r)))) [sufficient22] by MATCH_MP_TAC
                  (REAL_ARITH
                     `abs(a - (a2 - &2 * a1)) <= b - &2 * b1 - b2
                    ==> abs(l2 - a2) <= b2
                        ==> abs(l1 - a1) <= b1
                            ==> abs((l2 - &2 * l1) - a) <= b`), sufficient23;
                (~(q * 2 = 0)
                 ==> abs (ln (&(FACT (q * 2))) - (&(q * 2) * ln (&(q * 2)) - &(q * 2))) <=
                     &1 + ln (&(q * 2)))
                ==> (~(q = 0)
                     ==> abs (ln (&(FACT q)) - (&q * ln (&q) - &q)) <= &1 + ln (&q))
                ==> abs
                    (ln (&(FACT (q * 2))) -
                     &2 * ln (&(FACT q)) -
                     &(q * 2 + r) * ln (&2)) <=
                    (&4 * ln (&(q * 2 + r)) + &3) -
                    abs (ln (&(FACT (q * 2))) - ln (&(FACT (q * 2 + r)))) [sufficient21] by ASM_REWRITE_TAC [MULT_EQ_0; ARITH_EQ], hyp3, hyp4, hyp5, hyp6, case_hyp4, sufficient22;
                (~(q = 0)
                 ==> abs (ln (&(FACT q)) - (&q * ln (&q) - &q)) <= &1 + ln (&q))
                ==> abs
                    (ln (&(FACT (q * 2))) -
                     &2 * ln (&(FACT q)) -
                     &(q * 2 + r) * ln (&2)) <=
                    (&4 * ln (&(q * 2 + r)) + &3) -
                    abs (ln (&(FACT (q * 2))) - ln (&(FACT (q * 2 + r)))) [sufficient20] by MP_TAC (SPEC `q * 2` LN_FACT_BOUNDS), hyp3, hyp4, hyp5, hyp6, case_hyp4, sufficient21;
              qed by MP_TAC (SPEC `q:num` LN_FACT_BOUNDS), hyp3, hyp4, hyp5, hyp6, case_hyp4, sufficient20;
            qed by MATCH_MP_TAC
              (REAL_ARITH
                 `!a'. abs((a' - b) - c) <= d - abs(a' - a) ==> abs((a - b) - c) <= d`), sufficient19;
          end;
        end;
      qed by DISCH_THEN (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC), case_hyp2, hyp, hyp2, sufficient5;
    end;
    n = n DIV 2 * 2 + n MOD 2 /\ n MOD 2 < 2
    ==> abs (ln (&(FACT n)) - &2 * ln (&(FACT (n DIV 2))) - &n * ln (&2)) <=
        &4 * ln (&n) + &3 [sufficient3] by MAP_EVERY ABBREV_TAC [`q = n DIV 2`; `r = n MOD 2`], case_hyp2, sufficient4;
    (~(2 = 0) ==> n = n DIV 2 * 2 + n MOD 2 /\ n MOD 2 < 2)
    ==> abs (ln (&(FACT n)) - &2 * ln (&(FACT (n DIV 2))) - &n * ln (&2)) <=
        &4 * ln (if n = 0 then &1 else &n) + &3 [sufficient2] by ASM_REWRITE_TAC [ARITH_EQ], case_hyp2, sufficient3;
  qed by MP_TAC (SPECL [`n:num`; `2`] DIVISION), case_hyp2, sufficient2;
end;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence overall bounds in terms of n * log(2) + constant.                   *)
(* ------------------------------------------------------------------------- *)

let PSI_BOUNDS_INDUCT = Miz3_inline.prove
 (`!n. &n * ln(&2) - (&4 * ln (if n = 0 then &1 else &n) + &3) <= psi(n) /\
       psi(n) - psi(n DIV 2)
       <= &n * ln(&2) + (&4 * ln (if n = 0 then &1 else &n) + &3)`,
  ("@binding:100/bertrand.ml:961:4:PSI_BOUNDS_INDUCT:0", {miz|!n. (&n * ln (&2) - (&4 * ln (if n = 0 then &1 else &n) + &3) <= psi n /\
psi n - psi (n DIV 2) <=
&n * ln (&2) + &4 * ln (if n = 0 then &1 else &n) + &3) by MESON_TAC
  [PSI_BOUNDS_LN_FACT;
  LN_FACT_DIFF_BOUNDS;
  REAL_ARITH
    `m <= a /\ b <= m /\ abs(m - n) <= k
              ==> n - k <= a /\ b <= n + k`];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Evaluation of mangoldt(numeral).                                          *)
(* ------------------------------------------------------------------------- *)

let MANGOLDT_CONV =
  GEN_REWRITE_CONV I [mangoldt] THENC
  RATOR_CONV(LAND_CONV PRIMEPOW_CONV) THENC
  GEN_REWRITE_CONV I [COND_CLAUSES] THENC
  TRY_CONV(funpow 2 RAND_CONV APRIMEDIVISOR_CONV);;

(* ------------------------------------------------------------------------- *)
(* More efficient version without two primality tests.                       *)
(* ------------------------------------------------------------------------- *)

let MANGOLDT_CONV =
  let pth0 = Miz3_inline.prove
   (`mangoldt 0 = ln(&1)`,
    ("@binding:100/bertrand.ml:984:13:__miz3_local_45792:0", {miz|mangoldt 0 = ln (&1)
proof
  (if exists p k. 1 <= k /\ prime p /\ 0 = p EXP k
   then ln (&(aprimedivisor 0))
   else &0) =
  &0 [sufficient]
  proof
    cases;
    suppose exists p k. 1 <= k /\ prime p /\ 0 = p EXP k [case_hyp];
      ln (&(aprimedivisor 0)) = &0 [reduced] by ASM_MESON_TAC [EXP_EQ_0; PRIME_0], case_hyp;
    qed by REWRITE_TAC, case_hyp, reduced;
    suppose ~(exists p k. 1 <= k /\ prime p /\ 0 = p EXP k) [case_hyp2];
    qed by REWRITE_TAC, case_hyp2;
  end;
qed by REWRITE_TAC [mangoldt; primepow; LN_1], sufficient;
|miz}))
  and pth1 = Miz3_inline.prove
   (`mangoldt 1 = ln(&1)`,
    ("@binding:100/bertrand.ml:988:13:__miz3_local_45943:0", {miz|mangoldt 1 = ln (&1)
proof
  (if exists p k. 1 <= k /\ prime p /\ 1 = p EXP k
   then ln (&(aprimedivisor 1))
   else &0) =
  &0 [sufficient]
  proof
    cases;
    suppose exists p k. 1 <= k /\ prime p /\ 1 = p EXP k [case_hyp];
      ln (&(aprimedivisor 1)) = &0 [reduced] by ASM_MESON_TAC [EXP_EQ_1; PRIME_1; NUM_REDUCE_CONV `1 <= 0`], case_hyp;
    qed by REWRITE_TAC, case_hyp, reduced;
    suppose ~(exists p k. 1 <= k /\ prime p /\ 1 = p EXP k) [case_hyp2];
    qed by REWRITE_TAC, case_hyp2;
  end;
qed by REWRITE_TAC [mangoldt; primepow; LN_1], sufficient;
|miz}))
  and pth2 = Miz3_inline.prove
   (`prime p ==> 1 <= k /\ (q = p EXP k) ==> (mangoldt q = ln(&p))`,
    ("@binding:100/bertrand.ml:992:13:__miz3_local_46120:0", {miz|parameter k q p be num;
prime p ==> 1 <= k /\ q = p EXP k ==> mangoldt q = ln (&p)
proof
  prime p
  ==> 1 <= k /\ q = p EXP k
  ==> (if primepow (p EXP k) then ln (&p) else &0) = ln (&p) [sufficient]
  proof
    cases;
    suppose primepow (p EXP k) [case_hyp];
    qed by REWRITE_TAC, case_hyp;
    suppose ~primepow (p EXP k) [case_hyp2];
      prime p ==> 1 <= k /\ q = p EXP k ==> &0 = ln (&p) [reduced] by ASM_MESON_TAC [primepow], case_hyp2;
    qed by REWRITE_TAC, case_hyp2, reduced;
  end;
qed by SIMP_TAC [mangoldt; APRIMEDIVISOR_PRIMEPOW], sufficient;
|miz}))
  and pth3 = Miz3_inline.prove
   (`(p * x = r * y + 1) /\ ~(p = 1) /\ ~(r = 1) /\ (q = p * r * d)
     ==> (mangoldt q = ln(&1))`,
    ("@binding:100/bertrand.ml:996:13:__miz3_local_46309:0", {miz|parameter x y p r d q be num;
p * x = r * y + 1 /\ ~(p = 1) /\ ~(r = 1) /\ q = p * r * d
==> mangoldt q = ln (real_of_num 1) [1]
proof
  q = p * r * d
  ==> ~(r = 1)
  ==> ~(p = 1)
  ==> p * x = r * y + 1
  ==> mangoldt q = ln (real_of_num 1) [2]
  proof
    assume q = p * r * d [3];
    assume ~(r = 1) [4];
    assume ~(p = 1) [5];
    assume p * x = r * y + 1 [6];
    !P. (?k. 1 <= k /\ prime P /\ q = P EXP k) ==> F [7]
    proof
      let P be num;
      !k. 1 <= k /\ prime P /\ q = P EXP k ==> F [8]
      proof
        let k be num;
        prime P ==> 1 <= k ==> q = P EXP k ==> F [9]
        proof
          assume prime P [10];
          assume 1 <= k [11];
          prime P ==> 1 <= k ==> P EXP k = p * r * d ==> F [12]
          proof
            assume prime P [13];
            assume 1 <= k [14];
            assume P EXP k = p * r * d [15];
            !P_p.
                prime P_p /\ num_divides P_p p
                ==> ~(?p. prime p /\ num_divides p r) [16]
            proof
              let P_p be num;
              prime P_p
              ==> (?x. p = P_p * x)
              ==> ~(?p. prime p /\ (?x. r = p * x)) [17]
              proof
                assume prime P_p [18];
                !d_p.
                    prime P_p
                    ==> prime P
                    ==> 1 <= k
                    ==> P EXP k = (P_p * d_p) * r * d
                    ==> ~(r = 1)
                    ==> ~(P_p * d_p = 1)
                    ==> (P_p * d_p) * x = r * y + 1
                    ==> ~(?p. prime p /\ (?x. r = p * x)) [19]
                proof
                  let d_p be num;
                  assume prime P_p [20];
                  assume prime P [21];
                  assume 1 <= k [22];
                  assume P EXP k = (P_p * d_p) * r * d [23];
                  assume ~(r = 1) [24];
                  assume ~(P_p * d_p = 1) [25];
                  assume (P_p * d_p) * x = r * y + 1 [26];
                  !P_r. prime P_r /\ (?x. r = P_r * x) ==> F [27]
                  proof
                    let P_r be num;
                    prime P_r ==> (?x. r = P_r * x) ==> F [28]
                    proof
                      assume prime P_r [29];
                      !d_r.
                          prime P_r
                          ==> prime P_p
                          ==> prime P
                          ==> 1 <= k
                          ==> P EXP k = (P_p * d_p) * (P_r * d_r) * d
                          ==> ~(P_r * d_r = 1)
                          ==> ~(P_p * d_p = 1)
                          ==> (P_p * d_p) * x = (P_r * d_r) * y + 1
                          ==> F [30]
                      proof
                        let d_r be num;
                        assume prime P_r [31];
                        assume prime P_p [32];
                        assume prime P [33];
                        assume 1 <= k [34];
                        assume P EXP k = (P_p * d_p) * (P_r * d_r) * d [35];
                        assume ~(P_r * d_r = 1) [36];
                        assume ~(P_p * d_p = 1) [37];
                        assume (P_p * d_p) * x = (P_r * d_r) * y + 1 [38];
                        prime P_p /\ num_divides P_p (P EXP k) [39]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [divides; MULT_AC]),38,37,36,35,34,33,32,31;
                        ?n. prime P_p /\ num_divides P_p (P EXP n) [40]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "k:num")),38,37,36,35,34,33,32,31,39;
                        num_divides P_p P [41]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PRIME_DIVEXP),38,37,36,35,34,33,32,31,40;
                        prime P_r /\ num_divides P_r (P EXP k) [42]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [divides; MULT_AC]),38,37,36,35,34,33,32,31;
                        ?n. prime P_r /\ num_divides P_r (P EXP n) [43]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "k:num")),38,37,36,35,34,33,32,31,42;
                        num_divides P_r P [44]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PRIME_DIVEXP),38,37,36,35,34,33,32,31,43;
                        num_divides P_p P /\ num_divides P_r P [45]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),38,37,36,35,34,33,32,31,41,44;
                        num_divides P_p P /\ num_divides P_r P ==> F [46]
                        proof
                          assume num_divides P_p P /\ num_divides P_r P [47];
                          P_p = P /\ P_r = P [48]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [prime]),38,37,36,35,34,33,32,31,47;
                          num_divides P P /\ num_divides P P
                          ==> prime P
                          ==> prime P
                          ==> prime P
                          ==> 1 <= k
                          ==> P EXP k = (P * d_p) * (P * d_r) * d
                          ==> ~(P * d_r = 1)
                          ==> ~(P * d_p = 1)
                          ==> (P * d_p) * x = (P * d_r) * y + 1
                          ==> F [49]
                          proof
                            assume num_divides P P /\ num_divides P P [50];
                            assume prime P [51];
                            assume prime P [52];
                            assume prime P [53];
                            assume 1 <= k [54];
                            assume P EXP k = (P * d_p) * (P * d_r) * d [55];
                            assume ~(P * d_r = 1) [56];
                            assume ~(P * d_p = 1) [57];
                            assume (P * d_p) * x = (P * d_r) * y + 1 [58];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [DIVIDES_ADD_REVR; divides; MULT_AC; DIVIDES_ONE; prime]),58,57,56,55,54,53,53,53,50;
                        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(P_p = P) /\\ (P_r = P:num)")
  (CONJUNCTS_THEN SUBST_ALL_TAC)),38,37,36,35,34,33,32,31,47,48,49;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "P_p divides P /\\ P_r divides P") ASSUME_TAC),38,37,36,35,34,33,32,31,45,46;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d_r:num") SUBST_ALL_TAC)),26,25,24,23,22,21,20,29,30;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),26,25,24,23,22,21,20,28;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "P_r:num") MP_TAC)),26,25,24,23,22,21,20,27;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d_p:num") SUBST_ALL_TAC)),6,5,4,15,14,13,18,19;
              prime P_p /\ (?x. p = P_p * x)
              ==> ~(?p. prime p /\ (?x. r = p * x)) [59]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),6,5,4,15,14,13,17;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [divides]),6,5,4,15,14,13,59;
            (?p'. prime p' /\ num_divides p' p)
            ==> ~(?p. prime p /\ num_divides p r) [60]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "P_p:num") MP_TAC)),6,5,4,15,14,13,16;
            (~(p = 1) ==> (?p'. prime p' /\ num_divides p' p))
            ==> (~(r = 1) ==> (?p. prime p /\ num_divides p r))
            ==> F [61]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,15,14,13,60;
            (~(r = 1) ==> (?p. prime p /\ num_divides p r)) ==> F [62]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "p:num") PRIME_FACTOR)),6,5,4,15,14,13,61;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "r:num") PRIME_FACTOR)),6,5,4,15,14,13,62;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),6,5,4,3,11,10,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),6,5,4,3,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "k:num") MP_TAC)),6,5,4,3,8;
    ~(?p k. 1 <= k /\ prime p /\ q = p EXP k) [63]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "P:num") MP_TAC)),6,5,4,3,7;
    ~primepow q [64]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [primepow]),6,5,4,3,63;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "~(primepow q)")
  (fun th -> REWRITE_TAC [LN_1; th; mangoldt])),6,5,4,3,64;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}))
  and p_tm = `p:num` and k_tm = `k:num` and q_tm = `q:num`
  and r_tm = `r:num` and d_tm = `d:num`
  and x_tm = `x:num` and y_tm = `y:num` and mangoldt_tm = `mangoldt` in
  fun tm0 ->
    let ptm,tm = dest_comb tm0 in
    if ptm <> mangoldt_tm then failwith "expected mangoldt(numeral)" else
    let q = dest_numeral tm in
    if q =/ num 0 then pth0
    else if q =/ num 1 then pth1 else
    match factor q with
      [] -> failwith "internal failure in MANGOLDT_CONV"
    | [p,k] -> let th1 = INST [mk_numeral q,q_tm;
                               mk_numeral p,p_tm;
                               mk_numeral k,k_tm] pth2 in
               let th2 = MP th1 (EQT_ELIM(PRIME_CONV(lhand(concl th1)))) in
               MP th2 (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th2))))
    | (p,_)::(r,_)::_ ->
               let d = q // (p */ r) in
               let (x,y) = bezout(p,r) in
               let p,r,x,y =
                 if x </ num 0 then r,p,y,minus_num x
                 else p,r,x,minus_num y in
               let th1 = INST [mk_numeral q,q_tm;
                               mk_numeral p,p_tm;
                               mk_numeral r,r_tm;
                               mk_numeral x,x_tm;
                               mk_numeral y,y_tm;
                               mk_numeral d,d_tm] pth3 in
               MP th1 (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th1))));;

(* ------------------------------------------------------------------------- *)
(* Hence an evaluation function for psi, applied to all n <= some N.         *)
(* ------------------------------------------------------------------------- *)

let PSI_LIST =
  let PSI_0 = Miz3_inline.prove
   (`psi(0) = ln(&1)`,
    ("@binding:100/bertrand.ml:1058:14:__miz3_local_49280:0", {miz|psi 0 = ln (&1) by REWRITE_TAC [psi; sum; LN_1];
|miz}))
  and PSI_SUC = Miz3_inline.prove
   (`psi(SUC n) = psi(n) + mangoldt(SUC n)`,
    ("@binding:100/bertrand.ml:1061:16:__miz3_local_49358:0", {miz|parameter n be num;
psi (SUC n) = psi n + mangoldt (SUC n) by REWRITE_TAC [psi; sum; ADD1; ADD_AC];
|miz}))
  and n_tm = `n:num`
  and SIMPER_CONV =
    SIMP_CONV [REAL_ADD_RID; GSYM LN_MUL; REAL_OF_NUM_MUL;
               REAL_OF_NUM_LT; ARITH] in
  let rec PSI_LIST n =
    if n = 0 then [PSI_0] else
    let ths = PSI_LIST (n - 1) in
    let th1 = INST [mk_small_numeral(n-1),n_tm] PSI_SUC in
    let th2 = GEN_REWRITE_RULE (RAND_CONV o LAND_CONV) [hd ths] th1 in
    let th3 = CONV_RULE(COMB_CONV (funpow 2 RAND_CONV NUM_SUC_CONV)) th2 in
    let th4 = CONV_RULE (funpow 2 RAND_CONV MANGOLDT_CONV) th3 in
    (CONV_RULE(RAND_CONV SIMPER_CONV) th4)::ths in
  PSI_LIST;;

(* ------------------------------------------------------------------------- *)
(* Run it up to 300.                                                         *)
(* ------------------------------------------------------------------------- *)

let PSI_LIST_300 = PSI_LIST 300;;

(* ------------------------------------------------------------------------- *)
(* Prove a sharpish linear bound on psi(n) for n <= 128.                     *)
(* ------------------------------------------------------------------------- *)

let PSI_UBOUND_128 = Miz3_inline.prove
 (`!n. n <= 128 ==> psi(n) <= &133 / &128 * &n`,
  ("@binding:100/bertrand.ml:1088:4:PSI_UBOUND_128:0", {miz|!n.
    n <= 128
    ==> real_le (psi n)
        (real_mul (real_div (real_of_num 133) (real_of_num 128))
        (real_of_num n)) [1] by exec_tactic "let lemma =\n  prove\n    ((parse_term \"a <= b /\\\\ l <= a /\\\\ rest ==> l <= a /\\\\ l <= b /\\\\ rest\"),\n      (MESON_TAC [REAL_LE_TRANS]))\nand tac = time (CONV_TAC (thenc_ (LAND_CONV LN_N2_CONV) REALCALC_REL_CONV)) in\nthen_\n  (then_\n     (then_\n        (then_\n           (then_\n              (REWRITE_TAC [ARITH_RULE (parse_term \"n <= 128 <=> n < 129\")])\n              (CONV_TAC EXPAND_CASES_CONV)) (REWRITE_TAC PSI_LIST_300))\n        (REWRITE_TAC [LN_1])) (CONV_TAC REAL_RAT_REDUCE_CONV))\n  (REPEAT\n     (orelse_\n        (orelse_\n           (then_\n              (then_ (MATCH_MP_TAC lemma)\n                 (CONV_TAC (LAND_CONV REAL_RAT_REDUCE_CONV)))\n              (GEN_REWRITE_TAC I [TAUT (parse_term \"T /\\\\ a <=> a\")]))\n           (thenl_ CONJ_TAC [then_ tac NO_TAC; ALL_TAC])) tac))";
|miz}));;

(* ------------------------------------------------------------------------- *)
(* As a multiple of log(2) is often more useful.                             *)
(* ------------------------------------------------------------------------- *)

let PSI_UBOUND_128_LOG = Miz3_inline.prove
 (`!n. n <= 128 ==> psi(n) <= (&3 / &2 * ln(&2)) * &n`,
  ("@binding:100/bertrand.ml:1109:4:PSI_UBOUND_128_LOG:0", {miz|forall n. n <= 128 ==> psi n <= (&3 / &2 * ln (&2)) * &n
proof
  let n be num;
  &133 / &128 <= &3 / &2 * ln (&2) [sufficient4] by CONV_TAC (thenc_ (ONCE_DEPTH_CONV LN_N2_CONV) REALCALC_REL_CONV);
  &133 / &128 <= &3 / &2 * ln (&2) /\ &0 <= &n [sufficient3] by REWRITE_TAC [REAL_POS], sufficient4;
  &133 / &128 * &n <= (&3 / &2 * ln (&2)) * &n [sufficient2] by MATCH_MP_TAC REAL_LE_RMUL, sufficient3;
  psi n <= &133 / &128 * &n ==> psi n <= (&3 / &2 * ln (&2)) * &n [sufficient] by MATCH_MP_TAC (REAL_ARITH `a <= b ==> x <= a ==> x <= b`), sufficient2;
qed by DISCH_THEN ((o) MP_TAC (MATCH_MP PSI_UBOUND_128)), sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Useful "overpowering" lemma.                                              *)
(* ------------------------------------------------------------------------- *)

let OVERPOWER_LEMMA = Miz3_inline.prove
 (`!f g d a.
        f(a) <= g(a) /\
        (!x. a <= x ==> ((\x. g(x) - f(x)) diffl (d(x)))(x)) /\
        (!x. a <= x ==> &0 <= d(x))
        ==> !x. a <= x ==> f(x) <= g(x)`,
  ("@binding:100/bertrand.ml:1120:4:OVERPOWER_LEMMA:0", {miz|forall f g d a.
    f a <= g a /\
    (forall x. a <= x ==> ((\x. g x - f x) diffl d x) x) /\
    (forall x. a <= x ==> &0 <= d x)
    ==> (forall x. a <= x ==> f x <= g x)
proof
  let f g d be real->real;
  let a be real;
  assume f a <= g a /\
  (forall x. a <= x ==> ((\x. g x - f x) diffl d x) x) /\
  (forall x. a <= x ==> &0 <= d x) [hyp];
  let x be real;
  assume a <= x [hyp2];
  a < x \/ a = x
  ==> (a < x /\
       (forall x'.
            a <= x' /\ x' <= x ==> ((\x. g x - f x) diffl d x') x')
       ==> (exists z.
                a < z /\
                z < x /\
                (\x. g x - f x) x - (\x. g x - f x) a = (x - a) * d z))
  ==> f x <= g x [sufficient3]
  proof
    cases;
    suppose x = a [case_hyp];
    qed by ASM_REWRITE_TAC [], hyp, case_hyp;
    suppose ~(x = a) [case_hyp2];
      a < x
      ==> (exists z.
               a < z /\ z < x /\ g x - f x - (g a - f a) = (x - a) * d z)
      ==> f x <= g x [sufficient5]
      proof
        assume a < x [hyp3];
        now [sufficient6]
          let z be real;
          thus a < z /\ z < x /\ g x - f x - (g a - f a) = (x - a) * d z
          ==> f x <= g x
          proof
            now [sufficient7]
              assume a < z [hyp4];
              assume z < x [hyp5];
              thus g x - f x - (g a - f a) = (x - a) * d z ==> f x <= g x
              proof
                &0 <= x - a /\ &0 <= d z [sufficient10] by ASM_SIMP_TAC [REAL_SUB_LE; REAL_LT_IMP_LE], hyp, case_hyp2, hyp3, hyp4, hyp5;
                &0 <= (x - a) * d z [sufficient9] by MATCH_MP_TAC REAL_LE_MUL, sufficient10;
                f a <= g a /\ &0 <= (x - a) * d z [sufficient8] by ASM_REWRITE_TAC [], hyp, case_hyp2, hyp3, hyp4, hyp5, sufficient9;
              qed by MATCH_MP_TAC
                (REAL_ARITH
                   `fa <= ga /\ &0 <= d ==> (gx - fx - (ga - fa) = d) ==> fx <= gx`), sufficient8;
            end;
          qed by REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)), hyp, case_hyp2, hyp3, sufficient7;
        end;
      qed by DISCH_THEN (X_CHOOSE_THEN `z:real` MP_TAC), hyp, case_hyp2, hyp3, sufficient6;
      a < x
      ==> (a < x /\
           (forall x'.
                a <= x' /\ x' <= x ==> ((\x. g x - f x) diffl d x') x')
           ==> (exists z.
                    a < z /\ z < x /\ g x - f x - (g a - f a) = (x - a) * d z))
      ==> f x <= g x [sufficient4] by ASM_SIMP_TAC [], hyp, case_hyp2, sufficient5;
    qed by ASM_REWRITE_TAC [], hyp, case_hyp2, sufficient4;
  end;
  a <= x
  ==> (a < x /\
       (forall x'.
            a <= x' /\ x' <= x ==> ((\x. g x - f x) diffl d x') x')
       ==> (exists z.
                a < z /\
                z < x /\
                (\x. g x - f x) x - (\x. g x - f x) a = (x - a) * d z))
  ==> f x <= g x [sufficient2] by GEN_REWRITE_TAC LAND_CONV [REAL_LE_LT], hyp, sufficient3;
  (a < x /\
   (forall x'. a <= x' /\ x' <= x ==> ((\x. g x - f x) diffl d x') x')
   ==> (exists z.
            a < z /\
            z < x /\
            (\x. g x - f x) x - (\x. g x - f x) a = (x - a) * d z))
  ==> f x <= g x [sufficient] by MATCH_MP_TAC, sufficient2, hyp2;
qed by MP_TAC
  (SPECL
     [`\x:real. g(x) - f(x)`;
     `d:real->real`;
     `a:real`;
     `x:real`] MVT_ALT), hyp, hyp2, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Repeatedly extend range of explicit cases using recurrence.               *)
(* ------------------------------------------------------------------------- *)

let DOUBLE_CASES_RULE th =
  let bod = snd(dest_forall(concl th)) in
  let ant,cons = dest_imp bod in
  let m = dest_numeral (rand ant)
  and c = rat_of_term (lhand(lhand(rand cons))) in
  let x = float_of_num(m +/ num 1) in
  let d = (4.0 *. log x +. 3.0) /. (x *. log 2.0) in
  let c' = c // num 2 +/ num 1 +/
           (floor_num(num_of_float(1024.0 *. d)) +/ num 2) // num 1024 in
  let c'' = max_num c c' in
  let tm = mk_forall
   (`n:num`,
    subst [mk_numeral(num 2 */ m),rand ant;
          term_of_rat c'',lhand(lhand(rand cons))] bod) in
  prove(tm,
    REPEAT STRIP_TAC THEN
    ASM_CASES_TAC (mk_comb(`(<=) (n:num)`,mk_numeral m)) THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP th) THEN
      MATCH_MP_TAC(REAL_ARITH `a <= b ==> x <= a ==> x <= b`) THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      MATCH_MP_TAC LN_POS THEN CONV_TAC REAL_RAT_REDUCE_CONV;
      ALL_TAC] THEN
    MP_TAC(SPEC `n:num` PSI_BOUNDS_INDUCT) THEN
    SUBGOAL_THEN `~(n = 0)` (fun th -> REWRITE_TAC[th]) THENL
     [FIRST_ASSUM(UNDISCH_TAC o check is_neg o concl) THEN ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `pn2 <= ((a - &1) * l2) * n - logtm
      ==> u <= v /\ pn - pn2 <= n * l2 + logtm ==> pn <= (a * l2) * n`) THEN
    MP_TAC(SPEC `n DIV 2` th) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[LE_LDIV_EQ; ARITH] THEN
      FIRST_ASSUM(UNDISCH_TAC o check ((not) o is_neg) o concl) THEN
      ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> x <= a ==> x <= b`) THEN
    W(fun (asl,w) ->
       MATCH_MP_TAC REAL_LE_TRANS THEN
       EXISTS_TAC(mk_comb(rator(lhand w),`&n / &2`))) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
        MATCH_MP_TAC LN_POS THEN CONV_TAC REAL_RAT_REDUCE_CONV;
        ALL_TAC] THEN
      SIMP_TAC[REAL_LE_RDIV_EQ; REAL_OF_NUM_LT; ARITH] THEN
      REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN
      MP_TAC(SPECL [`n:num`; `2`] DIVISION) THEN ARITH_TAC;
      ALL_TAC] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [real_div] THEN
    MATCH_MP_TAC(REAL_ARITH
     `logtm <= ((c - a * b) * l2) * n
      ==> (a * l2) * n * b <= (c * l2) * n - logtm`) THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    SUBST1_TAC(REAL_ARITH `&n = &1 + (&n - &1)`) THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP (ARITH_RULE
     `~(n <= b) ==> b + 1 <= n`)) THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_OF_NUM_LE] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (REAL_ARITH
     `a <= n ==> a - &1 <= n - &1`)) THEN
    ABBREV_TAC `x = &n - &1` THEN
    CONV_TAC(LAND_CONV NUM_REDUCE_CONV THENC REAL_RAT_REDUCE_CONV) THEN
    SPEC_TAC(`x:real`,`x:real`) THEN POP_ASSUM_LIST(K ALL_TAC) THEN
    MATCH_MP_TAC OVERPOWER_LEMMA THEN
    W(fun (asl,w) ->
        let th = DIFF_CONV
         (lhand(rator(rand(body(rand(lhand(rand(body(rand w))))))))) in
        MP_TAC th) THEN
    GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV)
     [REAL_MUL_LZERO; REAL_ADD_LID; REAL_ADD_RID;
      REAL_MUL_RID; REAL_MUL_LID] THEN
    W(fun (asl,w) ->
        let tm = mk_abs(`x:real`,rand(rator(rand(body(rand(lhand w)))))) in
        DISCH_TAC THEN EXISTS_TAC tm) THEN
    CONJ_TAC THENL
     [CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[real_sub] THEN
      CONV_TAC(ONCE_DEPTH_CONV LN_N2_CONV) THEN
      CONV_TAC REALCALC_REL_CONV;
      ALL_TAC] THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [GEN_TAC THEN
      DISCH_THEN(fun th -> FIRST_ASSUM MATCH_MP_TAC THEN MP_TAC th) THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `x:real` THEN DISCH_TAC THEN REWRITE_TAC[REAL_SUB_LE] THEN
    SIMP_TAC[GSYM REAL_LE_RDIV_EQ; REAL_LT_DIV; REAL_OF_NUM_LT; ARITH] THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
     `a <= x ==> inv(&1 + x) <= inv(&1 + a) /\
                 inv(&1 + a) <= b ==> inv(&1 + x) <= b`)) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_INV2 THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      POP_ASSUM MP_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LT_DIV; REAL_OF_NUM_LT; ARITH] THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
    SIMP_TAC[GSYM REAL_LE_LDIV_EQ; REAL_LT_DIV; REAL_OF_NUM_LT; ARITH] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    CONV_TAC(ONCE_DEPTH_CONV LN_N2_CONV) THEN CONV_TAC REALCALC_REL_CONV);;

(* ------------------------------------------------------------------------- *)
(* Bring it to the self-sustaining point.                                    *)
(* ------------------------------------------------------------------------- *)

let PSI_UBOUND_1024_LOG = (Miz3_inline.theorem "@binding:100/bertrand.ml:1246:4:PSI_UBOUND_1024_LOG:0" {miz|!n.
    n <= 1024
    ==> real_le (psi n)
        (real_mul
         (real_mul (real_div (real_of_num 4407) (real_of_num 2048))
         (ln (real_of_num 2)))
        (real_of_num n)) [1] by ACCEPT_TAC (funpow 3 DOUBLE_CASES_RULE PSI_UBOUND_128_LOG);
|miz});;

(* ------------------------------------------------------------------------- *)
(* A generic proof of the same kind that we're self-sustaining.              *)
(* ------------------------------------------------------------------------- *)

let PSI_BOUNDS_SUSTAINED_INDUCT = Miz3_inline.prove
 (`&4 * ln(&1 + &2 pow j) + &3 <= (d * ln(&2)) * (&1 + &2 pow j) /\
   &4 / (&1 + &2 pow j) <= d * ln(&2) /\ &0 <= c /\ c / &2 + d + &1 <= c
   ==> !k. j <= k /\
           (!n. n <= 2 EXP k ==> psi(n) <= (c * ln(&2)) * &n)
           ==> !n. n <= 2 EXP (SUC k) ==> psi(n) <= (c * ln(&2)) * &n`,
  ("@binding:100/bertrand.ml:1252:4:PSI_BOUNDS_SUSTAINED_INDUCT:0", {miz|parameter d c be real;
parameter j be num;
real_le
(real_add
 (real_mul (real_of_num 4)
 (ln (real_add (real_of_num 1) (real_pow (real_of_num 2) j))))
(real_of_num 3))
(real_mul (real_mul d (ln (real_of_num 2)))
(real_add (real_of_num 1) (real_pow (real_of_num 2) j))) /\
real_le
(real_div (real_of_num 4)
(real_add (real_of_num 1) (real_pow (real_of_num 2) j)))
(real_mul d (ln (real_of_num 2))) /\
real_le (real_of_num 0) c /\
real_le
(real_add (real_div c (real_of_num 2)) (real_add d (real_of_num 1)))
c
==> (!k.
         j <= k /\
         (!n.
              n <= 2 EXP k
              ==> real_le (psi n)
                  (real_mul (real_mul c (ln (real_of_num 2)))
                  (real_of_num n)))
         ==> (!n.
                  n <= 2 EXP SUC k
                  ==> real_le (psi n)
                      (real_mul (real_mul c (ln (real_of_num 2)))
                      (real_of_num n)))) [1]
proof
  !k n.
      n <= 2 EXP SUC k
      ==> (!n.
               n <= 2 EXP k
               ==> real_le (psi n)
                   (real_mul (real_mul c (ln (real_of_num 2)))
                   (real_of_num n)))
      ==> j <= k
      ==> real_le
          (real_add (real_div c (real_of_num 2))
          (real_add d (real_of_num 1)))
          c
      ==> real_le (real_of_num 0) c
      ==> real_le
          (real_div (real_of_num 4)
          (real_add (real_of_num 1) (real_pow (real_of_num 2) j)))
          (real_mul d (ln (real_of_num 2)))
      ==> real_le
          (real_add
           (real_mul (real_of_num 4)
           (ln (real_add (real_of_num 1) (real_pow (real_of_num 2) j))))
          (real_of_num 3))
          (real_mul (real_mul d (ln (real_of_num 2)))
          (real_add (real_of_num 1) (real_pow (real_of_num 2) j)))
      ==> real_le (psi n)
          (real_mul (real_mul c (ln (real_of_num 2))) (real_of_num n)) [2]
  proof
    let k n be num;
    assume n <= 2 EXP SUC k [3];
    assume !n.
               n <= 2 EXP k
               ==> real_le (psi n)
                   (real_mul (real_mul c (ln (real_of_num 2)))
                   (real_of_num n)) [4];
    assume j <= k [5];
    assume real_le
           (real_add (real_div c (real_of_num 2))
           (real_add d (real_of_num 1)))
           c [6];
    assume real_le (real_of_num 0) c [7];
    assume real_le
           (real_div (real_of_num 4)
           (real_add (real_of_num 1) (real_pow (real_of_num 2) j)))
           (real_mul d (ln (real_of_num 2))) [8];
    assume real_le
           (real_add
            (real_mul (real_of_num 4)
            (ln
            (real_add (real_of_num 1) (real_pow (real_of_num 2) j))))
           (real_of_num 3))
           (real_mul (real_mul d (ln (real_of_num 2)))
           (real_add (real_of_num 1) (real_pow (real_of_num 2) j))) [9];
    n <= 2 EXP k
    ==> real_le (psi n)
    (real_mul (real_mul c (ln (real_of_num 2))) (real_of_num n)) [10]
    proof
      assume n <= 2 EXP k [11];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),9,8,7,6,5,4,3,11;
    ~(n <= 2 EXP k)
    ==> real_le (psi n)
    (real_mul (real_mul c (ln (real_of_num 2))) (real_of_num n)) [12]
    proof
      assume ~(n <= 2 EXP k) [13];
      ~(2 EXP k = 0) /\ ~(n <= 2 EXP k) [14]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [EXP_EQ_0; ARITH_EQ]),9,8,7,6,5,4,3,13;
      ?a. ~(a = 0) /\ ~(n <= a) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "2 EXP k")),9,8,7,6,5,4,3,13,14;
      ~(n = 0) [16]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE (parse_term "!a. ~(a = 0) /\\ ~(n <= a) ==> ~(n = 0)"))),9,8,7,6,5,4,3,13,15;
      n <= 2 * 2 EXP k [17]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [GSYM (CONJUNCT2 EXP)]),9,8,7,6,5,3,13;
      n < 2 * (2 EXP k + 1) [18]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "n <= 2 * k ==> n < 2 * (k + 1)"))),9,8,7,6,5,3,13,17;
      n DIV 2 <= 2 EXP k [19]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [LE_LDIV_EQ; ARITH]),9,8,7,6,5,3,13,18;
      real_le (real_of_num 1) (real_of_num 2) [20]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (CONV_TAC REAL_RAT_REDUCE_CONV),9,8,7,6,5,3,13;
      real_le (real_of_num 0) (ln (real_of_num 2)) [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LN_POS),9,8,7,6,5,3,13,20;
      real_le (real_of_num 0) c /\
      real_le (real_of_num 0) (ln (real_of_num 2)) [22]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),9,8,7,6,5,3,13,21;
      real_le (real_of_num 0) (real_mul c (ln (real_of_num 2))) [23]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL),9,8,7,6,5,3,13,22;
      (~(2 = 0) ==> n = n DIV 2 * 2 + n MOD 2 /\ n MOD 2 < 2)
      ==> n DIV 2 * 2 <= n [24]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),9,8,7,6,5,3,13;
      n DIV 2 * 2 <= n [25]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPECL [parse_term "n:num"; parse_term "2"] DIVISION)),9,8,7,6,5,3,13,24;
      real_le (real_mul (real_of_num (n DIV 2)) (real_of_num 2))
      (real_of_num n) [26]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_MUL; REAL_OF_NUM_LE]),9,8,7,6,5,3,13,25;
      real_le (real_of_num (n DIV 2))
      (real_div (real_of_num n) (real_of_num 2)) [27]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [REAL_LE_RDIV_EQ; REAL_OF_NUM_LT; ARITH]),9,8,7,6,5,3,13,26;
      real_le (real_of_num 0) (real_mul c (ln (real_of_num 2))) /\
      real_le (real_of_num (n DIV 2))
      (real_div (real_of_num n) (real_of_num 2)) [28]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),9,8,7,6,5,3,13,23,27;
      real_le
      (real_mul (real_mul c (ln (real_of_num 2)))
      (real_of_num (n DIV 2)))
      (real_mul (real_mul c (ln (real_of_num 2)))
      (real_div (real_of_num n) (real_of_num 2))) [29]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_LMUL),9,8,7,6,5,3,13,28;
      real_le (real_pow (real_of_num 2) j) (real_pow (real_of_num 2) k) [30]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [REAL_POW_MONO; REAL_OF_NUM_LE; ARITH]),9,8,7,6,5,3,13;
      real_le (real_add (real_pow (real_of_num 2) k) (real_of_num 1))
      (real_of_num n)
      ==> real_le (real_pow (real_of_num 2) k)
          (real_sub (real_of_num n) (real_of_num 1)) [31]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),9,8,7,6,5,3;
      real_le (real_of_num (2 EXP k + 1)) (real_of_num n)
      ==> real_le (real_pow (real_of_num 2) k)
          (real_sub (real_of_num n) (real_of_num 1)) [32]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_POW]),9,8,7,6,5,3,31;
      2 EXP k + 1 <= n
      ==> real_le (real_pow (real_of_num 2) k)
          (real_sub (real_of_num n) (real_of_num 1)) [33]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM REAL_OF_NUM_LE]),9,8,7,6,5,3,32;
      real_le (real_pow (real_of_num 2) k)
      (real_sub (real_of_num n) (real_of_num 1)) [34]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (MATCH_MP (ARITH_RULE (parse_term "~(n <= b) ==> b + 1 <= n"))))),9,8,7,6,5,3,13,33;
      real_le (real_pow (real_of_num 2) j) (real_pow (real_of_num 2) k) /\
      real_le (real_pow (real_of_num 2) k)
      (real_sub (real_of_num n) (real_of_num 1)) [35]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),9,8,7,6,5,3,13,30,34;
      ?y.
          real_le (real_pow (real_of_num 2) j) y /\
          real_le y (real_sub (real_of_num n) (real_of_num 1)) [36]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&2 pow k")),9,8,7,6,5,3,13,35;
      real_le (real_pow (real_of_num 2) j)
      (real_sub (real_of_num n) (real_of_num 1)) [37]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),9,8,7,6,5,3,13,36;
      !x.
          real_sub (real_of_num n) (real_of_num 1) = x
          ==> real_le (real_pow (real_of_num 2) j) x
          ==> real_le
              (real_add
               (real_mul (real_of_num 4)
               (ln (real_add (real_of_num 1) x)))
              (real_of_num 3))
              (real_mul (real_mul d (ln (real_of_num 2)))
              (real_add (real_of_num 1) x)) [38]
      proof
        let x be real;
        assume real_sub (real_of_num n) (real_of_num 1) = x [39];
        (!x.
             real_lt (real_of_num 0) (real_add (real_of_num 1) x)
             ==> ((\x.
                       real_sub
                       (real_mul (real_mul d (ln (real_of_num 2)))
                       (real_add (real_of_num 1) x))
                       (real_add
                        (real_mul (real_of_num 4)
                        (ln (real_add (real_of_num 1) x)))
                       (real_of_num 3))) diffl
                  real_sub (real_mul d (ln (real_of_num 2)))
                  (real_mul (real_inv (real_add (real_of_num 1) x))
                  (real_of_num 4)))
                 x)
        ==> real_le
            (real_add
             (real_mul (real_of_num 4)
             (ln
             (real_add (real_of_num 1) (real_pow (real_of_num 2) j))))
            (real_of_num 3))
            (real_mul (real_mul d (ln (real_of_num 2)))
            (real_add (real_of_num 1) (real_pow (real_of_num 2) j))) /\
            (!x.
                 real_le (real_pow (real_of_num 2) j) x
                 ==> ((\x.
                           real_sub
                           (real_mul (real_mul d (ln (real_of_num 2)))
                           (real_add (real_of_num 1) x))
                           (real_add
                            (real_mul (real_of_num 4)
                            (ln (real_add (real_of_num 1) x)))
                           (real_of_num 3))) diffl
                      (\x.
                           real_sub (real_mul d (ln (real_of_num 2)))
                           (real_mul
                            (real_inv (real_add (real_of_num 1) x))
                           (real_of_num 4)))
                      x)
                     x) /\
            (!x.
                 real_le (real_pow (real_of_num 2) j) x
                 ==> real_le (real_of_num 0)
                     ((\x.
                           real_sub (real_mul d (ln (real_of_num 2)))
                           (real_mul
                            (real_inv (real_add (real_of_num 1) x))
                           (real_of_num 4)))
                     x)) [40]
        proof
          assume !x.
                     real_lt (real_of_num 0)
                     (real_add (real_of_num 1) x)
                     ==> ((\x.
                               real_sub
                               (real_mul
                                (real_mul d (ln (real_of_num 2)))
                               (real_add (real_of_num 1) x))
                               (real_add
                                (real_mul (real_of_num 4)
                                (ln (real_add (real_of_num 1) x)))
                               (real_of_num 3))) diffl
                          real_sub (real_mul d (ln (real_of_num 2)))
                          (real_mul
                           (real_inv (real_add (real_of_num 1) x))
                          (real_of_num 4)))
                         x [41];
          !x'.
              real_le (real_pow (real_of_num 2) j) x'
              ==> ((\x.
                        real_sub
                        (real_mul (real_mul d (ln (real_of_num 2)))
                        (real_add (real_of_num 1) x))
                        (real_add
                         (real_mul (real_of_num 4)
                         (ln (real_add (real_of_num 1) x)))
                        (real_of_num 3))) diffl
                   real_sub (real_mul d (ln (real_of_num 2)))
                   (real_mul (real_inv (real_add (real_of_num 1) x'))
                   (real_of_num 4)))
                  x' [42]
          proof
            let x' be real;
            real_lt (real_of_num 0) (real_pow (real_of_num 2) j) [43]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [REAL_POW_LT; REAL_OF_NUM_LT; ARITH]),9,8,7,6,5,3,13,39,41;
            real_le (real_pow (real_of_num 2) j) x'
            ==> real_lt (real_of_num 0) (real_add (real_of_num 1) x') [44]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "&0 < a ==> a <= x ==> &0 < &1 + x"))),9,8,7,6,5,3,13,39,41,43;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ (FIRST_ASSUM MATCH_MP_TAC) (MP_TAC th))),9,8,7,6,5,3,13,39,41,44;
          !x.
              real_le (real_pow (real_of_num 2) j) x
              ==> ((\x.
                        real_sub
                        (real_mul (real_mul d (ln (real_of_num 2)))
                        (real_add (real_of_num 1) x))
                        (real_add
                         (real_mul (real_of_num 4)
                         (ln (real_add (real_of_num 1) x)))
                        (real_of_num 3))) diffl
                   real_sub (real_mul d (ln (real_of_num 2)))
                   (real_mul (real_inv (real_add (real_of_num 1) x))
                   (real_of_num 4)))
                  x [45]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_TAC),9,8,7,6,5,3,13,39,41,42;
          !z.
              real_le (real_pow (real_of_num 2) j) z
              ==> real_le (real_of_num 0)
                  (real_sub (real_mul d (ln (real_of_num 2)))
                  (real_mul (real_inv (real_add (real_of_num 1) z))
                  (real_of_num 4))) [46]
          proof
            let z be real;
            real_le (real_pow (real_of_num 2) j) z
            ==> real_le (real_of_num 0)
                (real_sub (real_mul d (ln (real_of_num 2)))
                (real_mul (real_inv (real_add (real_of_num 1) z))
                (real_of_num 4))) [47]
            proof
              assume real_le (real_pow (real_of_num 2) j) z [48];
              real_lt (real_of_num 0)
              (real_add (real_of_num 1) (real_pow (real_of_num 2) j)) [49]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [REAL_POW_LT;
  REAL_OF_NUM_LT;
  ARITH;
  REAL_ARITH (parse_term "&0 < x ==> &0 < &1 + x")]),9,8,7,6,5,3,13,39,41,48;
              real_lt (real_of_num 0)
              (real_add (real_of_num 1) (real_pow (real_of_num 2) j)) /\
              real_le
              (real_add (real_of_num 1) (real_pow (real_of_num 2) j))
              (real_add (real_of_num 1) z) [50]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_LE_LADD]),9,8,7,6,5,3,13,39,41,48,49;
              real_le (real_inv (real_add (real_of_num 1) z))
              (real_inv
              (real_add (real_of_num 1) (real_pow (real_of_num 2) j))) [51]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_INV2),9,8,7,6,5,3,13,39,41,48,50;
              real_le
              (real_mul (real_of_num 4)
              (real_inv
              (real_add (real_of_num 1) (real_pow (real_of_num 2) j))))
              (real_mul d (ln (real_of_num 2))) [52]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [GSYM real_div]),9,8,7,6,5,3,13,39,41,48;
              real_le
              (real_mul
               (real_inv
               (real_add (real_of_num 1) (real_pow (real_of_num 2) j)))
              (real_of_num 4))
              (real_mul d (ln (real_of_num 2))) [53]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM]),9,8,7,6,5,3,13,39,41,48,52;
              real_le
              (real_inv
              (real_add (real_of_num 1) (real_pow (real_of_num 2) j)))
              (real_div (real_mul d (ln (real_of_num 2)))
              (real_of_num 4)) [54]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [REAL_LE_RDIV_EQ; REAL_OF_NUM_LT; ARITH]),9,8,7,6,5,3,13,39,41,48,53;
              real_le (real_inv (real_add (real_of_num 1) z))
              (real_inv
              (real_add (real_of_num 1) (real_pow (real_of_num 2) j))) /\
              real_le
              (real_inv
              (real_add (real_of_num 1) (real_pow (real_of_num 2) j)))
              (real_div (real_mul d (ln (real_of_num 2)))
              (real_of_num 4)) [55]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),9,8,7,6,5,3,13,39,41,48,51,54;
              real_le (real_inv (real_add (real_of_num 1) z))
              (real_div (real_mul d (ln (real_of_num 2)))
              (real_of_num 4)) [56]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) MATCH_MP_TAC
     (MATCH_MP
        (REAL_ARITH
           (parse_term
              "a <= x ==> inv(&1 + x) <= inv(&1 + a) /\\\n               inv(&1 + a) <= b ==> inv(&1 + x) <= b"))))),9,8,7,6,5,3,13,39,41,48,55;
              real_le
              (real_mul (real_inv (real_add (real_of_num 1) z))
              (real_of_num 4))
              (real_mul d (ln (real_of_num 2))) [57]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [GSYM REAL_LE_RDIV_EQ; REAL_LT_DIV; REAL_OF_NUM_LT; ARITH]),9,8,7,6,5,3,13,39,41,48,56;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_SUB_LE]),9,8,7,6,5,3,13,39,41,48,57;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),9,8,7,6,5,3,13,39,41,47;
          !x.
              real_le (real_pow (real_of_num 2) j) x
              ==> real_le (real_of_num 0)
                  (real_sub (real_mul d (ln (real_of_num 2)))
                  (real_mul (real_inv (real_add (real_of_num 1) x))
                  (real_of_num 4))) [58]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "z:real")),9,8,7,6,5,3,13,39,41,46;
          (!x.
               real_le (real_pow (real_of_num 2) j) x
               ==> ((\x.
                         real_sub
                         (real_mul (real_mul d (ln (real_of_num 2)))
                         (real_add (real_of_num 1) x))
                         (real_add
                          (real_mul (real_of_num 4)
                          (ln (real_add (real_of_num 1) x)))
                         (real_of_num 3))) diffl
                    real_sub (real_mul d (ln (real_of_num 2)))
                    (real_mul (real_inv (real_add (real_of_num 1) x))
                    (real_of_num 4)))
                   x) /\
          (!x.
               real_le (real_pow (real_of_num 2) j) x
               ==> real_le (real_of_num 0)
                   (real_sub (real_mul d (ln (real_of_num 2)))
                   (real_mul (real_inv (real_add (real_of_num 1) x))
                   (real_of_num 4)))) [59]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),9,8,7,6,5,3,13,39,41,45,58;
          (!x.
               real_le (real_pow (real_of_num 2) j) x
               ==> ((\x.
                         real_sub
                         (real_mul (real_mul d (ln (real_of_num 2)))
                         (real_add (real_of_num 1) x))
                         (real_add
                          (real_mul (real_of_num 4)
                          (ln (real_add (real_of_num 1) x)))
                         (real_of_num 3))) diffl
                    (\x.
                         real_sub (real_mul d (ln (real_of_num 2)))
                         (real_mul
                          (real_inv (real_add (real_of_num 1) x))
                         (real_of_num 4)))
                    x)
                   x) /\
          (!x.
               real_le (real_pow (real_of_num 2) j) x
               ==> real_le (real_of_num 0)
                   ((\x.
                         real_sub (real_mul d (ln (real_of_num 2)))
                         (real_mul
                          (real_inv (real_add (real_of_num 1) x))
                         (real_of_num 4)))
                   x)) [60]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),9,8,7,6,5,3,13,39,41,59;
        qed
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC)),9,8,7,6,5,3,13,39,41,9,60;
        (!x.
             real_lt (real_of_num 0) (real_add (real_of_num 1) x)
             ==> ((\x.
                       real_sub
                       (real_mul (real_mul d (ln (real_of_num 2)))
                       (real_add (real_of_num 1) x))
                       (real_add
                        (real_mul (real_of_num 4)
                        (ln (real_add (real_of_num 1) x)))
                       (real_of_num 3))) diffl
                  real_sub (real_mul d (ln (real_of_num 2)))
                  (real_mul (real_inv (real_add (real_of_num 1) x))
                  (real_of_num 4)))
                 x)
        ==> (?d'.
                 real_le
                 (real_add
                  (real_mul (real_of_num 4)
                  (ln
                  (real_add (real_of_num 1)
                  (real_pow (real_of_num 2) j))))
                 (real_of_num 3))
                 (real_mul (real_mul d (ln (real_of_num 2)))
                 (real_add (real_of_num 1)
                 (real_pow (real_of_num 2) j))) /\
                 (!x.
                      real_le (real_pow (real_of_num 2) j) x
                      ==> ((\x.
                                real_sub
                                (real_mul
                                 (real_mul d (ln (real_of_num 2)))
                                (real_add (real_of_num 1) x))
                                (real_add
                                 (real_mul (real_of_num 4)
                                 (ln (real_add (real_of_num 1) x)))
                                (real_of_num 3))) diffl
                           d' x)
                          x) /\
                 (!x.
                      real_le (real_pow (real_of_num 2) j) x
                      ==> real_le (real_of_num 0) (d' x))) [61]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "W\n  (fun (asl, w) ->\n     let tm =\n       mk_abs\n         ((parse_term \"x:real\"),\n           (rand (rator (rand (body (rand (lhand w))))))) in\n     then_ DISCH_TAC (EXISTS_TAC tm))"),9,8,7,6,5,3,13,39,40;
        (!x.
             real_lt (real_of_num 0) (real_add (real_of_num 1) x)
             ==> ((\x.
                       real_sub
                       (real_mul (real_mul d (ln (real_of_num 2)))
                       (real_add (real_of_num 1) x))
                       (real_add
                        (real_mul (real_of_num 4)
                        (ln (real_add (real_of_num 1) x)))
                       (real_of_num 3))) diffl
                  real_sub
                  (real_add
                   (real_mul (real_of_num 0)
                   (real_add (real_of_num 1) x))
                  (real_mul (real_add (real_of_num 0) (real_of_num 1))
                  (real_mul d (ln (real_of_num 2)))))
                  (real_add
                   (real_add
                    (real_mul (real_of_num 0)
                    (ln (real_add (real_of_num 1) x)))
                   (real_mul
                    (real_mul (real_inv (real_add (real_of_num 1) x))
                    (real_add (real_of_num 0) (real_of_num 1)))
                   (real_of_num 4)))
                  (real_of_num 0)))
                 x)
        ==> (?d'.
                 real_le
                 (real_add
                  (real_mul (real_of_num 4)
                  (ln
                  (real_add (real_of_num 1)
                  (real_pow (real_of_num 2) j))))
                 (real_of_num 3))
                 (real_mul (real_mul d (ln (real_of_num 2)))
                 (real_add (real_of_num 1)
                 (real_pow (real_of_num 2) j))) /\
                 (!x.
                      real_le (real_pow (real_of_num 2) j) x
                      ==> ((\x.
                                real_sub
                                (real_mul
                                 (real_mul d (ln (real_of_num 2)))
                                (real_add (real_of_num 1) x))
                                (real_add
                                 (real_mul (real_of_num 4)
                                 (ln (real_add (real_of_num 1) x)))
                                (real_of_num 3))) diffl
                           d' x)
                          x) /\
                 (!x.
                      real_le (real_pow (real_of_num 2) j) x
                      ==> real_le (real_of_num 0) (d' x))) [62]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV TOP_DEPTH_CONV)
  [REAL_MUL_LZERO; REAL_ADD_LID; REAL_ADD_RID; REAL_MUL_RID; REAL_MUL_LID]),9,8,7,6,5,3,13,39,61;
        ?d'.
            real_le
            (real_add
             (real_mul (real_of_num 4)
             (ln
             (real_add (real_of_num 1) (real_pow (real_of_num 2) j))))
            (real_of_num 3))
            (real_mul (real_mul d (ln (real_of_num 2)))
            (real_add (real_of_num 1) (real_pow (real_of_num 2) j))) /\
            (!x.
                 real_le (real_pow (real_of_num 2) j) x
                 ==> ((\x.
                           real_sub
                           (real_mul (real_mul d (ln (real_of_num 2)))
                           (real_add (real_of_num 1) x))
                           (real_add
                            (real_mul (real_of_num 4)
                            (ln (real_add (real_of_num 1) x)))
                           (real_of_num 3))) diffl
                      d' x)
                     x) /\
            (!x.
                 real_le (real_pow (real_of_num 2) j) x
                 ==> real_le (real_of_num 0) (d' x)) [63]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "W\n  (fun (asl, w) ->\n     let th =\n       DIFF_CONV\n         (lhand (rator (rand (body (rand (lhand (rand (body (rand w))))))))) in\n     MP_TAC th)"),9,8,7,6,5,3,13,39,62;
        !x.
            real_le (real_pow (real_of_num 2) j) x
            ==> real_le
                (real_add
                 (real_mul (real_of_num 4)
                 (ln (real_add (real_of_num 1) x)))
                (real_of_num 3))
                (real_mul (real_mul d (ln (real_of_num 2)))
                (real_add (real_of_num 1) x)) [64]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC OVERPOWER_LEMMA),9,8,7,6,5,3,13,39,63;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "x:real"), (parse_term "x:real"))),9,8,7,6,5,3,13,39,64;
      real_le (real_pow (real_of_num 2) j)
      (real_sub (real_of_num n) (real_of_num 1))
      ==> real_le
          (real_add
           (real_mul (real_of_num 4)
           (ln
           (real_add (real_of_num 1)
           (real_sub (real_of_num n) (real_of_num 1)))))
          (real_of_num 3))
          (real_mul (real_mul d (ln (real_of_num 2)))
          (real_add (real_of_num 1)
          (real_sub (real_of_num n) (real_of_num 1)))) [65]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "x = &n - &1")),9,8,7,6,5,3,13,38;
      real_le
      (real_add
       (real_mul (real_of_num 4)
       (ln
       (real_add (real_of_num 1)
       (real_sub (real_of_num n) (real_of_num 1)))))
      (real_of_num 3))
      (real_mul (real_mul d (ln (real_of_num 2)))
      (real_add (real_of_num 1)
      (real_sub (real_of_num n) (real_of_num 1)))) [66]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "&2 pow j <= &n - &1") MP_TAC),9,8,7,6,5,3,13,37,65;
      real_le
      (real_add (real_mul (real_of_num 4) (ln (real_of_num n)))
      (real_of_num 3))
      (real_mul (real_mul d (ln (real_of_num 2))) (real_of_num n)) [67]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SUBST1_TAC (REAL_ARITH (parse_term "&n = &1 + (&n - &1)"))),9,8,7,6,5,3,13,66;
      real_le d
      (real_sub (real_sub c (real_of_num 1))
      (real_div c (real_of_num 2))) [68]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC
  [REAL_ARITH (parse_term "d <= c - &1 - c2 <=> c2 + d + &1 <= c")]),9,8,7,6,5,3,13;
      real_le d
      (real_sub (real_sub c (real_of_num 1))
      (real_mul c (real_inv (real_of_num 2)))) [69]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM real_div]),9,8,7,6,5,3,13,68;
      real_le d
      (real_sub (real_sub c (real_of_num 1))
      (real_mul c (real_inv (real_of_num 2)))) /\
      real_le (real_of_num 0) (ln (real_of_num 2)) [70]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [LN_POS; REAL_OF_NUM_LE; ARITH]),9,8,7,6,5,3,13,69;
      real_le (real_mul d (ln (real_of_num 2)))
      (real_mul
       (real_sub (real_sub c (real_of_num 1))
       (real_mul c (real_inv (real_of_num 2))))
      (ln (real_of_num 2))) [71]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_RMUL),9,8,7,6,5,3,13,70;
      real_le (real_mul d (ln (real_of_num 2)))
      (real_mul
       (real_sub (real_sub c (real_of_num 1))
       (real_mul c (real_inv (real_of_num 2))))
      (ln (real_of_num 2))) /\
      real_le (real_of_num 0) (real_of_num n) [72]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_POS]),9,8,7,6,5,3,13,71;
      real_le
      (real_mul (real_mul d (ln (real_of_num 2))) (real_of_num n))
      (real_mul
       (real_mul
        (real_sub (real_sub c (real_of_num 1))
        (real_mul c (real_inv (real_of_num 2))))
       (ln (real_of_num 2)))
      (real_of_num n)) [73]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_RMUL),9,8,7,6,5,3,13,72;
      real_le
      (real_add (real_mul (real_of_num 4) (ln (real_of_num n)))
      (real_of_num 3))
      (real_mul (real_mul d (ln (real_of_num 2))) (real_of_num n)) /\
      real_le
      (real_mul (real_mul d (ln (real_of_num 2))) (real_of_num n))
      (real_mul
       (real_mul
        (real_sub (real_sub c (real_of_num 1))
        (real_mul c (real_inv (real_of_num 2))))
       (ln (real_of_num 2)))
      (real_of_num n)) [74]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),9,8,7,6,5,3,13,67,73;
      ?y.
          real_le
          (real_add (real_mul (real_of_num 4) (ln (real_of_num n)))
          (real_of_num 3))
          y /\
          real_le y
          (real_mul
           (real_mul
            (real_sub (real_sub c (real_of_num 1))
            (real_mul c (real_inv (real_of_num 2))))
           (ln (real_of_num 2)))
          (real_of_num n)) [75]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(d * ln (&2)) * &n")),9,8,7,6,5,3,13,74;
      real_le
      (real_add (real_mul (real_of_num 4) (ln (real_of_num n)))
      (real_of_num 3))
      (real_mul
       (real_mul
        (real_sub (real_sub c (real_of_num 1))
        (real_mul c (real_inv (real_of_num 2))))
       (ln (real_of_num 2)))
      (real_of_num n)) [76]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),9,8,7,6,5,3,13,75;
      real_le
      (real_mul (real_mul c (ln (real_of_num 2)))
      (real_mul (real_of_num n) (real_inv (real_of_num 2))))
      (real_sub
       (real_mul
        (real_mul (real_sub c (real_of_num 1)) (ln (real_of_num 2)))
       (real_of_num n))
      (real_add (real_mul (real_of_num 4) (ln (real_of_num n)))
      (real_of_num 3))) [77]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term
        "logtm <= ((c - a * b) * l2) * n\n    ==> (a * l2) * n * b <= (c * l2) * n - logtm"))),9,8,7,6,5,3,13,76;
      real_le
      (real_mul (real_mul c (ln (real_of_num 2)))
      (real_div (real_of_num n) (real_of_num 2)))
      (real_sub
       (real_mul
        (real_mul (real_sub c (real_of_num 1)) (ln (real_of_num 2)))
       (real_of_num n))
      (real_add (real_mul (real_of_num 4) (ln (real_of_num n)))
      (real_of_num 3))) [78]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [real_div]),9,8,7,6,5,3,13,77;
      real_le
      (real_mul (real_mul c (ln (real_of_num 2)))
      (real_of_num (n DIV 2)))
      (real_mul (real_mul c (ln (real_of_num 2)))
      (real_div (real_of_num n) (real_of_num 2))) /\
      real_le
      (real_mul (real_mul c (ln (real_of_num 2)))
      (real_div (real_of_num n) (real_of_num 2)))
      (real_sub
       (real_mul
        (real_mul (real_sub c (real_of_num 1)) (ln (real_of_num 2)))
       (real_of_num n))
      (real_add (real_mul (real_of_num 4) (ln (real_of_num n)))
      (real_of_num 3))) [79]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),9,8,7,6,5,3,13,29,78;
      real_le
      (real_mul (real_mul c (ln (real_of_num 2)))
      (real_of_num (n DIV 2)))
      (real_sub
       (real_mul
        (real_mul (real_sub c (real_of_num 1)) (ln (real_of_num 2)))
       (real_of_num n))
      (real_add (real_mul (real_of_num 4) (ln (real_of_num n)))
      (real_of_num 3))) [80]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (W
  (fun (asl, w) ->
     then_ (MATCH_MP_TAC REAL_LE_TRANS)
       (EXISTS_TAC (mk_comb ((rator (lhand w)), (parse_term "&n / &2")))))),9,8,7,6,5,3,13,79;
      real_le (psi (n DIV 2))
      (real_mul (real_mul c (ln (real_of_num 2)))
      (real_of_num (n DIV 2)))
      ==> real_le (psi (n DIV 2))
          (real_sub
           (real_mul
            (real_mul (real_sub c (real_of_num 1))
            (ln (real_of_num 2)))
           (real_of_num n))
          (real_add (real_mul (real_of_num 4) (ln (real_of_num n)))
          (real_of_num 3))) [81]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "a <= b ==> x <= a ==> x <= b"))),9,8,7,6,5,3,13,80;
      (n DIV 2 <= 2 EXP k
       ==> real_le (psi (n DIV 2))
           (real_mul (real_mul c (ln (real_of_num 2)))
           (real_of_num (n DIV 2))))
      ==> real_le (psi (n DIV 2))
          (real_sub
           (real_mul
            (real_mul (real_sub c (real_of_num 1))
            (ln (real_of_num 2)))
           (real_of_num n))
          (real_add (real_mul (real_of_num 4) (ln (real_of_num n)))
          (real_of_num 3))) [82]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),9,8,7,6,5,3,13,19,81;
      real_le (psi (n DIV 2))
      (real_sub
       (real_mul
        (real_mul (real_sub c (real_of_num 1)) (ln (real_of_num 2)))
       (real_of_num n))
      (real_add (real_mul (real_of_num 4) (ln (real_of_num n)))
      (real_of_num 3))) [83]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "n DIV 2")))),9,8,7,6,5,4,3,13,82;
      real_le
      (real_sub (real_mul (real_of_num n) (ln (real_of_num 2)))
      (real_add (real_mul (real_of_num 4) (ln (real_of_num n)))
      (real_of_num 3)))
      (psi n) /\
      real_le (real_sub (psi n) (psi (n DIV 2)))
      (real_add (real_mul (real_of_num n) (ln (real_of_num 2)))
      (real_add (real_mul (real_of_num 4) (ln (real_of_num n)))
      (real_of_num 3)))
      ==> real_le (psi n)
          (real_mul (real_mul c (ln (real_of_num 2))) (real_of_num n)) [84]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term
        "pn2 <= ((a - &1) * l2) * n - logtm\n    ==> u <= v /\\ pn - pn2 <= n * l2 + logtm ==> pn <= (a * l2) * n"))),9,8,7,6,5,4,3,13,83;
      real_le
      (real_sub (real_mul (real_of_num n) (ln (real_of_num 2)))
      (real_add
       (real_mul (real_of_num 4)
       (ln (if n = 0 then (real_of_num 1) else (real_of_num n))))
      (real_of_num 3)))
      (psi n) /\
      real_le (real_sub (psi n) (psi (n DIV 2)))
      (real_add (real_mul (real_of_num n) (ln (real_of_num 2)))
      (real_add
       (real_mul (real_of_num 4)
       (ln (if n = 0 then (real_of_num 1) else (real_of_num n))))
      (real_of_num 3)))
      ==> real_le (psi n)
          (real_mul (real_mul c (ln (real_of_num 2))) (real_of_num n)) [85]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(n = 0)") (fun th -> REWRITE_TAC [th])),9,8,7,6,5,4,3,13,16,84;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "n:num") PSI_BOUNDS_INDUCT)),9,8,7,6,5,4,3,13,85;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "n <= 2 EXP k")),9,8,7,6,5,4,3,10,12;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let PSI_BOUNDS_SUSTAINED = Miz3_inline.prove
 (`(!n. n <= 2 EXP k ==> psi(n) <= (c * ln(&2)) * &n)
   ==> &4 * ln(&1 + &2 pow k) + &3
         <= ((c / &2 - &1) * ln(&2)) * (&1 + &2 pow k) /\
       &4 / (&1 + &2 pow k) <= (c / &2 - &1) * ln(&2) /\ &0 <= c
           ==> !n. psi(n) <= (c * ln(&2)) * &n`,
  ("@binding:100/bertrand.ml:1341:4:PSI_BOUNDS_SUSTAINED:0", {miz|parameter k be num;
parameter c be real;
(!n.
     n <= 2 EXP k
     ==> real_le (psi n)
         (real_mul (real_mul c (ln (real_of_num 2))) (real_of_num n)))
==> real_le
    (real_add
     (real_mul (real_of_num 4)
     (ln (real_add (real_of_num 1) (real_pow (real_of_num 2) k))))
    (real_of_num 3))
    (real_mul
     (real_mul (real_sub (real_div c (real_of_num 2)) (real_of_num 1))
     (ln (real_of_num 2)))
    (real_add (real_of_num 1) (real_pow (real_of_num 2) k))) /\
    real_le
    (real_div (real_of_num 4)
    (real_add (real_of_num 1) (real_pow (real_of_num 2) k)))
    (real_mul (real_sub (real_div c (real_of_num 2)) (real_of_num 1))
    (ln (real_of_num 2))) /\
    real_le (real_of_num 0) c
==> (!n.
         real_le (psi n)
         (real_mul (real_mul c (ln (real_of_num 2))) (real_of_num n))) [1]
proof
  assume !n.
             n <= 2 EXP k
             ==> real_le (psi n)
                 (real_mul (real_mul c (ln (real_of_num 2)))
                 (real_of_num n)) [2];
  !d.
      real_sub (real_div c (real_of_num 2)) (real_of_num 1) = d
      ==> (real_le
           (real_add
            (real_mul (real_of_num 4)
            (ln
            (real_add (real_of_num 1) (real_pow (real_of_num 2) k))))
           (real_of_num 3))
           (real_mul (real_mul d (ln (real_of_num 2)))
           (real_add (real_of_num 1) (real_pow (real_of_num 2) k))) /\
           real_le
           (real_div (real_of_num 4)
           (real_add (real_of_num 1) (real_pow (real_of_num 2) k)))
           (real_mul d (ln (real_of_num 2))) /\
           real_le (real_of_num 0) c) /\
          real_le
          (real_add (real_div c (real_of_num 2))
          (real_add d (real_of_num 1)))
          c
      ==> (!n.
               real_le (psi n)
               (real_mul (real_mul c (ln (real_of_num 2)))
               (real_of_num n))) [3]
  proof
    let d be real;
    assume real_sub (real_div c (real_of_num 2)) (real_of_num 1) = d [4];
    (!k'.
    k <= k' /\
    (!n.
    n <= 2 EXP k'
    ==> real_le (psi n)
        (real_mul (real_mul c (ln (real_of_num 2))) (real_of_num n)))
    ==> (!n.
        n <= 2 EXP SUC k'
        ==> real_le (psi n)
            (real_mul (real_mul c (ln (real_of_num 2)))
            (real_of_num n))))
    ==> (!n.
    real_le (psi n)
    (real_mul (real_mul c (ln (real_of_num 2))) (real_of_num n))) [5]
    proof
      assume !k'.
                 k <= k' /\
                 (!n.
                      n <= 2 EXP k'
                      ==> real_le (psi n)
                          (real_mul (real_mul c (ln (real_of_num 2)))
                          (real_of_num n)))
                 ==> (!n.
                          n <= 2 EXP SUC k'
                          ==> real_le (psi n)
                              (real_mul
                               (real_mul c (ln (real_of_num 2)))
                              (real_of_num n))) [6];
      !m.
          real_le (psi m)
          (real_mul (real_mul c (ln (real_of_num 2))) (real_of_num m)) [7]
      proof
        let m be num;
        0 <= 2 EXP 0 [8] from REWRITE_TAC [ARITH];
        !m. m <= 2 EXP m ==> SUC m <= 2 EXP SUC m [9]
        proof
          let m be num;
          assume m <= 2 EXP m [10];
          ~(2 EXP m = 0) /\ m <= 2 EXP m [11]
            by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [EXP_EQ_0; ARITH_EQ]),10;
          SUC m <= 2 * 2 EXP m [12]
            by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC
  (ARITH_RULE (parse_term "~(a = 0) /\\ m <= a ==> SUC m <= 2 * a"))),10,11;
        qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXP]),10,12;
        !m. m <= 2 EXP m [13] by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),8,9;
        m <= 2 EXP m [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SPEC_TAC ((parse_term "m:num"), (parse_term "m:num"))),2,4,6,13;
        ?j. m <= 2 EXP j [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "m:num")),2,4,6,14;
        !m.
            m <= 2 EXP 0
            ==> real_le (psi m)
                (real_mul (real_mul c (ln (real_of_num 2)))
                (real_of_num m)) [16]
        proof
          let m be num;
          assume m <= 2 EXP 0 [17];
          2 EXP 0 <= 2 EXP k [18]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [LE_EXP; ARITH_EQ; LE_0]),2,4,6,17;
          m <= 2 EXP 0 /\ 2 EXP 0 <= 2 EXP k [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,4,6,17,18;
          ?n. m <= n /\ n <= 2 EXP k [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "2 EXP 0")),2,4,6,17,19;
          m <= 2 EXP k [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),2,4,6,17,20;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),2,4,6,17,21;
        !j.
            (!m.
                 m <= 2 EXP j
                 ==> real_le (psi m)
                     (real_mul (real_mul c (ln (real_of_num 2)))
                     (real_of_num m)))
            ==> (!m.
                     m <= 2 EXP SUC j
                     ==> real_le (psi m)
                         (real_mul (real_mul c (ln (real_of_num 2)))
                         (real_of_num m))) [22]
        proof
          let j be num;
          assume !m.
                     m <= 2 EXP j
                     ==> real_le (psi m)
                         (real_mul (real_mul c (ln (real_of_num 2)))
                         (real_of_num m)) [23];
          k <= j
          ==> (!m.
                   m <= 2 EXP SUC j
                   ==> real_le (psi m)
                       (real_mul (real_mul c (ln (real_of_num 2)))
                       (real_of_num m))) [24]
          proof
            assume k <= j [25];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),2,4,6,23,25;
          ~(k <= j)
          ==> (!m.
                   m <= 2 EXP SUC j
                   ==> real_le (psi m)
                       (real_mul (real_mul c (ln (real_of_num 2)))
                       (real_of_num m))) [26]
          proof
            assume ~(k <= j) [27];
            ~(k <= j) ==> SUC j <= k [28]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ARITH_TAC),2,4,6,23;
            SUC j <= k [29]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(k <= j:num)")),2,4,6,23,27,28;
            2 EXP SUC j <= 2 EXP k [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LE_EXP; ARITH]),2,4,6,23,27,29;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "2 EXP (SUC j) <= 2 EXP k")
  (fun th -> ASM_MESON_TAC [th; LE_TRANS])),2,4,6,23,27,30;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "k <= j:num")),2,4,6,23,24,26;
        !j m.
            m <= 2 EXP j
            ==> real_le (psi m)
                (real_mul (real_mul c (ln (real_of_num 2)))
                (real_of_num m)) [31]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (INDUCT_TAC),2,4,6,16,22;
        !m j.
            m <= 2 EXP j
            ==> real_le (psi m)
                (real_mul (real_mul c (ln (real_of_num 2)))
                (real_of_num m)) [32]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),2,4,6,31;
        !j.
            m <= 2 EXP j
            ==> real_le (psi m)
                (real_mul (real_mul c (ln (real_of_num 2)))
                (real_of_num m)) [33]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SPEC_TAC ((parse_term "m:num"), (parse_term "m:num"))),2,4,6,32;
        (?j. m <= 2 EXP j)
        ==> real_le (psi m)
            (real_mul (real_mul c (ln (real_of_num 2)))
            (real_of_num m)) [34]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),2,4,6,33;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?j. m <= 2 EXP j") MP_TAC),2,4,6,15,34;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "m:num")),2,4,6,7;
    real_le
    (real_add
    (real_mul (real_of_num 4)
    (ln (real_add (real_of_num 1) (real_pow (real_of_num 2) k))))
    (real_of_num 3))
    (real_mul (real_mul d (ln (real_of_num 2)))
    (real_add (real_of_num 1) (real_pow (real_of_num 2) k))) /\
    real_le
    (real_div (real_of_num 4)
    (real_add (real_of_num 1) (real_pow (real_of_num 2) k)))
    (real_mul d (ln (real_of_num 2))) /\
    real_le (real_of_num 0) c /\
    real_le (real_add (real_div c (real_of_num 2)) (real_add d (real_of_num 1)))
    c
    ==> (!n.
    real_le (psi n)
    (real_mul (real_mul c (ln (real_of_num 2))) (real_of_num n))) [35]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) ASSUME_TAC (MATCH_MP PSI_BOUNDS_SUSTAINED_INDUCT))),2,4,5;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM CONJ_ASSOC]),2,4,35;
  (real_le
   (real_add
    (real_mul (real_of_num 4)
    (ln (real_add (real_of_num 1) (real_pow (real_of_num 2) k))))
   (real_of_num 3))
   (real_mul
    (real_mul (real_sub (real_div c (real_of_num 2)) (real_of_num 1))
    (ln (real_of_num 2)))
   (real_add (real_of_num 1) (real_pow (real_of_num 2) k))) /\
   real_le
   (real_div (real_of_num 4)
   (real_add (real_of_num 1) (real_pow (real_of_num 2) k)))
   (real_mul (real_sub (real_div c (real_of_num 2)) (real_of_num 1))
   (ln (real_of_num 2))) /\
   real_le (real_of_num 0) c) /\
  real_le
  (real_add (real_div c (real_of_num 2))
  (real_add (real_sub (real_div c (real_of_num 2)) (real_of_num 1))
  (real_of_num 1)))
  c
  ==> (!n.
           real_le (psi n)
           (real_mul (real_mul c (ln (real_of_num 2))) (real_of_num n))) [36]
    by MIZ3_HOL_BRANCHES [""] 1 (ABBREV_TAC (parse_term "d = c / &2 - &1")),2,3;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term \"c / &2 + (c / &2 - &1) + &1 <= c\"),\n      (then_\n         (REWRITE_TAC\n            [REAL_ARITH (parse_term \"c2 + (c2 - &1) + &1 = &2 * c2\")])\n         (SIMP_TAC [REAL_DIV_LMUL; REAL_OF_NUM_EQ; ARITH_EQ; REAL_LE_REFL]))) in\nDISCH_THEN ((o) MP_TAC (C CONJ lemma))"),2,36;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now apply it and get our reasonable bound.                                *)
(* ------------------------------------------------------------------------- *)

let PSI_UBOUND_LOG = Miz3_inline.prove
 (`!n. psi(n) <= (&4407 / &2048 * ln (&2)) * &n`,
  ("@binding:100/bertrand.ml:1379:4:PSI_UBOUND_LOG:0", {miz|forall n. psi n <= (&4407 / &2048 * ln (&2)) * &n
proof
  &4 *
  (&10 * (&5 * ln (&1 + inv (&8)) + ln (&1 + &6487 / &59049)) +
   &0 * ln (&1 + inv (&8)) +
   ln (&1 + &1 / &1024)) +
  &3 <=
  (&311 / &4096 *
   (&0 * (&5 * ln (&1 + inv (&8)) + ln (&1 + &6487 / &59049)) +
    &5 * ln (&1 + inv (&8)) +
    ln (&1 + &6487 / &59049))) *
  &1025 /\
  &4 / &1025 <=
  &311 / &4096 *
  (&0 * (&5 * ln (&1 + inv (&8)) + ln (&1 + &6487 / &59049)) +
   &5 * ln (&1 + inv (&8)) +
   ln (&1 + &6487 / &59049)) [sufficient5]
  proof
    thus &4 *
    (&10 * (&5 * ln (&1 + inv (&8)) + ln (&1 + &6487 / &59049)) +
     &0 * ln (&1 + inv (&8)) +
     ln (&1 + &1 / &1024)) +
    &3 <=
    (&311 / &4096 *
     (&0 * (&5 * ln (&1 + inv (&8)) + ln (&1 + &6487 / &59049)) +
      &5 * ln (&1 + inv (&8)) +
      ln (&1 + &6487 / &59049))) *
    &1025 by CONV_TAC REALCALC_REL_CONV;
    thus &4 / &1025 <=
    &311 / &4096 *
    (&0 * (&5 * ln (&1 + inv (&8)) + ln (&1 + &6487 / &59049)) +
     &5 * ln (&1 + inv (&8)) +
     ln (&1 + &6487 / &59049)) by CONV_TAC REALCALC_REL_CONV;
  end;
  &4 * ln (&1025) + &3 <= (&311 / &4096 * ln (&2)) * &1025 /\
  &4 / &1025 <= &311 / &4096 * ln (&2) [sufficient4] by CONV_TAC (ONCE_DEPTH_CONV LN_N2_CONV), sufficient5;
  &4 * ln (&1 + &2 pow 10) + &3 <=
  ((&4407 / &2048 / &2 - &1) * ln (&2)) * (&1 + &2 pow 10) /\
  &4 / (&1 + &2 pow 10) <= (&4407 / &2048 / &2 - &1) * ln (&2) /\
  &0 <= &4407 / &2048 [sufficient3] by CONV_TAC REAL_RAT_REDUCE_CONV, sufficient4;
  (forall n. n <= 2 EXP 10 ==> psi n <= (&4407 / &2048 * ln (&2)) * &n)
  ==> (forall n. psi n <= (&4407 / &2048 * ln (&2)) * &n) [sufficient2] by DISCH_THEN ((o) MATCH_MP_TAC (MATCH_MP PSI_BOUNDS_SUSTAINED)), sufficient3;
  (forall n. n <= 1024 ==> psi n <= (&4407 / &2048 * ln (&2)) * &n)
  ==> (forall n. psi n <= (&4407 / &2048 * ln (&2)) * &n) [sufficient] by SUBST1_TAC (SYM (NUM_REDUCE_CONV `2 EXP 10`)), sufficient2;
qed by MP_TAC PSI_UBOUND_1024_LOG, sufficient;
|miz}));;

let PSI_UBOUND_3_2 = Miz3_inline.prove
 (`!n. psi(n) <= &3 / &2 * &n`,
  ("@binding:100/bertrand.ml:1388:4:PSI_UBOUND_3_2:0", {miz|forall n. psi n <= &3 / &2 * &n
proof
  let n be num;
  exists y. psi n <= y /\ y <= &3 / &2 * &n [sufficient]
  proof
    take (&4407 / &2048 * ln (&2)) * &n;
    &4407 / &2048 * ln (&2) <= &3 / &2 [sufficient4] by (CONV_TAC (ONCE_DEPTH_CONV LN_N2_CONV) THEN CONV_TAC REALCALC_REL_CONV);
    &4407 / &2048 * ln (&2) <= &3 / &2 /\ &0 <= &n [sufficient3] by REWRITE_TAC [REAL_POS], sufficient4;
    (&4407 / &2048 * ln (&2)) * &n <= &3 / &2 * &n [sufficient2] by MATCH_MP_TAC REAL_LE_RMUL, sufficient3;
  qed by REWRITE_TAC [PSI_UBOUND_LOG], sufficient2;
qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Now get a lower bound.                                                    *)
(* ------------------------------------------------------------------------- *)

let PSI_LBOUND_3_5 = Miz3_inline.prove
 (`!n. 4 <= n ==> &3 / &5 * &n <= psi(n)`,
  ("@binding:100/bertrand.ml:1401:4:PSI_LBOUND_3_5:0", {miz|!n.
    4 <= n
    ==> real_le
        (real_mul (real_div (real_of_num 3) (real_of_num 5))
        (real_of_num n))
        (psi n) [1]
proof
  let n be num;
  n < 300
  ==> 4 <= n
  ==> real_le
      (real_mul (real_div (real_of_num 3) (real_of_num 5))
      (real_of_num n))
      (psi n) [2]
  proof
    assume n < 300 [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (exec_tactic "let lemma =\n  prove\n    ((parse_term \"a <= b /\\\\ b <= l /\\\\ rest ==> a <= l /\\\\ b <= l /\\\\ rest\"),\n      (MESON_TAC [REAL_LE_TRANS]))\nand tac = time (CONV_TAC (thenc_ (RAND_CONV LN_N2_CONV) REALCALC_REL_CONV)) in\nthen_\n  (then_\n     (then_\n        (then_\n           (then_\n              (then_ (POP_ASSUM MP_TAC)\n                 (SPEC_TAC ((parse_term \"n:num\"), (parse_term \"n:num\"))))\n              (CONV_TAC EXPAND_CASES_CONV)) (REWRITE_TAC PSI_LIST_300))\n        (REWRITE_TAC [LN_1; ARITH])) (CONV_TAC REAL_RAT_REDUCE_CONV))\n  (REPEAT\n     (orelse_\n        (orelse_\n           (then_\n              (then_ (MATCH_MP_TAC lemma)\n                 (CONV_TAC (LAND_CONV REAL_RAT_REDUCE_CONV)))\n              (GEN_REWRITE_TAC I [TAUT (parse_term \"T /\\\\ a <=> a\")]))\n           (thenl_ CONJ_TAC [then_ tac NO_TAC; ALL_TAC])) tac))"),3;
  ~(n < 300)
  ==> 4 <= n
  ==> real_le
      (real_mul (real_div (real_of_num 3) (real_of_num 5))
      (real_of_num n))
      (psi n) [4]
  proof
    assume ~(n < 300) [5];
    !x.
    real_sub (real_of_num n) (real_of_num 1) = x
    ==> real_le
    (real_add (real_mul (real_of_num 4) (ln (real_of_num n)))
    (real_of_num 3))
    (real_mul (real_div (real_of_num 1) (real_of_num 11))
    (real_of_num n)) [6]
    proof
      let x be real;
      assume real_sub (real_of_num n) (real_of_num 1) = x [7];
      (real_of_num n) =
      real_add (real_of_num 1)
      (real_sub (real_of_num n) (real_of_num 1)) [8]
        by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),5,7;
      (real_of_num n) = real_add (real_of_num 1) x [9]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXPAND_TAC "x"),5,7,8;
      ~(n < 300) ==> 300 <= n [10]
        by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),7;
      300 <= n [11]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "~(n < 300)")),5,7,10;
      real_le (real_add (real_of_num 299) (real_of_num 1))
      (real_of_num n) [12]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_ADD; REAL_OF_NUM_LE; ARITH]),5,7,11;
      real_le (real_of_num 299)
      (real_sub (real_of_num n) (real_of_num 1)) [13]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_LE_SUB_LADD]),5,7,12;
      real_le (real_of_num 299) x [14]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXPAND_TAC "x"),5,7,13;
      (!x.
           real_lt (real_of_num 0) (real_add (real_of_num 1) x)
           ==> ((\x.
                     real_sub
                     (real_mul
                      (real_div (real_of_num 1) (real_of_num 11))
                     (real_add (real_of_num 1) x))
                     (real_add
                      (real_mul (real_of_num 4)
                      (ln (real_add (real_of_num 1) x)))
                     (real_of_num 3))) diffl
                real_sub (real_div (real_of_num 1) (real_of_num 11))
                (real_mul (real_inv (real_add (real_of_num 1) x))
                (real_of_num 4)))
               x)
      ==> real_le
          (real_add
           (real_mul (real_of_num 4)
           (ln (real_add (real_of_num 1) (real_of_num 299))))
          (real_of_num 3))
          (real_mul (real_div (real_of_num 1) (real_of_num 11))
          (real_add (real_of_num 1) (real_of_num 299))) /\
          (!x.
               real_le (real_of_num 299) x
               ==> ((\x.
                         real_sub
                         (real_mul
                          (real_div (real_of_num 1) (real_of_num 11))
                         (real_add (real_of_num 1) x))
                         (real_add
                          (real_mul (real_of_num 4)
                          (ln (real_add (real_of_num 1) x)))
                         (real_of_num 3))) diffl
                    (\x.
                         real_sub
                         (real_div (real_of_num 1) (real_of_num 11))
                         (real_mul
                          (real_inv (real_add (real_of_num 1) x))
                         (real_of_num 4)))
                    x)
                   x) /\
          (!x.
               real_le (real_of_num 299) x
               ==> real_le (real_of_num 0)
                   ((\x.
                         real_sub
                         (real_div (real_of_num 1) (real_of_num 11))
                         (real_mul
                          (real_inv (real_add (real_of_num 1) x))
                         (real_of_num 4)))
                   x)) [15]
      proof
        assume !x.
                   real_lt (real_of_num 0) (real_add (real_of_num 1) x)
                   ==> ((\x.
                             real_sub
                             (real_mul
                              (real_div (real_of_num 1)
                              (real_of_num 11))
                             (real_add (real_of_num 1) x))
                             (real_add
                              (real_mul (real_of_num 4)
                              (ln (real_add (real_of_num 1) x)))
                             (real_of_num 3))) diffl
                        real_sub
                        (real_div (real_of_num 1) (real_of_num 11))
                        (real_mul
                         (real_inv (real_add (real_of_num 1) x))
                        (real_of_num 4)))
                       x [16];
        real_le
        (real_add
         (real_mul (real_of_num 4)
         (real_add
          (real_mul (real_of_num 8)
          (real_add
           (real_mul (real_of_num 5)
           (ln (real_add (real_of_num 1) (real_inv (real_of_num 8)))))
          (ln
          (real_add (real_of_num 1)
          (real_div (real_of_num 6487) (real_of_num 59049))))))
         (real_add
          (real_mul (real_of_num 1)
          (ln (real_add (real_of_num 1) (real_inv (real_of_num 8)))))
         (ln
         (real_add (real_of_num 1)
         (real_div (real_of_num 1) (real_of_num 24)))))))
        (real_of_num 3))
        (real_div (real_of_num 300) (real_of_num 11)) [17]
          by MIZ3_HOL_CONTEXT [""] (CONV_TAC REALCALC_REL_CONV),16;
        real_le
        (real_add (real_mul (real_of_num 4) (ln (real_of_num 300)))
        (real_of_num 3))
        (real_div (real_of_num 300) (real_of_num 11)) [18]
          by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC (ONCE_DEPTH_CONV LN_N2_CONV)),16,17;
        real_le
        (real_add
         (real_mul (real_of_num 4)
         (ln (real_add (real_of_num 1) (real_of_num 299))))
        (real_of_num 3))
        (real_mul (real_div (real_of_num 1) (real_of_num 11))
        (real_add (real_of_num 1) (real_of_num 299))) [19]
          by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),16,18;
        !x.
            real_le (real_of_num 299) x
            ==> ((\x.
                      real_sub
                      (real_mul
                       (real_div (real_of_num 1) (real_of_num 11))
                      (real_add (real_of_num 1) x))
                      (real_add
                       (real_mul (real_of_num 4)
                       (ln (real_add (real_of_num 1) x)))
                      (real_of_num 3))) diffl
                 real_sub (real_div (real_of_num 1) (real_of_num 11))
                 (real_mul (real_inv (real_add (real_of_num 1) x))
                 (real_of_num 4)))
                x [20]
        proof
          let x be real;
          real_le (real_of_num 299) x
          ==> real_lt (real_of_num 0) (real_add (real_of_num 1) x) [21]
            by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),16;
        qed
          by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (fun th -> then_ (FIRST_ASSUM MATCH_MP_TAC) (MP_TAC th))),16,21;
        !x.
            real_le (real_of_num 299) x
            ==> real_le (real_of_num 0)
                (real_sub (real_div (real_of_num 1) (real_of_num 11))
                (real_mul (real_inv (real_add (real_of_num 1) x))
                (real_of_num 4))) [22]
        proof
          let x be real;
          real_le (real_of_num 299) x
          ==> real_le (real_of_num 0)
              (real_sub (real_div (real_of_num 1) (real_of_num 11))
              (real_mul (real_inv (real_add (real_of_num 1) x))
              (real_of_num 4))) [23]
          proof
            assume real_le (real_of_num 299) x [24];
            real_le (real_of_num 299) x
            ==> real_lt (real_of_num 0)
                (real_add (real_of_num 1) (real_of_num 299)) /\
                real_le (real_add (real_of_num 1) (real_of_num 299))
                (real_add (real_of_num 1) x) [25] from REAL_ARITH_TAC;
            real_lt (real_of_num 0)
            (real_add (real_of_num 1) (real_of_num 299)) /\
            real_le (real_add (real_of_num 1) (real_of_num 299))
            (real_add (real_of_num 1) x) [26]
              by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),24,25;
            real_le (real_inv (real_add (real_of_num 1) x))
            (real_inv (real_add (real_of_num 1) (real_of_num 299))) [27]
              by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_LE_INV2),24,26;
            real_le
            (real_inv (real_add (real_of_num 1) (real_of_num 299)))
            (real_div (real_div (real_of_num 1) (real_of_num 11))
            (real_of_num 4)) [28]
              by MIZ3_HOL_CONTEXT [""] (CONV_TAC REAL_RAT_REDUCE_CONV),24;
            real_le (real_inv (real_add (real_of_num 1) x))
            (real_inv (real_add (real_of_num 1) (real_of_num 299))) /\
            real_le
            (real_inv (real_add (real_of_num 1) (real_of_num 299)))
            (real_div (real_div (real_of_num 1) (real_of_num 11))
            (real_of_num 4)) [29]
              by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),24,27,28;
            ?y.
                real_le (real_inv (real_add (real_of_num 1) x)) y /\
                real_le y
                (real_div (real_div (real_of_num 1) (real_of_num 11))
                (real_of_num 4)) [30]
              by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "inv(&1 + &299)")),24,29;
            real_le (real_inv (real_add (real_of_num 1) x))
            (real_div (real_div (real_of_num 1) (real_of_num 11))
            (real_of_num 4)) [31]
              by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_LE_TRANS),24,30;
            real_le
            (real_mul (real_inv (real_add (real_of_num 1) x))
            (real_of_num 4))
            (real_div (real_of_num 1) (real_of_num 11)) [32]
              by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [GSYM REAL_LE_RDIV_EQ; REAL_OF_NUM_LT; ARITH]),24,31;
          qed
            by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_SUB_LE]),24,32;
        qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),23;
        (!x.
             real_le (real_of_num 299) x
             ==> ((\x.
                       real_sub
                       (real_mul
                        (real_div (real_of_num 1) (real_of_num 11))
                       (real_add (real_of_num 1) x))
                       (real_add
                        (real_mul (real_of_num 4)
                        (ln (real_add (real_of_num 1) x)))
                       (real_of_num 3))) diffl
                  real_sub (real_div (real_of_num 1) (real_of_num 11))
                  (real_mul (real_inv (real_add (real_of_num 1) x))
                  (real_of_num 4)))
                 x) /\
        (!x.
             real_le (real_of_num 299) x
             ==> real_le (real_of_num 0)
                 (real_sub (real_div (real_of_num 1) (real_of_num 11))
                 (real_mul (real_inv (real_add (real_of_num 1) x))
                 (real_of_num 4)))) [33]
          by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),16,20,22;
        (!x.
             real_le (real_of_num 299) x
             ==> ((\x.
                       real_sub
                       (real_mul
                        (real_div (real_of_num 1) (real_of_num 11))
                       (real_add (real_of_num 1) x))
                       (real_add
                        (real_mul (real_of_num 4)
                        (ln (real_add (real_of_num 1) x)))
                       (real_of_num 3))) diffl
                  (\x.
                       real_sub
                       (real_div (real_of_num 1) (real_of_num 11))
                       (real_mul
                        (real_inv (real_add (real_of_num 1) x))
                       (real_of_num 4)))
                  x)
                 x) /\
        (!x.
             real_le (real_of_num 299) x
             ==> real_le (real_of_num 0)
                 ((\x.
                       real_sub
                       (real_div (real_of_num 1) (real_of_num 11))
                       (real_mul
                        (real_inv (real_add (real_of_num 1) x))
                       (real_of_num 4)))
                 x)) [34]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [])),16,33;
      qed
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC)),16,19,34;
      (!x.
           real_lt (real_of_num 0) (real_add (real_of_num 1) x)
           ==> ((\x.
                     real_sub
                     (real_mul
                      (real_div (real_of_num 1) (real_of_num 11))
                     (real_add (real_of_num 1) x))
                     (real_add
                      (real_mul (real_of_num 4)
                      (ln (real_add (real_of_num 1) x)))
                     (real_of_num 3))) diffl
                real_sub (real_div (real_of_num 1) (real_of_num 11))
                (real_mul (real_inv (real_add (real_of_num 1) x))
                (real_of_num 4)))
               x)
      ==> (?d.
               real_le
               (real_add
                (real_mul (real_of_num 4)
                (ln (real_add (real_of_num 1) (real_of_num 299))))
               (real_of_num 3))
               (real_mul (real_div (real_of_num 1) (real_of_num 11))
               (real_add (real_of_num 1) (real_of_num 299))) /\
               (!x.
                    real_le (real_of_num 299) x
                    ==> ((\x.
                              real_sub
                              (real_mul
                               (real_div (real_of_num 1)
                               (real_of_num 11))
                              (real_add (real_of_num 1) x))
                              (real_add
                               (real_mul (real_of_num 4)
                               (ln (real_add (real_of_num 1) x)))
                              (real_of_num 3))) diffl
                         d x)
                        x) /\
               (!x.
                    real_le (real_of_num 299) x
                    ==> real_le (real_of_num 0) (d x))) [35]
        by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "W\n  (fun (asl, w) ->\n     let tm =\n       mk_abs\n         ((parse_term \"x:real\"),\n           (rand (rator (rand (body (rand (lhand w))))))) in\n     then_ DISCH_TAC (EXISTS_TAC tm))"),15;
      (!x.
           real_lt (real_of_num 0) (real_add (real_of_num 1) x)
           ==> ((\x.
                     real_sub
                     (real_mul
                      (real_div (real_of_num 1) (real_of_num 11))
                     (real_add (real_of_num 1) x))
                     (real_add
                      (real_mul (real_of_num 4)
                      (ln (real_add (real_of_num 1) x)))
                     (real_of_num 3))) diffl
                real_sub
                (real_add
                 (real_mul (real_of_num 0)
                 (real_add (real_of_num 1) x))
                (real_mul (real_add (real_of_num 0) (real_of_num 1))
                (real_div (real_of_num 1) (real_of_num 11))))
                (real_add
                 (real_add
                  (real_mul (real_of_num 0)
                  (ln (real_add (real_of_num 1) x)))
                 (real_mul
                  (real_mul (real_inv (real_add (real_of_num 1) x))
                  (real_add (real_of_num 0) (real_of_num 1)))
                 (real_of_num 4)))
                (real_of_num 0)))
               x)
      ==> (?d.
               real_le
               (real_add
                (real_mul (real_of_num 4)
                (ln (real_add (real_of_num 1) (real_of_num 299))))
               (real_of_num 3))
               (real_mul (real_div (real_of_num 1) (real_of_num 11))
               (real_add (real_of_num 1) (real_of_num 299))) /\
               (!x.
                    real_le (real_of_num 299) x
                    ==> ((\x.
                              real_sub
                              (real_mul
                               (real_div (real_of_num 1)
                               (real_of_num 11))
                              (real_add (real_of_num 1) x))
                              (real_add
                               (real_mul (real_of_num 4)
                               (ln (real_add (real_of_num 1) x)))
                              (real_of_num 3))) diffl
                         d x)
                        x) /\
               (!x.
                    real_le (real_of_num 299) x
                    ==> real_le (real_of_num 0) (d x))) [36]
        by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) LAND_CONV TOP_DEPTH_CONV)
  [REAL_MUL_LZERO; REAL_ADD_LID; REAL_ADD_RID; REAL_MUL_RID; REAL_MUL_LID]),35;
      ?d.
          real_le
          (real_add
           (real_mul (real_of_num 4)
           (ln (real_add (real_of_num 1) (real_of_num 299))))
          (real_of_num 3))
          (real_mul (real_div (real_of_num 1) (real_of_num 11))
          (real_add (real_of_num 1) (real_of_num 299))) /\
          (!x.
               real_le (real_of_num 299) x
               ==> ((\x.
                         real_sub
                         (real_mul
                          (real_div (real_of_num 1) (real_of_num 11))
                         (real_add (real_of_num 1) x))
                         (real_add
                          (real_mul (real_of_num 4)
                          (ln (real_add (real_of_num 1) x)))
                         (real_of_num 3))) diffl
                    d x)
                   x) /\
          (!x.
               real_le (real_of_num 299) x
               ==> real_le (real_of_num 0) (d x)) [37]
        by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "W\n  (fun (asl, w) ->\n     let th =\n       DIFF_CONV\n         (lhand (rator (rand (body (rand (lhand (rand (body (rand w))))))))) in\n     MP_TAC th)"),36;
      !x.
          real_le (real_of_num 299) x
          ==> real_le
              (real_add
               (real_mul (real_of_num 4)
               (ln (real_add (real_of_num 1) x)))
              (real_of_num 3))
              (real_mul (real_div (real_of_num 1) (real_of_num 11))
              (real_add (real_of_num 1) x)) [38]
        by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC OVERPOWER_LEMMA),37;
      real_le (real_of_num 299) x
      ==> real_le
          (real_add
           (real_mul (real_of_num 4) (ln (real_add (real_of_num 1) x)))
          (real_of_num 3))
          (real_mul (real_div (real_of_num 1) (real_of_num 11))
          (real_add (real_of_num 1) x)) [39]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (SPEC_TAC ((parse_term "x:real"), (parse_term "x:real"))),5,7,38;
      real_le
      (real_add
       (real_mul (real_of_num 4) (ln (real_add (real_of_num 1) x)))
      (real_of_num 3))
      (real_mul (real_div (real_of_num 1) (real_of_num 11))
      (real_add (real_of_num 1) x)) [40]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "&299 <= x") MP_TAC),5,7,14,39;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "&n = &1 + x") SUBST1_TAC),5,7,9,40;
    real_le
    (real_add (real_mul (real_of_num 4) (ln (real_of_num n))) (real_of_num 3))
    (real_mul (real_div (real_of_num 1) (real_of_num 11)) (real_of_num n)) [41]
      by MIZ3_HOL_BRANCHES [""] 1 (ABBREV_TAC (parse_term "x = &n - &1")),5,6;
    real_le (real_div (real_of_num 1) (real_of_num 11))
    (real_add
    (real_add
    (real_mul (real_of_num 0)
    (real_add
    (real_mul (real_of_num 5)
    (ln (real_add (real_of_num 1) (real_inv (real_of_num 8)))))
    (ln
    (real_add (real_of_num 1)
    (real_div (real_of_num 6487) (real_of_num 59049))))))
    (real_add
    (real_mul (real_of_num 5)
    (ln (real_add (real_of_num 1) (real_inv (real_of_num 8)))))
    (ln
    (real_add (real_of_num 1) (real_div (real_of_num 6487) (real_of_num 59049))))))
    (real_neg (real_div (real_of_num 3) (real_of_num 5)))) [42]
      by MIZ3_HOL_CONTEXT [""] (CONV_TAC REALCALC_REL_CONV),5;
    real_le (real_div (real_of_num 1) (real_of_num 11))
    (real_add (ln (real_of_num 2))
    (real_neg (real_div (real_of_num 3) (real_of_num 5)))) [43]
      by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC (ONCE_DEPTH_CONV LN_N2_CONV)),5,42;
    real_le (real_div (real_of_num 1) (real_of_num 11))
    (real_sub (ln (real_of_num 2)) (real_div (real_of_num 3) (real_of_num 5))) [44]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [real_sub]),5,43;
    real_le (real_div (real_of_num 1) (real_of_num 11))
    (real_sub (ln (real_of_num 2)) (real_div (real_of_num 3) (real_of_num 5))) /\
    real_le (real_of_num 0) (real_of_num n) [45]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_POS]),5,44;
    real_le
    (real_mul (real_div (real_of_num 1) (real_of_num 11)) (real_of_num n))
    (real_mul
    (real_sub (ln (real_of_num 2)) (real_div (real_of_num 3) (real_of_num 5)))
    (real_of_num n)) [46]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_LE_RMUL),5,45;
    real_le
    (real_add (real_mul (real_of_num 4) (ln (real_of_num n))) (real_of_num 3))
    (real_mul (real_div (real_of_num 1) (real_of_num 11)) (real_of_num n)) /\
    real_le
    (real_mul (real_div (real_of_num 1) (real_of_num 11)) (real_of_num n))
    (real_mul
    (real_sub (ln (real_of_num 2)) (real_div (real_of_num 3) (real_of_num 5)))
    (real_of_num n)) [47] by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),5,41,46;
    ?y.
    real_le
    (real_add (real_mul (real_of_num 4) (ln (real_of_num n)))
    (real_of_num 3))
    y /\
    real_le y
    (real_mul
    (real_sub (ln (real_of_num 2))
    (real_div (real_of_num 3) (real_of_num 5)))
    (real_of_num n)) [48]
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "&1 / &11 * &n")),5,47;
    real_le
    (real_add (real_mul (real_of_num 4) (ln (real_of_num n))) (real_of_num 3))
    (real_mul
    (real_sub (ln (real_of_num 2)) (real_div (real_of_num 3) (real_of_num 5)))
    (real_of_num n)) [49]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_LE_TRANS),5,48;
    real_le
    (real_add (real_mul (real_of_num 4) (ln (real_of_num n))) (real_of_num 3))
    (real_mul (real_of_num n)
    (real_sub (ln (real_of_num 2)) (real_div (real_of_num 3) (real_of_num 5)))) [50]
      by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM]),5,49;
    real_le (real_mul (real_div (real_of_num 3) (real_of_num 5)) (real_of_num n))
    (real_sub (real_mul (real_of_num n) (ln (real_of_num 2)))
    (real_add (real_mul (real_of_num 4) (ln (real_of_num n))) (real_of_num 3))) [51]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "c <= n * (b - a) ==> a * n <= n * b - c"))),5,50;
    real_le (real_mul (real_div (real_of_num 3) (real_of_num 5)) (real_of_num n))
    (real_sub (real_mul (real_of_num n) (ln (real_of_num 2)))
    (real_add
    (real_mul (real_of_num 4)
    (ln (if n = 0 then (real_of_num 1) else (real_of_num n))))
    (real_of_num 3))) [52]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "~(n < 300) ==> ~(n = 0)")]),5,51;
    real_le
    (real_sub (real_mul (real_of_num n) (ln (real_of_num 2)))
    (real_add
    (real_mul (real_of_num 4)
    (ln (if n = 0 then (real_of_num 1) else (real_of_num n))))
    (real_of_num 3)))
    (psi n)
    ==> real_le
    (real_mul (real_div (real_of_num 3) (real_of_num 5)) (real_of_num n))
    (psi n) [53]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "a <= b ==> b <= x ==> a <= x"))),5,52;
    real_le (real_mul (real_div (real_of_num 3) (real_of_num 5)) (real_of_num n))
    (psi n) [54]
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (CONJUNCT1 (SPEC (parse_term "n:num") PSI_BOUNDS_INDUCT))),5,53;
  qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (K ALL_TAC)),5,54;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n < 300")),2,4;
|miz}));;

(* ========================================================================= *)
(* Now the related theta function.                                           *)
(* ========================================================================= *)

let theta = new_definition
  `theta(n) = sum(1,n) (\p. if prime p then ln(&p) else &0)`;;

(* ------------------------------------------------------------------------- *)
(* An optimized rule to give theta(n) for all n <= some N.                   *)
(* ------------------------------------------------------------------------- *)

let THETA_LIST =
  let THETA_0 = Miz3_inline.prove
   (`theta(0) = ln(&1)`,
    ("@binding:100/bertrand.ml:1483:16:__miz3_local_68509:0", {miz|theta 0 = ln (&1) by REWRITE_TAC [theta; sum; LN_1];
|miz}))
  and THETA_SUC = Miz3_inline.prove
   (`theta(SUC n) = theta(n) + (if prime(SUC n) then ln(&(SUC n)) else &0)`,
    ("@binding:100/bertrand.ml:1486:18:__miz3_local_68593:0", {miz|parameter n be num;
theta (SUC n) = theta n + (if prime (SUC n) then ln (&(SUC n)) else &0) by REWRITE_TAC [theta; sum; ADD1; ADD_AC];
|miz}))
  and n_tm = `n:num`
  and SIMPER_CONV =
    NUM_REDUCE_CONV THENC
    ONCE_DEPTH_CONV PRIME_CONV THENC
    GEN_REWRITE_CONV TOP_DEPTH_CONV
     [COND_CLAUSES; REAL_ADD_LID; REAL_ADD_RID] THENC
    SIMP_CONV [GSYM LN_MUL; REAL_OF_NUM_MUL; REAL_OF_NUM_LT; ARITH] in
  let rec THETA_LIST n =
    if n = 0 then [THETA_0] else
    let ths = THETA_LIST (n - 1) in
    let th1 = INST [mk_small_numeral(n-1),n_tm] THETA_SUC in
    let th2 = GEN_REWRITE_RULE (RAND_CONV o LAND_CONV) [hd ths] th1 in
    CONV_RULE SIMPER_CONV th2::ths in
  THETA_LIST;;

(* ------------------------------------------------------------------------- *)
(* Split up the psi sum to show close relationship with theta.               *)
(* ------------------------------------------------------------------------- *)

let PRIMEPOW_ODD_EVEN = Miz3_inline.prove
 (`!p q j k.
     ~(prime(p) /\ prime(q) /\ 1 <= j /\ (p EXP (2 * j) = q EXP (2 * k + 1)))`,
  ("@binding:100/bertrand.ml:1508:4:PRIMEPOW_ODD_EVEN:0", {miz|!p q j k.
    ~(prime p /\
      prime q /\
      1 <= j /\
      p EXP (2 * j) = q EXP (2 * k + 1)) [1]
proof
  !k j q p.
      p EXP (2 * j) = q EXP (2 * k + 1)
      ==> 1 <= j
      ==> prime q
      ==> prime p
      ==> F [2]
  proof
    let k j q p be num;
    assume p EXP (2 * j) = q EXP (2 * k + 1) [3];
    assume 1 <= j [4];
    assume prime q [5];
    assume prime p [6];
    p EXP (2 * j) = q EXP (2 * k) * q
    ==> prime q /\ num_divides q (p EXP (2 * j)) [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [divides; MULT_SYM]),6,5,4;
    p EXP (2 * j) = q EXP (2 * k + 1)
    ==> prime q /\ num_divides q (p EXP (2 * j)) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EXP_ADD; EXP_1]),6,5,4,7;
    prime q /\ num_divides q (p EXP (2 * j)) [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "p EXP (2 * j) = q EXP (2 * k + 1)")),6,5,4,3,8;
    ?n. prime q /\ num_divides q (p EXP n) [10]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "2 * j")),6,5,4,3,9;
    num_divides q p [11]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC PRIME_DIVEXP),6,5,4,3,10;
    num_divides q p ==> F [12]
    proof
      assume num_divides q p [13];
      q = p [14]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [prime]),6,5,4,3,13;
      num_divides p p ==> p EXP (2 * j) = p EXP (2 * k + 1) ==> F [15]
      proof
        assume num_divides p p [16];
        assume p EXP (2 * j) = p EXP (2 * k + 1) [17];
        p = 0
        ==> ~((2 * j = 0 ==> 2 * k + 1 = 0) /\
              (if T
               then 2 * k + 1 = 0 ==> 2 * j = 0
               else p = 1 \/ 2 * k + 1 <= 2 * j)) [18]
        proof
          assume p = 0 [19];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_0]),6,6,4,16,19;
        ~(p = 0)
        ==> ~((p = 1 \/ 2 * j <= 2 * k + 1) /\
              (if F
               then 2 * k + 1 = 0 ==> 2 * j = 0
               else p = 1 \/ 2 * k + 1 <= 2 * j)) [20]
        proof
          assume ~(p = 0) [21];
          ~(p = 1) [22]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_1]),6,6,4,16,21;
          EVEN (2 * j) = EVEN (2 * k + 1) ==> F [23]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [EVEN_ADD; EVEN_MULT; ARITH_EVEN]),6,6,4,16,21;
          ~(2 * j = 2 * k + 1) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (AP_TERM (parse_term "EVEN")))),6,6,4,16,21,23;
          ~(2 * j <= 2 * k + 1 /\ 2 * k + 1 <= 2 * j) [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [LE_ANTISYM]),6,6,4,16,21,24;
          ~((p = 1 \/ 2 * j <= 2 * k + 1) /\
            (p = 1 \/ 2 * k + 1 <= 2 * j)) [26]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(p = 1)") (fun th -> REWRITE_TAC [th])),6,6,4,16,21,22,25;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC []),6,6,4,16,21,26;
        ~((if p = 0
           then 2 * j = 0 ==> 2 * k + 1 = 0
           else p = 1 \/ 2 * j <= 2 * k + 1) /\
          (if p = 0
           then 2 * k + 1 = 0 ==> 2 * j = 0
           else p = 1 \/ 2 * k + 1 <= 2 * j)) [27]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (COND_CASES_TAC),6,6,4,16,18,20;
        ~(p EXP (2 * j) <= p EXP (2 * k + 1) /\
          p EXP (2 * k + 1) <= p EXP (2 * j)) [28]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [LE_EXP]),6,6,4,16,27;
        p EXP (2 * j) = p EXP (2 * k + 1) ==> F [29]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GSYM LE_ANTISYM]),6,6,4,16,28;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "p EXP (2 * j) = p EXP (2 * k + 1)")),6,6,4,17,16,29;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "q = p:num") SUBST_ALL_TAC),6,5,4,3,13,14,15;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "q divides p") ASSUME_TAC),6,5,4,3,11,12;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let PSI_SPLIT = Miz3_inline.prove
 (`psi(n) = theta(n) +
            sum(1,n) (\d. if ?p k. 1 <= k /\ prime p /\ (d = p EXP (2 * k))
                          then ln(&(aprimedivisor d)) else &0) +
            sum(1,n) (\d. if ?p k. 1 <= k /\ prime p /\ (d = p EXP (2 * k + 1))
                          then ln(&(aprimedivisor d)) else &0)`,
  ("@binding:100/bertrand.ml:1530:4:PSI_SPLIT:0", {miz|parameter n be num;
psi n =
real_add (theta n)
(real_add
 (psum (1,n)
 (\d.
      if ?p k. 1 <= k /\ prime p /\ d = p EXP (2 * k)
      then ln (real_of_num (aprimedivisor d))
      else (real_of_num 0)))
(psum (1,n)
(\d.
     if ?p k. 1 <= k /\ prime p /\ d = p EXP (2 * k + 1)
     then ln (real_of_num (aprimedivisor d))
     else (real_of_num 0)))) [1]
proof
  !r.
      1 <= r /\ r < n + 1
      ==> (\d. mangoldt d) r =
          (\n.
               real_add
               (if prime n then ln (real_of_num n) else (real_of_num 0))
               (real_add
                (if ?p k. 1 <= k /\ prime p /\ n = p EXP (2 * k)
                 then ln (real_of_num (aprimedivisor n))
                 else (real_of_num 0))
               (if ?p k. 1 <= k /\ prime p /\ n = p EXP (2 * k + 1)
                then ln (real_of_num (aprimedivisor n))
                else (real_of_num 0))))
          r [2]
  proof
    let r be num;
    r < n + 1
    ==> 1 <= r
    ==> (\d. mangoldt d) r =
    (\n.
    real_add (if prime n then ln (real_of_num n) else (real_of_num 0))
    (real_add
    (if ?p k. 1 <= k /\ prime p /\ n = p EXP (2 * k)
     then ln (real_of_num (aprimedivisor n))
     else (real_of_num 0))
    (if ?p k. 1 <= k /\ prime p /\ n = p EXP (2 * k + 1)
     then ln (real_of_num (aprimedivisor n))
     else (real_of_num 0))))
    r [3]
    proof
      assume r < n + 1 [4];
      assume 1 <= r [5];
      (?p k. 1 <= k /\ prime p /\ r = p EXP k)
      ==> (if ?p k. 1 <= k /\ prime p /\ r = p EXP k
           then ln (real_of_num (aprimedivisor r))
           else (real_of_num 0)) =
          real_add
          (if prime r then ln (real_of_num r) else (real_of_num 0))
          (real_add
           (if ?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k)
            then ln (real_of_num (aprimedivisor r))
            else (real_of_num 0))
          (if ?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k + 1)
           then ln (real_of_num (aprimedivisor r))
           else (real_of_num 0))) [6]
      proof
        assume ?p k. 1 <= k /\ prime p /\ r = p EXP k [7];
        !p m.
            1 <= m /\ prime p /\ r = p EXP m
            ==> ln (real_of_num (aprimedivisor r)) =
                real_add
                (if prime r
                 then ln (real_of_num r)
                 else (real_of_num 0))
                (real_add
                 (if ?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k)
                  then ln (real_of_num (aprimedivisor r))
                  else (real_of_num 0))
                (if ?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k + 1)
                 then ln (real_of_num (aprimedivisor r))
                 else (real_of_num 0))) [8]
        proof
          let p m be num;
          prime p
          ==> 1 <= m
          ==> r = p EXP m
          ==> ln (real_of_num (aprimedivisor r)) =
              real_add
              (if prime r then ln (real_of_num r) else (real_of_num 0))
              (real_add
               (if ?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k)
                then ln (real_of_num (aprimedivisor r))
                else (real_of_num 0))
              (if ?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k + 1)
               then ln (real_of_num (aprimedivisor r))
               else (real_of_num 0))) [9]
          proof
            assume prime p [10];
            assume 1 <= m [11];
            prime p
            ==> 1 <= m
            ==> p EXP m < n + 1
            ==> 1 <= p EXP m
            ==> ln (real_of_num (aprimedivisor (p EXP m))) =
                real_add
                (if prime (p EXP m)
                 then ln (real_of_num (p EXP m))
                 else (real_of_num 0))
                (real_add
                 (if ?p' k.
                         1 <= k /\ prime p' /\ p EXP m = p' EXP (2 * k)
                  then ln (real_of_num (aprimedivisor (p EXP m)))
                  else (real_of_num 0))
                (if ?p' k.
                        1 <= k /\
                        prime p' /\
                        p EXP m = p' EXP (2 * k + 1)
                 then ln (real_of_num (aprimedivisor (p EXP m)))
                 else (real_of_num 0))) [12]
            proof
              assume prime p [13];
              assume 1 <= m [14];
              assume p EXP m < n + 1 [15];
              assume 1 <= p EXP m [16];
              !k d.
                  m MOD 2 = d
                  ==> m DIV 2 = k
                  ==> m = k * 2 + d /\ d < 2
                  ==> ln (real_of_num (aprimedivisor (p EXP m))) =
                      real_add
                      (if prime (p EXP m)
                       then ln (real_of_num (p EXP m))
                       else (real_of_num 0))
                      (real_add
                       (if ?p' k.
                               1 <= k /\
                               prime p' /\
                               p EXP m = p' EXP (2 * k)
                        then ln (real_of_num (aprimedivisor (p EXP m)))
                        else (real_of_num 0))
                      (if ?p' k.
                              1 <= k /\
                              prime p' /\
                              p EXP m = p' EXP (2 * k + 1)
                       then ln (real_of_num (aprimedivisor (p EXP m)))
                       else (real_of_num 0))) [17]
              proof
                let k d be num;
                assume m MOD 2 = d [18];
                assume m DIV 2 = k [19];
                d < 2
                ==> (k * 2 + d) MOD 2 = d
                ==> (k * 2 + d) DIV 2 = k
                ==> prime p
                ==> 1 <= k * 2 + d
                ==> p EXP (k * 2 + d) < n + 1
                ==> 1 <= p EXP (k * 2 + d)
                ==> ln
                    (real_of_num (aprimedivisor (p EXP (k * 2 + d)))) =
                    real_add
                    (if prime (p EXP (k * 2 + d))
                     then ln (real_of_num (p EXP (k * 2 + d)))
                     else (real_of_num 0))
                    (real_add
                     (if ?p' k'.
                             1 <= k' /\
                             prime p' /\
                             p EXP (k * 2 + d) = p' EXP (2 * k')
                      then ln
                           (real_of_num (aprimedivisor
                                         (p EXP (k * 2 + d))))
                      else (real_of_num 0))
                    (if ?p' k'.
                            1 <= k' /\
                            prime p' /\
                            p EXP (k * 2 + d) = p' EXP (2 * k' + 1)
                     then ln
                          (real_of_num (aprimedivisor
                                        (p EXP (k * 2 + d))))
                     else (real_of_num 0))) [20]
                proof
                  assume d < 2 [21];
                  assume (k * 2 + d) MOD 2 = d [22];
                  assume (k * 2 + d) DIV 2 = k [23];
                  assume prime p [24];
                  assume 1 <= k * 2 + d [25];
                  assume p EXP (k * 2 + d) < n + 1 [26];
                  assume 1 <= p EXP (k * 2 + d) [27];
                  0 < 2
                  ==> (k * 2 + 0) MOD 2 = 0
                  ==> (k * 2 + 0) DIV 2 = k
                  ==> prime p
                  ==> 1 <= k * 2 + 0
                  ==> p EXP (k * 2 + 0) < n + 1
                  ==> 1 <= p EXP (k * 2 + 0)
                  ==> ln (real_of_num p) =
                      real_add
                      (if prime (p EXP (k * 2 + 0))
                       then ln (real_of_num (p EXP (k * 2 + 0)))
                       else (real_of_num 0))
                      (real_add
                       (if ?p' k'.
                               1 <= k' /\
                               prime p' /\
                               p EXP (k * 2 + 0) = p' EXP (2 * k')
                        then ln (real_of_num p)
                        else (real_of_num 0))
                      (if ?p' k'.
                              1 <= k' /\
                              prime p' /\
                              p EXP (k * 2 + 0) = p' EXP (2 * k' + 1)
                       then ln (real_of_num p)
                       else (real_of_num 0))) [28]
                  proof
                    assume 0 < 2 [29];
                    assume (k * 2 + 0) MOD 2 = 0 [30];
                    assume (k * 2 + 0) DIV 2 = k [31];
                    assume prime p [32];
                    assume 1 <= k * 2 + 0 [33];
                    assume p EXP (k * 2 + 0) < n + 1 [34];
                    assume 1 <= p EXP (k * 2 + 0) [35];
                    k = 0
                    ==> 1 <= k * 2
                    ==> ln (real_of_num p) =
                        real_add
                        (if k * 2 = 1
                         then ln (real_of_num (p EXP (k * 2)))
                         else (real_of_num 0))
                        (real_add
                         (if ?p' k'.
                                 1 <= k' /\
                                 prime p' /\
                                 p EXP (k * 2) = p' EXP (2 * k')
                          then ln (real_of_num p)
                          else (real_of_num 0))
                        (if ?p' k'.
                                1 <= k' /\
                                prime p' /\
                                p EXP (k * 2) = p' EXP (2 * k' + 1)
                         then ln (real_of_num p)
                         else (real_of_num 0))) [36]
                    proof
                      assume k = 0 [37];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ARITH]),35,34,32,31,30,29,37;
                    ~(k = 0)
                    ==> 1 <= k * 2
                    ==> ln (real_of_num p) =
                        real_add
                        (if k * 2 = 1
                         then ln (real_of_num (p EXP (k * 2)))
                         else (real_of_num 0))
                        (real_add
                         (if ?p' k'.
                                 1 <= k' /\
                                 prime p' /\
                                 p EXP (k * 2) = p' EXP (2 * k')
                          then ln (real_of_num p)
                          else (real_of_num 0))
                        (if ?p' k'.
                                1 <= k' /\
                                prime p' /\
                                p EXP (k * 2) = p' EXP (2 * k' + 1)
                         then ln (real_of_num p)
                         else (real_of_num 0))) [38]
                    proof
                      assume ~(k = 0) [39];
                      1 <= k * 2
                      ==> ln (real_of_num p) =
                          real_add
                          (if k * 2 = 1
                           then ln (real_of_num (p EXP (k * 2)))
                           else (real_of_num 0))
                          (real_add
                           (if ?p' k'.
                                   1 <= k' /\
                                   prime p' /\
                                   p EXP (k * 2) = p' EXP (2 * k')
                            then ln (real_of_num p)
                            else (real_of_num 0))
                          (if ?p' k'.
                                  1 <= k' /\
                                  prime p' /\
                                  p EXP (k * 2) = p' EXP (2 * k' + 1)
                           then ln (real_of_num p)
                           else (real_of_num 0))) [40]
                      proof
                        assume 1 <= k * 2 [41];
                        EVEN (k * 2) = EVEN 1 ==> F [42]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [EVEN_MULT; ARITH_EVEN]),35,34,32,31,30,29,39,41;
                        ~(k * 2 = 1) [43]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (AP_TERM (parse_term "EVEN")))),35,34,32,31,30,29,39,41,42;
                        (?p' k'.
                             1 <= k' /\
                             prime p' /\
                             p EXP (k * 2) = p' EXP (2 * k' + 1))
                        ==> (?p' k'.
                                 1 <= k' /\
                                 prime p' /\
                                 p EXP (k * 2) = p' EXP (2 * k'))
                        ==> ln (real_of_num p) =
                            real_add (ln (real_of_num p))
                            (ln (real_of_num p)) [44]
                        proof
                          assume ?p' k'.
                                     1 <= k' /\
                                     prime p' /\
                                     p EXP (k * 2) =
                                     p' EXP (2 * k' + 1) [45];
                          assume ?p' k'.
                                     1 <= k' /\
                                     prime p' /\
                                     p EXP (k * 2) = p' EXP (2 * k') [46];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [PRIMEPOW_ODD_EVEN;
  MULT_SYM;
  ARITH_RULE (parse_term "~(k = 0) ==> 1 <= k")]),35,34,32,31,30,29,39,41,46,45;
                        ~(?p' k'.
                              1 <= k' /\
                              prime p' /\
                              p EXP (k * 2) = p' EXP (2 * k' + 1))
                        ==> ~(?p' k'.
                                  1 <= k' /\
                                  prime p' /\
                                  p EXP (k * 2) = p' EXP (2 * k'))
                        ==> ln (real_of_num p) = (real_of_num 0) [47]
                        proof
                          assume ~(?p' k'.
                                       1 <= k' /\
                                       prime p' /\
                                       p EXP (k * 2) =
                                       p' EXP (2 * k' + 1)) [48];
                          assume ~(?p' k'.
                                       1 <= k' /\
                                       prime p' /\
                                       p EXP (k * 2) = p' EXP (2 * k')) [49];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [PRIMEPOW_ODD_EVEN;
  MULT_SYM;
  ARITH_RULE (parse_term "~(k = 0) ==> 1 <= k")]),35,34,32,31,30,29,39,41,49,48;
                        ln (real_of_num p) =
                        real_add (real_of_num 0)
                        (real_add
                         (if ?p' k'.
                                 1 <= k' /\
                                 prime p' /\
                                 p EXP (k * 2) = p' EXP (2 * k')
                          then ln (real_of_num p)
                          else (real_of_num 0))
                        (if ?p' k'.
                                1 <= k' /\
                                prime p' /\
                                p EXP (k * 2) = p' EXP (2 * k' + 1)
                         then ln (real_of_num p)
                         else (real_of_num 0))) [50]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC [REAL_ADD_LID; REAL_ADD_RID]))),35,34,32,31,30,29,39,41,44,47;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(k * 2 = 1)") (fun th -> REWRITE_TAC [th])),35,34,32,31,30,29,39,41,43,50;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),35,34,32,31,30,29,39,40;
                    1 <= k * 2
                    ==> ln (real_of_num p) =
                        real_add
                        (if k * 2 = 1
                         then ln (real_of_num (p EXP (k * 2)))
                         else (real_of_num 0))
                        (real_add
                         (if ?p' k'.
                                 1 <= k' /\
                                 prime p' /\
                                 p EXP (k * 2) = p' EXP (2 * k')
                          then ln (real_of_num p)
                          else (real_of_num 0))
                        (if ?p' k'.
                                1 <= k' /\
                                prime p' /\
                                p EXP (k * 2) = p' EXP (2 * k' + 1)
                         then ln (real_of_num p)
                         else (real_of_num 0))) [51]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "k = 0")),35,34,32,31,30,29,36,38;
                    1 <= k * 2 + 0
                    ==> ln (real_of_num p) =
                        real_add
                        (if k * 2 + 0 = 1
                         then ln (real_of_num (p EXP (k * 2 + 0)))
                         else (real_of_num 0))
                        (real_add
                         (if ?p' k'.
                                 1 <= k' /\
                                 prime p' /\
                                 p EXP (k * 2 + 0) = p' EXP (2 * k')
                          then ln (real_of_num p)
                          else (real_of_num 0))
                        (if ?p' k'.
                                1 <= k' /\
                                prime p' /\
                                p EXP (k * 2 + 0) = p' EXP (2 * k' + 1)
                         then ln (real_of_num p)
                         else (real_of_num 0))) [52]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD_CLAUSES]),35,34,32,31,30,29,51;
                    ln (real_of_num p) =
                    real_add
                    (if k * 2 + 0 = 1
                     then ln (real_of_num (p EXP (k * 2 + 0)))
                     else (real_of_num 0))
                    (real_add
                     (if ?p' k'.
                             1 <= k' /\
                             prime p' /\
                             p EXP (k * 2 + 0) = p' EXP (2 * k')
                      then ln (real_of_num p)
                      else (real_of_num 0))
                    (if ?p' k'.
                            1 <= k' /\
                            prime p' /\
                            p EXP (k * 2 + 0) = p' EXP (2 * k' + 1)
                     then ln (real_of_num p)
                     else (real_of_num 0))) [53]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "1 <= k * 2 + 0")),35,34,33,32,31,30,29,52;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [PRIME_EXP; ADD_EQ_0; MULT_EQ_0; ARITH_EQ]),35,34,33,32,31,30,29,53;
                  1 < 2
                  ==> (k * 2 + 1) MOD 2 = 1
                  ==> (k * 2 + 1) DIV 2 = k
                  ==> prime p
                  ==> 1 <= k * 2 + 1
                  ==> p EXP (k * 2 + 1) < n + 1
                  ==> 1 <= p EXP (k * 2 + 1)
                  ==> ln (real_of_num p) =
                      real_add
                      (if prime (p EXP (k * 2 + 1))
                       then ln (real_of_num (p EXP (k * 2 + 1)))
                       else (real_of_num 0))
                      (real_add
                       (if ?p' k'.
                               1 <= k' /\
                               prime p' /\
                               p EXP (k * 2 + 1) = p' EXP (2 * k')
                        then ln (real_of_num p)
                        else (real_of_num 0))
                      (if ?p' k'.
                              1 <= k' /\
                              prime p' /\
                              p EXP (k * 2 + 1) = p' EXP (2 * k' + 1)
                       then ln (real_of_num p)
                       else (real_of_num 0))) [54]
                  proof
                    assume 1 < 2 [55];
                    assume (k * 2 + 1) MOD 2 = 1 [56];
                    assume (k * 2 + 1) DIV 2 = k [57];
                    assume prime p [58];
                    assume 1 <= k * 2 + 1 [59];
                    assume p EXP (k * 2 + 1) < n + 1 [60];
                    assume 1 <= p EXP (k * 2 + 1) [61];
                    k = 0
                    ==> ln (real_of_num p) =
                        real_add
                        (if k * 2 + 1 = 1
                         then ln (real_of_num (p EXP (k * 2 + 1)))
                         else (real_of_num 0))
                        (real_add
                         (if ?p' k'.
                                 1 <= k' /\
                                 prime p' /\
                                 p EXP (k * 2 + 1) = p' EXP (2 * k')
                          then ln (real_of_num p)
                          else (real_of_num 0))
                        (if ?p' k'.
                                1 <= k' /\
                                prime p' /\
                                p EXP (k * 2 + 1) = p' EXP (2 * k' + 1)
                         then ln (real_of_num p)
                         else (real_of_num 0))) [62]
                    proof
                      assume k = 0 [63];
                      ln (real_of_num p) =
                      (if k * 2 + 1 = 1
                       then ln (real_of_num (p EXP (k * 2 + 1)))
                       else (real_of_num 0)) [64]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ARITH; EXP_1]),61,60,59,58,57,56,55,63;
                      (?p' k'.
                           1 <= k' /\
                           prime p' /\
                           p EXP (k * 2 + 1) = p' EXP (2 * k'))
                      ==> ln (real_of_num p) = (real_of_num 0) [65]
                      proof
                        assume ?p' k'.
                                   1 <= k' /\
                                   prime p' /\
                                   p EXP (k * 2 + 1) = p' EXP (2 * k') [66];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIMEPOW_ODD_EVEN; MULT_SYM]),61,60,59,58,57,56,55,63,66;
                      ~(?p' k'.
                            1 <= k' /\
                            prime p' /\
                            p EXP (k * 2 + 1) = p' EXP (2 * k'))
                      ==> (real_of_num 0) = (real_of_num 0) [67]
                      proof
                        assume ~(?p' k'.
                                     1 <= k' /\
                                     prime p' /\
                                     p EXP (k * 2 + 1) =
                                     p' EXP (2 * k')) [68];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),61,60,59,58,57,56,55,63,68;
                      (if ?p' k'.
                              1 <= k' /\
                              prime p' /\
                              p EXP (k * 2 + 1) = p' EXP (2 * k')
                       then ln (real_of_num p)
                       else (real_of_num 0)) =
                      (real_of_num 0) [69]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),61,60,59,58,57,56,55,63,65,67;
                      (?p' k'.
                           1 <= k' /\
                           prime p' /\
                           p EXP (k * 2 + 1) = p' EXP (2 * k' + 1))
                      ==> ln (real_of_num p) = (real_of_num 0) [70]
                      proof
                        assume ?p' k'.
                                   1 <= k' /\
                                   prime p' /\
                                   p EXP (k * 2 + 1) =
                                   p' EXP (2 * k' + 1) [71];
                        !q.
                            (?k'.
                                 1 <= k' /\
                                 prime q /\
                                 p EXP (k * 2 + 1) = q EXP (2 * k' + 1))
                            ==> ln (real_of_num p) = (real_of_num 0) [72]
                        proof
                          let q be num;
                          !j.
                              1 <= j /\
                              prime q /\
                              p EXP (k * 2 + 1) = q EXP (2 * j + 1)
                              ==> ln (real_of_num p) = (real_of_num 0) [73]
                          proof
                            let j be num;
                            p EXP (k * 2 + 1) = q EXP (2 * j + 1)
                            ==> prime q
                            ==> 1 <= j
                            ==> ln (real_of_num p) = (real_of_num 0) [74]
                            proof
                              assume p EXP (k * 2 + 1) =
                                     q EXP (2 * j + 1) [75];
                              assume prime q [76];
                              assume 1 <= j [77];
                              p EXP (k * 2) * p = q EXP (2 * j) * q
                              ==> prime q /\
                                  num_divides q (p EXP (k * 2) * p) [78]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [divides; MULT_SYM]),61,60,59,58,57,56,55,63,77,76;
                              p EXP (k * 2 + 1) = q EXP (2 * j + 1)
                              ==> prime q /\
                                  num_divides q (p EXP (k * 2 + 1)) [79]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXP_ADD; EXP_1]),61,60,59,58,57,56,55,63,77,76,78;
                              prime q /\
                              num_divides q (p EXP (k * 2 + 1)) [80]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "p EXP (k * 2 + 1) = q EXP (2 * j + 1)")),61,60,59,58,57,56,55,63,77,76,75,79;
                              ?n. prime q /\ num_divides q (p EXP n) [81]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "k * 2 + 1")),61,60,59,58,57,56,55,63,77,76,75,80;
                              num_divides q p [82]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PRIME_DIVEXP),61,60,59,58,57,56,55,63,77,76,75,81;
                              num_divides q p
                              ==> ln (real_of_num p) = (real_of_num 0) [83]
                              proof
                                assume num_divides q p [84];
                                q = p [85]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [prime]),61,60,59,58,57,56,55,63,77,76,75,84;
                                num_divides p p
                                ==> p EXP (k * 2 + 1) =
                                    p EXP (2 * j + 1)
                                ==> ln (real_of_num p) =
                                    (real_of_num 0) [86]
                                proof
                                  assume num_divides p p [87];
                                  assume p EXP (k * 2 + 1) =
                                         p EXP (2 * j + 1) [88];
                                  p = 0
                                  ==> (if p = 0
                                       then k * 2 + 1 = 0
                                            ==> 2 * j + 1 = 0
                                       else p = 1 \/
                                            k * 2 + 1 <= 2 * j + 1) /\
                                      (if p = 0
                                       then 2 * j + 1 = 0
                                            ==> k * 2 + 1 = 0
                                       else p = 1 \/
                                            2 * j + 1 <= k * 2 + 1)
                                  ==> ln (real_of_num p) =
                                      (real_of_num 0) [89]
                                  proof
                                    assume p = 0 [90];
                                  qed
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_0]),61,60,59,58,57,56,55,63,77,58,87,90;
                                  ~(p = 0)
                                  ==> (if p = 0
                                       then k * 2 + 1 = 0
                                            ==> 2 * j + 1 = 0
                                       else p = 1 \/
                                            k * 2 + 1 <= 2 * j + 1) /\
                                      (if p = 0
                                       then 2 * j + 1 = 0
                                            ==> k * 2 + 1 = 0
                                       else p = 1 \/
                                            2 * j + 1 <= k * 2 + 1)
                                  ==> ln (real_of_num p) =
                                      (real_of_num 0) [91]
                                  proof
                                    assume ~(p = 0) [92];
                                    p = 1
                                    ==> (p = 1 \/
                                         0 * 2 + 1 <= 2 * j + 1) /\
                                        (p = 1 \/
                                         2 * j + 1 <= 0 * 2 + 1)
                                    ==> ln (real_of_num p) =
                                        (real_of_num 0) [93]
                                    proof
                                      assume p = 1 [94];
                                    qed
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_1]),61,60,59,58,57,56,55,63,77,58,87,92,94;
                                    ~(p = 1)
                                    ==> (p = 1 \/
                                         0 * 2 + 1 <= 2 * j + 1) /\
                                        (p = 1 \/
                                         2 * j + 1 <= 0 * 2 + 1)
                                    ==> ln (real_of_num p) =
                                        (real_of_num 0) [95]
                                    proof
                                      assume ~(p = 1) [96];
                                      1 = 2 * j + 1
                                      ==> ln (real_of_num p) =
                                          (real_of_num 0) [97]
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [ARITH_RULE (parse_term "1 <= j ==> ~(1 = 2 * j + 1)")]),61,60,59,58,57,56,55,63,77,58,87,92,96;
                                      1 <= 2 * j + 1 /\ 2 * j + 1 <= 1
                                      ==> ln (real_of_num p) =
                                          (real_of_num 0) [98]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LE_ANTISYM]),61,60,59,58,57,56,55,63,77,58,87,92,96,97;
                                      0 * 2 + 1 <= 2 * j + 1 /\
                                      2 * j + 1 <= 0 * 2 + 1
                                      ==> ln (real_of_num p) =
                                          (real_of_num 0) [99]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD_CLAUSES; MULT_CLAUSES]),61,60,59,58,57,56,55,63,77,58,87,92,96,98;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),61,60,59,58,57,56,55,63,77,58,87,92,96,99;
                                    (p = 1 \/ 0 * 2 + 1 <= 2 * j + 1) /\
                                    (p = 1 \/ 2 * j + 1 <= 0 * 2 + 1)
                                    ==> ln (real_of_num p) =
                                        (real_of_num 0) [100]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "p = 1")),61,60,59,58,57,56,55,63,77,58,87,92,93,95;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),61,60,59,58,57,56,55,63,77,58,87,92,100;
                                  (if p = 0
                                   then k * 2 + 1 = 0 ==> 2 * j + 1 = 0
                                   else p = 1 \/ k * 2 + 1 <= 2 * j + 1) /\
                                  (if p = 0
                                   then 2 * j + 1 = 0 ==> k * 2 + 1 = 0
                                   else p = 1 \/ 2 * j + 1 <= k * 2 + 1)
                                  ==> ln (real_of_num p) =
                                      (real_of_num 0) [101]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "p = 0")),61,60,59,58,57,56,55,63,77,58,87,89,91;
                                  p EXP (k * 2 + 1) <=
                                  p EXP (2 * j + 1) /\
                                  p EXP (2 * j + 1) <=
                                  p EXP (k * 2 + 1)
                                  ==> ln (real_of_num p) =
                                      (real_of_num 0) [102]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LE_EXP]),61,60,59,58,57,56,55,63,77,58,87,101;
                                  p EXP (k * 2 + 1) = p EXP (2 * j + 1)
                                  ==> ln (real_of_num p) =
                                      (real_of_num 0) [103]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM LE_ANTISYM]),61,60,59,58,57,56,55,63,77,58,87,102;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "p EXP (k * 2 + 1) = p EXP (2 * j + 1)")),61,60,59,58,57,56,55,63,77,58,88,87,103;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "q = p:num") SUBST_ALL_TAC),61,60,59,58,57,56,55,63,77,76,75,84,85,86;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "q divides p") ASSUME_TAC),61,60,59,58,57,56,55,63,77,76,75,82,83;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),61,60,59,58,57,56,55,63,74;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "j:num") MP_TAC)),61,60,59,58,57,56,55,63,73;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (X_CHOOSE_THEN (parse_term "q:num") MP_TAC)),61,60,59,58,57,56,55,63,71,72;
                      ~(?p' k'.
                            1 <= k' /\
                            prime p' /\
                            p EXP (k * 2 + 1) = p' EXP (2 * k' + 1))
                      ==> (real_of_num 0) = (real_of_num 0) [104]
                      proof
                        assume ~(?p' k'.
                                     1 <= k' /\
                                     prime p' /\
                                     p EXP (k * 2 + 1) =
                                     p' EXP (2 * k' + 1)) [105];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),61,60,59,58,57,56,55,63,105;
                      (if ?p' k'.
                              1 <= k' /\
                              prime p' /\
                              p EXP (k * 2 + 1) = p' EXP (2 * k' + 1)
                       then ln (real_of_num p)
                       else (real_of_num 0)) =
                      (real_of_num 0) [106]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),61,60,59,58,57,56,55,63,70,104;
                      (if ?p' k'.
                              1 <= k' /\
                              prime p' /\
                              p EXP (k * 2 + 1) = p' EXP (2 * k')
                       then ln (real_of_num p)
                       else (real_of_num 0)) =
                      (real_of_num 0) /\
                      (if ?p' k'.
                              1 <= k' /\
                              prime p' /\
                              p EXP (k * 2 + 1) = p' EXP (2 * k' + 1)
                       then ln (real_of_num p)
                       else (real_of_num 0)) =
                      (real_of_num 0) [107]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),61,60,59,58,57,56,55,63,69,106;
                      ln (real_of_num p) =
                      (if k * 2 + 1 = 1
                       then ln (real_of_num (p EXP (k * 2 + 1)))
                       else (real_of_num 0)) /\
                      (if ?p' k'.
                              1 <= k' /\
                              prime p' /\
                              p EXP (k * 2 + 1) = p' EXP (2 * k')
                       then ln (real_of_num p)
                       else (real_of_num 0)) =
                      (real_of_num 0) /\
                      (if ?p' k'.
                              1 <= k' /\
                              prime p' /\
                              p EXP (k * 2 + 1) = p' EXP (2 * k' + 1)
                       then ln (real_of_num p)
                       else (real_of_num 0)) =
                      (real_of_num 0) [108]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),61,60,59,58,57,56,55,63,64,107;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term "(a = a') /\\ (b = &0) /\\ (c = &0) ==> (a = a' + b + c)"))),61,60,59,58,57,56,55,63,108;
                    ~(k = 0)
                    ==> ln (real_of_num p) =
                        real_add
                        (if k * 2 + 1 = 1
                         then ln (real_of_num (p EXP (k * 2 + 1)))
                         else (real_of_num 0))
                        (real_add
                         (if ?p' k'.
                                 1 <= k' /\
                                 prime p' /\
                                 p EXP (k * 2 + 1) = p' EXP (2 * k')
                          then ln (real_of_num p)
                          else (real_of_num 0))
                        (if ?p' k'.
                                1 <= k' /\
                                prime p' /\
                                p EXP (k * 2 + 1) = p' EXP (2 * k' + 1)
                         then ln (real_of_num p)
                         else (real_of_num 0))) [109]
                    proof
                      assume ~(k = 0) [110];
                      (?p' k'.
                           1 <= k' /\
                           prime p' /\
                           p EXP (k * 2 + 1) = p' EXP (2 * k' + 1))
                      ==> (?p' k'.
                               1 <= k' /\
                               prime p' /\
                               p EXP (k * 2 + 1) = p' EXP (2 * k'))
                      ==> ln (real_of_num p) =
                          real_add (ln (real_of_num p))
                          (ln (real_of_num p)) [111]
                      proof
                        assume ?p' k'.
                                   1 <= k' /\
                                   prime p' /\
                                   p EXP (k * 2 + 1) =
                                   p' EXP (2 * k' + 1) [112];
                        assume ?p' k'.
                                   1 <= k' /\
                                   prime p' /\
                                   p EXP (k * 2 + 1) = p' EXP (2 * k') [113];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [PRIMEPOW_ODD_EVEN;
  MULT_SYM;
  ARITH_RULE (parse_term "~(k = 0) ==> 1 <= k")]),61,60,59,58,57,56,55,110,113,112;
                      ~(?p' k'.
                            1 <= k' /\
                            prime p' /\
                            p EXP (k * 2 + 1) = p' EXP (2 * k' + 1))
                      ==> ~(?p' k'.
                                1 <= k' /\
                                prime p' /\
                                p EXP (k * 2 + 1) = p' EXP (2 * k'))
                      ==> ln (real_of_num p) = (real_of_num 0) [114]
                      proof
                        assume ~(?p' k'.
                                     1 <= k' /\
                                     prime p' /\
                                     p EXP (k * 2 + 1) =
                                     p' EXP (2 * k' + 1)) [115];
                        assume ~(?p' k'.
                                     1 <= k' /\
                                     prime p' /\
                                     p EXP (k * 2 + 1) =
                                     p' EXP (2 * k')) [116];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [PRIMEPOW_ODD_EVEN;
  MULT_SYM;
  ARITH_RULE (parse_term "~(k = 0) ==> 1 <= k")]),61,60,59,58,57,56,55,110,116,115;
                      ln (real_of_num p) =
                      real_add (real_of_num 0)
                      (real_add
                       (if ?p' k'.
                               1 <= k' /\
                               prime p' /\
                               p EXP (k * 2 + 1) = p' EXP (2 * k')
                        then ln (real_of_num p)
                        else (real_of_num 0))
                      (if ?p' k'.
                              1 <= k' /\
                              prime p' /\
                              p EXP (k * 2 + 1) = p' EXP (2 * k' + 1)
                       then ln (real_of_num p)
                       else (real_of_num 0))) [117]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC [REAL_ADD_LID; REAL_ADD_RID]))),61,60,59,58,57,56,55,110,111,114;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [ARITH_RULE (parse_term "(k * 2 + 1 = 1) <=> (k = 0)"); ARITH_EQ]),61,60,59,58,57,56,55,110,117;
                    ln (real_of_num p) =
                    real_add
                    (if k * 2 + 1 = 1
                     then ln (real_of_num (p EXP (k * 2 + 1)))
                     else (real_of_num 0))
                    (real_add
                     (if ?p' k'.
                             1 <= k' /\
                             prime p' /\
                             p EXP (k * 2 + 1) = p' EXP (2 * k')
                      then ln (real_of_num p)
                      else (real_of_num 0))
                    (if ?p' k'.
                            1 <= k' /\
                            prime p' /\
                            p EXP (k * 2 + 1) = p' EXP (2 * k' + 1)
                     then ln (real_of_num p)
                     else (real_of_num 0))) [118]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "k = 0")),61,60,59,58,57,56,55,62,109;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [PRIME_EXP; ADD_EQ_0; MULT_EQ_0; ARITH_EQ]),61,60,59,58,57,56,55,118;
                  ln (real_of_num p) =
                  real_add
                  (if prime (p EXP (k * 2 + d))
                   then ln (real_of_num (p EXP (k * 2 + d)))
                   else (real_of_num 0))
                  (real_add
                   (if ?p' k'.
                           1 <= k' /\
                           prime p' /\
                           p EXP (k * 2 + d) = p' EXP (2 * k')
                    then ln (real_of_num p)
                    else (real_of_num 0))
                  (if ?p' k'.
                          1 <= k' /\
                          prime p' /\
                          p EXP (k * 2 + d) = p' EXP (2 * k' + 1)
                   then ln (real_of_num p)
                   else (real_of_num 0))) [119]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (FIRST_ASSUM
  ((o) (DISJ_CASES_THEN SUBST_ALL_TAC)
     (MATCH_MP (ARITH_RULE (parse_term "d < 2 ==> (d = 0) \\/ (d = 1)"))))),27,26,25,24,23,22,21,28,54;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [APRIMEDIVISOR_PRIMEPOW]),27,26,25,24,23,22,21,119;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)),16,15,14,13,19,18,20;
              m = m DIV 2 * 2 + m MOD 2 /\ m MOD 2 < 2
              ==> ln (real_of_num (aprimedivisor (p EXP m))) =
                  real_add
                  (if prime (p EXP m)
                   then ln (real_of_num (p EXP m))
                   else (real_of_num 0))
                  (real_add
                   (if ?p' k.
                           1 <= k /\
                           prime p' /\
                           p EXP m = p' EXP (2 * k)
                    then ln (real_of_num (aprimedivisor (p EXP m)))
                    else (real_of_num 0))
                  (if ?p' k.
                          1 <= k /\
                          prime p' /\
                          p EXP m = p' EXP (2 * k + 1)
                   then ln (real_of_num (aprimedivisor (p EXP m)))
                   else (real_of_num 0))) [120]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY ABBREV_TAC [parse_term "k = m DIV 2"; parse_term "d = m MOD 2"]),16,15,14,13,17;
              (~(2 = 0) ==> m = m DIV 2 * 2 + m MOD 2 /\ m MOD 2 < 2)
              ==> ln (real_of_num (aprimedivisor (p EXP m))) =
                  real_add
                  (if prime (p EXP m)
                   then ln (real_of_num (p EXP m))
                   else (real_of_num 0))
                  (real_add
                   (if ?p' k.
                           1 <= k /\
                           prime p' /\
                           p EXP m = p' EXP (2 * k)
                    then ln (real_of_num (aprimedivisor (p EXP m)))
                    else (real_of_num 0))
                  (if ?p' k.
                          1 <= k /\
                          prime p' /\
                          p EXP m = p' EXP (2 * k + 1)
                   then ln (real_of_num (aprimedivisor (p EXP m)))
                   else (real_of_num 0))) [121]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_EQ]),16,15,14,13,120;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC (SPECL [parse_term "m:num"; parse_term "2"] DIVISION)),16,15,14,13,121;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),5,4,11,10,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),5,4,9;
        ln (real_of_num (aprimedivisor r)) =
        real_add
        (if prime r then ln (real_of_num r) else (real_of_num 0))
        (real_add
         (if ?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k)
          then ln (real_of_num (aprimedivisor r))
          else (real_of_num 0))
        (if ?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k + 1)
         then ln (real_of_num (aprimedivisor r))
         else (real_of_num 0))) [122] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM
  (X_CHOOSE_THEN (parse_term "p:num")
     (X_CHOOSE_THEN (parse_term "m:num") MP_TAC))),5,4,7,8;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,7,122;
      ~(?p k. 1 <= k /\ prime p /\ r = p EXP k)
      ==> (if ?p k. 1 <= k /\ prime p /\ r = p EXP k
           then ln (real_of_num (aprimedivisor r))
           else (real_of_num 0)) =
          real_add
          (if prime r then ln (real_of_num r) else (real_of_num 0))
          (real_add
           (if ?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k)
            then ln (real_of_num (aprimedivisor r))
            else (real_of_num 0))
          (if ?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k + 1)
           then ln (real_of_num (aprimedivisor r))
           else (real_of_num 0))) [123]
      proof
        assume ~(?p k. 1 <= k /\ prime p /\ r = p EXP k) [124];
        ~(?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k)) /\
        ~(?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k + 1)) /\
        ~prime r [125] by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC
  [ARITH_RULE (parse_term "1 <= k ==> 1 <= 2 * k /\\ 1 <= 2 * k + 1");
  EXP_1;
  LE_REFL]),5,4,124;
        (real_of_num 0) =
        real_add
        (if prime r then ln (real_of_num r) else (real_of_num 0))
        (real_add
         (if ?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k)
          then ln (real_of_num (aprimedivisor r))
          else (real_of_num 0))
        (if ?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k + 1)
         then ln (real_of_num (aprimedivisor r))
         else (real_of_num 0))) [126] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term
     "~(?p k. 1 <= k /\\ prime p /\\ (r = p EXP (2 * k))) /\\\n                  ~(?p k. 1 <= k /\\ prime p /\\ (r = p EXP (2 * k + 1))) /\\\n                  ~(prime r)")
  (fun th -> REWRITE_TAC [th; REAL_ADD_LID])),5,4,124,125;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,124,126;
      (if ?p k. 1 <= k /\ prime p /\ r = p EXP k
       then ln (real_of_num (aprimedivisor r))
       else (real_of_num 0)) =
      real_add
      (if prime r then ln (real_of_num r) else (real_of_num 0))
      (real_add
       (if ?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k)
        then ln (real_of_num (aprimedivisor r))
        else (real_of_num 0))
      (if ?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k + 1)
       then ln (real_of_num (aprimedivisor r))
       else (real_of_num 0))) [127]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "?p k. 1 <= k /\\ prime p /\\ (r = p EXP k)")),5,4,6,123;
    qed
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [mangoldt; primepow])),5,4,127;
  qed by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC)),3;
  psum (1,n) (\d. mangoldt d) =
  psum (1,n)
  (\n.
       real_add
       (if prime n then ln (real_of_num n) else (real_of_num 0))
       (real_add
        (if ?p k. 1 <= k /\ prime p /\ n = p EXP (2 * k)
         then ln (real_of_num (aprimedivisor n))
         else (real_of_num 0))
       (if ?p k. 1 <= k /\ prime p /\ n = p EXP (2 * k + 1)
        then ln (real_of_num (aprimedivisor n))
        else (real_of_num 0)))) [128]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC SUM_EQ),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [psi; theta; GSYM SUM_ADD]),128;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* General lemma about sums.                                                 *)
(* ------------------------------------------------------------------------- *)

let SUM_SURJECT = Miz3_inline.prove
 (`!f i m n p q.
        (!r. m <= r /\ r < m + n ==> &0 <= f(i r)) /\
        (!s. p <= s /\ s < p + q /\ ~(f(s) = &0)
             ==> ?r. m <= r /\ r < m + n /\ (i r = s))
        ==> sum(p,q) f <= sum(m,n) (\r. f(i r))`,
  ("@binding:100/bertrand.ml:1604:4:SUM_SURJECT:0", {miz|!f i m n p q.
    (!r. m <= r /\ r < m + n ==> real_le (real_of_num 0) (f (i r))) /\
    (!s.
         p <= s /\ s < p + q /\ ~(f s = (real_of_num 0))
         ==> (?r. m <= r /\ r < m + n /\ i r = s))
    ==> real_le (psum (p,q) f) (psum (m,n) (\r. f (i r))) [1]
proof
  !p q m n f i.
      (!s.
           p <= s /\ s < p + q /\ ~(f s = (real_of_num 0))
           ==> (?r. m <= r /\ r < m + n /\ i r = s))
      ==> (!r.
               m <= r /\ r < m + n
               ==> real_le (real_of_num 0) (f (i r)))
      ==> real_le (psum (p,q) f) (psum (m,n) (\r. f (i r))) [2]
  proof
    let p q m n be num;
    let f be num->real;
    let i be num->num;
    assume !s.
               p <= s /\ s < p + q /\ ~(f s = (real_of_num 0))
               ==> (?r. m <= r /\ r < m + n /\ i r = s) [3];
    assume !r.
               m <= r /\ r < m + n
               ==> real_le (real_of_num 0) (f (i r)) [4];
    (!r. m <= r /\ r < m + n ==> real_le (real_of_num 0) (f (i r)))
    ==> (!s.
    p <= s /\ s < p + 0 /\ ~(f s = (real_of_num 0))
    ==> (?r. m <= r /\ r < m + n /\ i r = s))
    ==> real_le (psum (p,0) f)
    (psum (m,n)
    (\r. if p <= i r /\ i r < p + 0 then f (i r) else (real_of_num 0))) [5]
    proof
      assume !r.
                 m <= r /\ r < m + n
                 ==> real_le (real_of_num 0) (f (i r)) [6];
      assume !s.
                 p <= s /\ s < p + 0 /\ ~(f s = (real_of_num 0))
                 ==> (?r. m <= r /\ r < m + n /\ i r = s) [7];
      real_le (real_of_num 0) (psum (m,n) (\r. (real_of_num 0))) [8]
        by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [SUM_0; REAL_LE_REFL]),7,6;
      real_le (real_of_num 0)
      (psum (m,n)
      (\r.
           if p <= i r /\ i r < p + 0 then f (i r) else (real_of_num 0))) [9]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "~(p <= q /\\ q < p + 0)")]),7,6,8;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [sum]),7,6,9;
    (!s.
    p <= s /\ s < p + 0 /\ ~(f s = (real_of_num 0))
    ==> (?r. m <= r /\ r < m + n /\ i r = s)) /\
    (!r. m <= r /\ r < m + n ==> real_le (real_of_num 0) (f (i r)))
    ==> real_le (psum (p,0) f)
    (psum (m,n)
    (\r. if p <= i r /\ i r < p + 0 then f (i r) else (real_of_num 0))) [10]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),5;
    !q.
    ((!s.
    p <= s /\ s < p + q /\ ~(f s = (real_of_num 0))
    ==> (?r. m <= r /\ r < m + n /\ i r = s)) /\
    (!r. m <= r /\ r < m + n ==> real_le (real_of_num 0) (f (i r)))
    ==> real_le (psum (p,q) f)
    (psum (m,n)
    (\r. if p <= i r /\ i r < p + q then f (i r) else (real_of_num 0))))
    ==> (!s.
       p <= s /\ s < p + SUC q /\ ~(f s = (real_of_num 0))
       ==> (?r. m <= r /\ r < m + n /\ i r = s)) /\
    (!r. m <= r /\ r < m + n ==> real_le (real_of_num 0) (f (i r)))
    ==> real_le (psum (p,SUC q) f)
    (psum (m,n)
    (\r.
       if p <= i r /\ i r < p + SUC q then f (i r) else (real_of_num 0))) [11]
    proof
      let q be num;
      assume (!s.
                  p <= s /\ s < p + q /\ ~(f s = (real_of_num 0))
                  ==> (?r. m <= r /\ r < m + n /\ i r = s)) /\
             (!r.
                  m <= r /\ r < m + n
                  ==> real_le (real_of_num 0) (f (i r)))
             ==> real_le (psum (p,q) f)
                 (psum (m,n)
                 (\r.
                      if p <= i r /\ i r < p + q
                      then f (i r)
                      else (real_of_num 0))) [12];
      (!r. m <= r /\ r < m + n ==> real_le (real_of_num 0) (f (i r)))
      ==> (!s.
               p <= s /\ s < p + SUC q /\ ~(f s = (real_of_num 0))
               ==> (?r. m <= r /\ r < m + n /\ i r = s))
      ==> ((!s.
                p <= s /\ s < p + q /\ ~(f s = (real_of_num 0))
                ==> (?r. m <= r /\ r < m + n /\ i r = s)) /\
           (!r.
                m <= r /\ r < m + n
                ==> real_le (real_of_num 0) (f (i r)))
           ==> real_le (psum (p,q) f)
               (psum (m,n)
               (\r.
                    if p <= i r /\ i r < p + q
                    then f (i r)
                    else (real_of_num 0))))
      ==> real_le (psum (p,SUC q) f)
          (psum (m,n)
          (\r.
               if p <= i r /\ i r < p + SUC q
               then f (i r)
               else (real_of_num 0))) [13]
      proof
        assume !r.
                   m <= r /\ r < m + n
                   ==> real_le (real_of_num 0) (f (i r)) [14];
        assume !s.
                   p <= s /\ s < p + SUC q /\ ~(f s = (real_of_num 0))
                   ==> (?r. m <= r /\ r < m + n /\ i r = s) [15];
        !s.
            ~(f s = (real_of_num 0))
            ==> s < p + q
            ==> p <= s
            ==> (?r. m <= r /\ r < m + n /\ i r = s) [16]
        proof
          let s be num;
          assume ~(f s = (real_of_num 0)) [17];
          assume s < p + q [18];
          assume p <= s [19];
          p <= s /\ s < p + SUC q /\ ~(f s = (real_of_num 0)) [20]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [ARITH_RULE (parse_term "s < p + q ==> s < p + SUC q")]),15,14,19,18,17;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),15,14,19,18,17,20;
        !s.
            p <= s /\ s < p + q /\ ~(f s = (real_of_num 0))
            ==> (?r. m <= r /\ r < m + n /\ i r = s) [21]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT STRIP_TAC),15,14,16;
        (!s.
             p <= s /\ s < p + q /\ ~(f s = (real_of_num 0))
             ==> (?r. m <= r /\ r < m + n /\ i r = s)) /\
        (!r. m <= r /\ r < m + n ==> real_le (real_of_num 0) (f (i r))) [22]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),15,14,21;
        !r.
            m <= r /\ r < n + m
            ==> (\r.
                     if p <= i r /\ i r < p + SUC q
                     then f (i r)
                     else (real_of_num 0))
                r =
                (\n.
                     real_add
                     (if p <= i n /\ i n < p + q
                      then f (i n)
                      else (real_of_num 0))
                     (if i n = p + q then f (i n) else (real_of_num 0)))
                r [23]
        proof
          let r be num;
          r < n + m
          ==> m <= r
          ==> (\r.
                   if p <= i r /\ i r < p + SUC q
                   then f (i r)
                   else (real_of_num 0))
              r =
              (\n.
                   real_add
                   (if p <= i n /\ i n < p + q
                    then f (i n)
                    else (real_of_num 0))
                   (if i n = p + q then f (i n) else (real_of_num 0)))
              r [24]
          proof
            assume r < n + m [25];
            assume m <= r [26];
            i r = p + q
            ==> (if p <= i r /\ i r < p + SUC q
                 then f (i r)
                 else (real_of_num 0)) =
                real_add
                (if p <= i r /\ i r < p + q
                 then f (i r)
                 else (real_of_num 0))
                (if i r = p + q then f (i r) else (real_of_num 0)) [27]
            proof
              assume i r = p + q [28];
              f (p + q) = real_add (real_of_num 0) (f (p + q)) [29]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [REAL_ADD_LID; REAL_ADD_RID]),15,14,26,25,28;
              (if p <= p + q /\ p + q < p + SUC q
               then f (p + q)
               else (real_of_num 0)) =
              real_add
              (if p <= p + q /\ p + q < p + q
               then f (p + q)
               else (real_of_num 0))
              (f (p + q)) [30]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [LE_ADD; LT_REFL; ARITH_RULE (parse_term "p + q < p + SUC q")]),15,14,26,25,28,29;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),15,14,26,25,28,30;
            ~(i r = p + q)
            ==> (if p <= i r /\ i r < p + SUC q
                 then f (i r)
                 else (real_of_num 0)) =
                real_add
                (if p <= i r /\ i r < p + q
                 then f (i r)
                 else (real_of_num 0))
                (if i r = p + q then f (i r) else (real_of_num 0)) [31]
            proof
              assume ~(i r = p + q) [32];
              (if p <= i r /\ i r < p + q
               then f (i r)
               else (real_of_num 0)) =
              real_add
              (if p <= i r /\ i r < p + q
               then f (i r)
               else (real_of_num 0))
              (real_of_num 0) [33]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [REAL_ADD_RID]),15,14,26,25,32;
              (if p <= i r /\ i r < p + SUC q
               then f (i r)
               else (real_of_num 0)) =
              real_add
              (if p <= i r /\ i r < p + q
               then f (i r)
               else (real_of_num 0))
              (real_of_num 0) [34]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [ARITH_RULE (parse_term "r < p + SUC q <=> (r = p + q) \\/ r < p + q")]),15,14,26,25,32,33;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),15,14,26,25,32,34;
            (if p <= i r /\ i r < p + SUC q
             then f (i r)
             else (real_of_num 0)) =
            real_add
            (if p <= i r /\ i r < p + q
             then f (i r)
             else (real_of_num 0))
            (if i r = p + q then f (i r) else (real_of_num 0)) [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(i:num->num) r = p + q")),15,14,26,25,27,31;
          qed
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [])),15,14,26,25,35;
        qed
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC)),15,14,24;
        psum (m,n)
        (\r.
             if p <= i r /\ i r < p + SUC q
             then f (i r)
             else (real_of_num 0)) =
        psum (m,n)
        (\n.
             real_add
             (if p <= i n /\ i n < p + q
              then f (i n)
              else (real_of_num 0))
             (if i n = p + q then f (i n) else (real_of_num 0))) [36]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC SUM_EQ),15,14,23;
        psum (m,n)
        (\r.
             if p <= i r /\ i r < p + SUC q
             then f (i r)
             else (real_of_num 0)) =
        real_add
        (psum (m,n)
        (\r.
             if p <= i r /\ i r < p + q
             then f (i r)
             else (real_of_num 0)))
        (psum (m,n)
        (\r. if i r = p + q then f (i r) else (real_of_num 0))) [37]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM SUM_ADD]),15,14,36;
        f (p + q) = (real_of_num 0)
        ==> (p <= p + q /\
             p + q < p + SUC q /\
             ~(f (p + q) = (real_of_num 0))
             ==> (?r. m <= r /\ r < m + n /\ i r = p + q))
        ==> real_le (f (p + q))
            (psum (m,n)
            (\r. if i r = p + q then f (i r) else (real_of_num 0))) [38]
        proof
          assume f (p + q) = (real_of_num 0) [39];
          real_le (real_of_num 0) (psum (m,n) (\r. (real_of_num 0))) [40]
            by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [SUM_0; REAL_LE_REFL]),14,39;
          !r.
              m <= r /\ r < n + m
              ==> real_le ((\r. (real_of_num 0)) r)
                  ((\r.
                        if i r = p + q
                        then f (i r)
                        else (real_of_num 0))
                  r) [41]
          proof
            let r be num;
            i r = p + q
            ==> m <= r /\ r < n + m
            ==> real_le (real_of_num 0) (f (i r)) [42]
            proof
              assume i r = p + q [43];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [ADD_SYM]),14,39,43;
            ~(i r = p + q)
            ==> m <= r /\ r < n + m
            ==> real_le (real_of_num 0) (real_of_num 0) [44]
            proof
              assume ~(i r = p + q) [45];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [REAL_LE_REFL]),14,39,45;
            m <= r /\ r < n + m
            ==> real_le (real_of_num 0)
                (if i r = p + q then f (i r) else (real_of_num 0)) [46]
              by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),14,39,42,44;
          qed
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [])),14,39,46;
          real_le (psum (m,n) (\r. (real_of_num 0)))
          (psum (m,n)
          (\r. if i r = p + q then f (i r) else (real_of_num 0))) [47]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC SUM_LE),14,39,41;
          real_le (real_of_num 0) (psum (m,n) (\r. (real_of_num 0))) /\
          real_le (psum (m,n) (\r. (real_of_num 0)))
          (psum (m,n)
          (\r. if i r = p + q then f (i r) else (real_of_num 0))) [48]
            by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),14,39,40,47;
          ?y.
              real_le (real_of_num 0) y /\
              real_le y
              (psum (m,n)
              (\r. if i r = p + q then f (i r) else (real_of_num 0))) [49]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "sum(m,n) (\\r. &0)")),14,39,48;
          real_le (real_of_num 0)
          (psum (m,n)
          (\r. if i r = p + q then f (i r) else (real_of_num 0))) [50]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),14,39,49;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),14,39,50;
        ~(f (p + q) = (real_of_num 0))
        ==> (p <= p + q /\
             p + q < p + SUC q /\
             ~(f (p + q) = (real_of_num 0))
             ==> (?r. m <= r /\ r < m + n /\ i r = p + q))
        ==> real_le (f (p + q))
            (psum (m,n)
            (\r. if i r = p + q then f (i r) else (real_of_num 0))) [51]
        proof
          assume ~(f (p + q) = (real_of_num 0)) [52];
          p <= p + q /\ p + q < p + SUC q [53]
            by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),14,52;
          !s.
              i s = p + q
              ==> s < m + n
              ==> m <= s
              ==> real_le (f (p + q))
                  (psum (m,n)
                  (\r.
                       if i r = p + q then f (i r) else (real_of_num 0))) [54]
          proof
            let s be num;
            assume i s = p + q [55];
            assume s < m + n [56];
            assume m <= s [57];
            s < m + n ==> m <= s ==> n = s - m + 1 + (m + n) - (s + 1) [58]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),14,52,55;
            n = s - m + 1 + (m + n) - (s + 1) [59]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC [parse_term "m <= s:num"; parse_term "s < m + n:num"]),14,52,57,56,55,58;
            real_le (real_of_num 0)
            (psum (m,s - m) (\r. (real_of_num 0))) [60]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [SUM_0; REAL_LE_REFL]),14,52,57,56,55;
            !r.
                r < s - m + m
                ==> m <= r
                ==> real_le ((\r. (real_of_num 0)) r)
                    ((\r.
                          if i r = p + q
                          then f (p + q)
                          else (real_of_num 0))
                    r) [61]
            proof
              let r be num;
              assume r < s - m + m [62];
              assume m <= r [63];
              i r = p + q ==> real_le (real_of_num 0) (f (p + q)) [64]
              proof
                assume i r = p + q [65];
                m <= s
                ==> s < m + n
                ==> r < s - m + m
                ==> m <= r
                ==> m <= r /\ r < m + n [66]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ARITH_TAC),14,52,55,65;
                m <= r /\ r < m + n [67] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "m <= r:num";
  parse_term "r < s - m + m:num";
  parse_term "s < m + n:num";
  parse_term "m <= s:num"]),14,52,57,56,55,63,62,65,66;
                real_le (real_of_num 0) (f (i r)) [68]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),14,52,57,56,55,63,62,65,67;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) SUBST1_TAC SYM)),14,52,57,56,55,63,62,65,68;
              ~(i r = p + q)
              ==> real_le (real_of_num 0) (real_of_num 0) [69]
              proof
                assume ~(i r = p + q) [70];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [REAL_LE_REFL]),14,52,57,56,55,63,62,70;
              real_le (real_of_num 0)
              (if i r = p + q then f (p + q) else (real_of_num 0)) [71]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),14,52,57,56,55,63,62,64,69;
            qed
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),14,52,57,56,55,63,62,71;
            !r.
                m <= r /\ r < s - m + m
                ==> real_le ((\r. (real_of_num 0)) r)
                    ((\r.
                          if i r = p + q
                          then f (p + q)
                          else (real_of_num 0))
                    r) [72]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC)),14,52,57,56,55,61;
            real_le (psum (m,s - m) (\r. (real_of_num 0)))
            (psum (m,s - m)
            (\r. if i r = p + q then f (p + q) else (real_of_num 0))) [73]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUM_LE),14,52,57,56,55,72;
            real_le (real_of_num 0)
            (psum (m,s - m) (\r. (real_of_num 0))) /\
            real_le (psum (m,s - m) (\r. (real_of_num 0)))
            (psum (m,s - m)
            (\r. if i r = p + q then f (p + q) else (real_of_num 0))) [74]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),14,52,57,56,55,60,73;
            ?y.
                real_le (real_of_num 0) y /\
                real_le y
                (psum (m,s - m)
                (\r.
                     if i r = p + q then f (p + q) else (real_of_num 0))) [75]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "sum(m,s - m) (\\r. &0)")),14,52,57,56,55,74;
            real_le (real_of_num 0)
            (psum (m,s - m)
            (\r. if i r = p + q then f (p + q) else (real_of_num 0))) [76]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),14,52,57,56,55,75;
            real_le (real_of_num 0)
            (psum (s + 1,(m + n) - (s + 1)) (\r. (real_of_num 0))) [77]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [SUM_0; REAL_LE_REFL]),14,52,57,56,55;
            !r.
                r < (m + n) - (s + 1) + s + 1
                ==> s + 1 <= r
                ==> real_le ((\r. (real_of_num 0)) r)
                    ((\r.
                          if i r = p + q
                          then f (p + q)
                          else (real_of_num 0))
                    r) [78]
            proof
              let r be num;
              assume r < (m + n) - (s + 1) + s + 1 [79];
              assume s + 1 <= r [80];
              i r = p + q ==> real_le (real_of_num 0) (f (p + q)) [81]
              proof
                assume i r = p + q [82];
                m <= s
                ==> s < m + n
                ==> s + 1 <= r
                ==> r < (m + n) - (s + 1) + s + 1
                ==> m <= r /\ r < m + n [83]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ARITH_TAC),14,52,55,82;
                m <= r /\ r < m + n [84] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "r < (m + n) - (s + 1) + s + 1:num";
  parse_term "s + 1 <= r";
  parse_term "s < m + n:num";
  parse_term "m <= s:num"]),14,52,57,56,55,80,79,82,83;
                real_le (real_of_num 0) (f (i r)) [85]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),14,52,57,56,55,80,79,82,84;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) SUBST1_TAC SYM)),14,52,57,56,55,80,79,82,85;
              ~(i r = p + q)
              ==> real_le (real_of_num 0) (real_of_num 0) [86]
              proof
                assume ~(i r = p + q) [87];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [REAL_LE_REFL]),14,52,57,56,55,80,79,87;
              real_le (real_of_num 0)
              (if i r = p + q then f (p + q) else (real_of_num 0)) [88]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),14,52,57,56,55,80,79,81,86;
            qed
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),14,52,57,56,55,80,79,88;
            !r.
                s + 1 <= r /\ r < (m + n) - (s + 1) + s + 1
                ==> real_le ((\r. (real_of_num 0)) r)
                    ((\r.
                          if i r = p + q
                          then f (p + q)
                          else (real_of_num 0))
                    r) [89]
              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC)),14,52,57,56,55,78;
            real_le
            (psum (s + 1,(m + n) - (s + 1)) (\r. (real_of_num 0)))
            (psum (s + 1,(m + n) - (s + 1))
            (\r. if i r = p + q then f (p + q) else (real_of_num 0))) [90]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUM_LE),14,52,57,56,55,89;
            real_le (real_of_num 0)
            (psum (s + 1,(m + n) - (s + 1)) (\r. (real_of_num 0))) /\
            real_le
            (psum (s + 1,(m + n) - (s + 1)) (\r. (real_of_num 0)))
            (psum (s + 1,(m + n) - (s + 1))
            (\r. if i r = p + q then f (p + q) else (real_of_num 0))) [91]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),14,52,57,56,55,77,90;
            ?y.
                real_le (real_of_num 0) y /\
                real_le y
                (psum (s + 1,(m + n) - (s + 1))
                (\r.
                     if i r = p + q then f (p + q) else (real_of_num 0))) [92]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "sum(s + 1,(m + n) - (s + 1)) (\\r. &0)")),14,52,57,56,55,91;
            real_le (real_of_num 0)
            (psum (s + 1,(m + n) - (s + 1))
            (\r. if i r = p + q then f (p + q) else (real_of_num 0))) [93]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),14,52,57,56,55,92;
            real_le (real_of_num 0)
            (psum (m,s - m)
            (\r. if i r = p + q then f (p + q) else (real_of_num 0))) /\
            real_le (real_of_num 0)
            (psum (s + 1,(m + n) - (s + 1))
            (\r. if i r = p + q then f (p + q) else (real_of_num 0))) [94]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),14,52,57,56,55,76,93;
            real_le (f (p + q))
            (real_add
             (psum (m,s - m)
             (\r. if i r = p + q then f (p + q) else (real_of_num 0)))
            (real_add (f (p + q))
            (psum (s + 1,(m + n) - (s + 1))
            (\r. if i r = p + q then f (p + q) else (real_of_num 0))))) [95]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "&0 <= x /\\ &0 <= y ==> a <= x + a + y"))),14,52,57,56,55,94;
            real_le (f (p + q))
            (real_add
             (psum (m,s - m)
             (\r. if i r = p + q then f (i r) else (real_of_num 0)))
            (real_add
             (psum (m + s - m,1)
             (\r. if i r = p + q then f (i r) else (real_of_num 0)))
            (psum ((m + s - m) + 1,(m + n) - (s + 1))
            (\r. if i r = p + q then f (i r) else (real_of_num 0))))) [96]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [SUM_1; ARITH_RULE (parse_term "m <= s ==> (m + (s - m) = s:num)")]),14,52,57,56,55,95;
            real_le (f (p + q))
            (psum (m,s - m + 1 + (m + n) - (s + 1))
            (\r. if i r = p + q then f (i r) else (real_of_num 0))) [97]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM SUM_SPLIT]),14,52,57,56,55,96;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "n = (s - m) + 1 + ((m + n) - (s + 1))") SUBST1_TAC),14,52,57,56,55,59,97;
          (?r. m <= r /\ r < m + n /\ i r = p + q)
          ==> real_le (f (p + q))
              (psum (m,n)
              (\r. if i r = p + q then f (i r) else (real_of_num 0))) [98]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "s:num") STRIP_ASSUME_TAC)),14,52,54;
          (p <= p + q /\ p + q < p + SUC q
           ==> (?r. m <= r /\ r < m + n /\ i r = p + q))
          ==> real_le (f (p + q))
              (psum (m,n)
              (\r. if i r = p + q then f (i r) else (real_of_num 0))) [99]
            by MIZ3_HOL_BRANCHES [""; ""] 2 (ANTS_TAC),14,52,53,98;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),14,52,99;
        (p <= p + q /\
         p + q < p + SUC q /\
         ~(f (p + q) = (real_of_num 0))
         ==> (?r. m <= r /\ r < m + n /\ i r = p + q))
        ==> real_le (f (p + q))
            (psum (m,n)
            (\r. if i r = p + q then f (i r) else (real_of_num 0))) [100]
          by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "f(p + q:num) = &0")),14,38,51;
        (!s.
             p <= s /\ s < p + SUC q /\ ~(f s = (real_of_num 0))
             ==> (?r. m <= r /\ r < m + n /\ i r = s))
        ==> real_le (f (p + q))
            (psum (m,n)
            (\r. if i r = p + q then f (i r) else (real_of_num 0))) [101]
          by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "p + q:num")))),14,100;
        real_le (f (p + q))
        (psum (m,n)
        (\r. if i r = p + q then f (i r) else (real_of_num 0))) [102]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC
  (parse_term
     "!s. p <= s /\\ s < p + SUC q /\\ ~(f s = &0)\n           ==> (?r:num. m <= r /\\ r < m + n /\\ (i r = s))")),15,14,101;
        real_le (psum (p,q) f)
        (psum (m,n)
        (\r.
             if p <= i r /\ i r < p + q
             then f (i r)
             else (real_of_num 0)))
        ==> real_le (real_add (psum (p,q) f) (f (p + q)))
            (real_add
             (psum (m,n)
             (\r.
                  if p <= i r /\ i r < p + q
                  then f (i r)
                  else (real_of_num 0)))
            (psum (m,n)
            (\r. if i r = p + q then f (i r) else (real_of_num 0)))) [103]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "f <= s'' ==> s <= s' ==> s + f <= s' + s''"))),15,14,102;
        real_le (psum (p,q) f)
        (psum (m,n)
        (\r.
             if p <= i r /\ i r < p + q
             then f (i r)
             else (real_of_num 0)))
        ==> real_le (real_add (psum (p,q) f) (f (p + q)))
            (psum (m,n)
            (\r.
                 if p <= i r /\ i r < p + SUC q
                 then f (i r)
                 else (real_of_num 0))) [104] by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "sum(m,n) (\\r. if p <= i r /\\ i r < p + SUC q then f (i r) else &0) =\n    sum(m,n) (\\r. if p <= i r /\\ i r < p + q then f (i r) else &0) +\n    sum(m,n) (\\r. if i r = p + q then f(i r) else &0)")
  SUBST1_TAC),15,14,37,103;
        real_le (psum (p,q) f)
        (psum (m,n)
        (\r.
             if p <= i r /\ i r < p + q
             then f (i r)
             else (real_of_num 0)))
        ==> real_le (psum (p,SUC q) f)
            (psum (m,n)
            (\r.
                 if p <= i r /\ i r < p + SUC q
                 then f (i r)
                 else (real_of_num 0))) [105]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [sum]),15,14,104;
      qed by MIZ3_HOL_BRANCHES [""; ""] 2 (ANTS_TAC),15,14,22,105;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (fun th -> then_ (POP_ASSUM MP_TAC) (STRIP_ASSUME_TAC th))),12,13;
    !q.
    (!s.
    p <= s /\ s < p + q /\ ~(f s = (real_of_num 0))
    ==> (?r. m <= r /\ r < m + n /\ i r = s)) /\
    (!r. m <= r /\ r < m + n ==> real_le (real_of_num 0) (f (i r)))
    ==> real_le (psum (p,q) f)
    (psum (m,n)
    (\r. if p <= i r /\ i r < p + q then f (i r) else (real_of_num 0))) [106]
      by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),10,11;
    (!s.
    p <= s /\ s < p + q /\ ~(f s = (real_of_num 0))
    ==> (?r. m <= r /\ r < m + n /\ i r = s)) /\
    (!r. m <= r /\ r < m + n ==> real_le (real_of_num 0) (f (i r)))
    ==> real_le (psum (p,q) f)
    (psum (m,n)
    (\r. if p <= i r /\ i r < p + q then f (i r) else (real_of_num 0))) [107]
      by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "q:num"), (parse_term "q:num"))),106;
    real_le (psum (p,q) f)
    (psum (m,n)
    (\r. if p <= i r /\ i r < p + q then f (i r) else (real_of_num 0))) [108]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),4,3,107;
    !r.
    m <= r /\ r < n + m
    ==> real_le
    ((\r. if p <= i r /\ i r < p + q then f (i r) else (real_of_num 0))
    r)
    ((\r. f (i r)) r) [109]
    proof
      let r be num;
      r < n + m
      ==> m <= r
      ==> real_le
          ((\r.
                if p <= i r /\ i r < p + q
                then f (i r)
                else (real_of_num 0))
          r)
          ((\r. f (i r)) r) [110]
      proof
        assume r < n + m [111];
        assume m <= r [112];
        p <= i r /\ i r < p + q ==> real_le (f (i r)) (f (i r)) [113]
        proof
          assume p <= i r /\ i r < p + q [114];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_LE_REFL; ADD_AC]),4,3,112,111,114;
        ~(p <= i r /\ i r < p + q)
        ==> real_le (real_of_num 0) (f (i r)) [115]
        proof
          assume ~(p <= i r /\ i r < p + q) [116];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_LE_REFL; ADD_AC]),4,3,112,111,116;
        real_le
        (if p <= i r /\ i r < p + q then f (i r) else (real_of_num 0))
        (f (i r)) [117]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (COND_CASES_TAC),4,3,112,111,113,115;
      qed
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [])),4,3,112,111,117;
    qed
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC)),4,3,110;
    real_le
    (psum (m,n)
    (\r. if p <= i r /\ i r < p + q then f (i r) else (real_of_num 0)))
    (psum (m,n) (\r. f (i r))) [118]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC SUM_LE),4,3,109;
    real_le (psum (p,q) f)
    (psum (m,n)
    (\r. if p <= i r /\ i r < p + q then f (i r) else (real_of_num 0))) /\
    real_le
    (psum (m,n)
    (\r. if p <= i r /\ i r < p + q then f (i r) else (real_of_num 0)))
    (psum (m,n) (\r. f (i r))) [119]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,108,118;
    ?y. real_le (psum (p,q) f) y /\ real_le y (psum (m,n) (\r. f (i r))) [120]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC
  (parse_term
     "sum(m,n) (\\r. if p:num <= i(r) /\\ i(r) < p + q\n                            then f(i(r)) else &0)")),4,3,119;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),4,3,120;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Apply this to show that one of the residuals is bounded by the other.     *)
(* ------------------------------------------------------------------------- *)

let PSI_RESIDUES_COMPARE_2 = Miz3_inline.prove
 (`sum(2,n) (\d. if ?p k. 1 <= k /\ prime p /\ (d = p EXP (2 * k + 1))
                 then ln(&(aprimedivisor d)) else &0)
   <= sum(2,n) (\d. if ?p k. 1 <= k /\ prime p /\ (d = p EXP (2 * k))
                    then ln(&(aprimedivisor d)) else &0)`,
  ("@binding:100/bertrand.ml:1692:4:PSI_RESIDUES_COMPARE_2:0", {miz|parameter n be num;
real_le
(psum (2,n)
(\d.
     if ?p k. 1 <= k /\ prime p /\ d = p EXP (2 * k + 1)
     then ln (real_of_num (aprimedivisor d))
     else (real_of_num 0)))
(psum (2,n)
(\d.
     if ?p k. 1 <= k /\ prime p /\ d = p EXP (2 * k)
     then ln (real_of_num (aprimedivisor d))
     else (real_of_num 0))) [1]
proof
  !r.
      2 <= r /\ r < 2 + n
      ==> real_le (real_of_num 0)
          (if ?p k.
                  1 <= k /\
                  prime p /\
                  (if ?p k. 1 <= k /\ prime p /\ r = p EXP k
                   then r * aprimedivisor r
                   else r) =
                  p EXP (2 * k + 1)
           then ln
                (real_of_num (aprimedivisor
                              (if ?p k.
                                      1 <= k /\ prime p /\ r = p EXP k
                               then r * aprimedivisor r
                               else r)))
           else (real_of_num 0)) [2]
  proof
    let r be num;
    r < 2 + n
    ==> 2 <= r
    ==> real_le (real_of_num 0)
    (if ?p k.
      1 <= k /\
      prime p /\
      (if ?p k. 1 <= k /\ prime p /\ r = p EXP k
       then r * aprimedivisor r
       else r) =
      p EXP (2 * k + 1)
     then ln
    (real_of_num (aprimedivisor
                  (if ?p k. 1 <= k /\ prime p /\ r = p EXP k
                   then r * aprimedivisor r
                   else r)))
     else (real_of_num 0)) [3]
    proof
      assume r < 2 + n [4];
      assume 2 <= r [5];
      (?p k. 1 <= k /\ prime p /\ r = p EXP k)
      ==> real_le (real_of_num 0)
          (if ?p k.
                  1 <= k /\
                  prime p /\
                  (if ?p k. 1 <= k /\ prime p /\ r = p EXP k
                   then r * aprimedivisor r
                   else r) =
                  p EXP (2 * k + 1)
           then ln
                (real_of_num (aprimedivisor
                              (if ?p k.
                                      1 <= k /\ prime p /\ r = p EXP k
                               then r * aprimedivisor r
                               else r)))
           else (real_of_num 0)) [6]
      proof
        assume ?p k. 1 <= k /\ prime p /\ r = p EXP k [7];
        !p.
            (?k. 1 <= k /\ prime p /\ r = p EXP k)
            ==> real_le (real_of_num 0)
                (if ?p k.
                        1 <= k /\
                        prime p /\
                        r * aprimedivisor r = p EXP (2 * k + 1)
                 then ln
                      (real_of_num (aprimedivisor (r * aprimedivisor r)))
                 else (real_of_num 0)) [8]
        proof
          let p be num;
          !k.
              1 <= k /\ prime p /\ r = p EXP k
              ==> real_le (real_of_num 0)
                  (if ?p k.
                          1 <= k /\
                          prime p /\
                          r * aprimedivisor r = p EXP (2 * k + 1)
                   then ln
                        (real_of_num (aprimedivisor
                                      (r * aprimedivisor r)))
                   else (real_of_num 0)) [9]
          proof
            let k be num;
            prime p
            ==> 1 <= k
            ==> r = p EXP k
            ==> real_le (real_of_num 0)
                (if ?p k.
                        1 <= k /\
                        prime p /\
                        r * aprimedivisor r = p EXP (2 * k + 1)
                 then ln
                      (real_of_num (aprimedivisor (r * aprimedivisor r)))
                 else (real_of_num 0)) [10]
            proof
              assume prime p [11];
              assume 1 <= k [12];
              prime p
              ==> 1 <= k
              ==> p EXP k < 2 + n
              ==> 2 <= p EXP k
              ==> real_le (real_of_num 0)
                  (if ?p' k'.
                          1 <= k' /\
                          prime p' /\
                          p EXP k * aprimedivisor (p EXP k) =
                          p' EXP (2 * k' + 1)
                   then ln
                        (real_of_num (aprimedivisor
                                      (p EXP k *
                                       aprimedivisor (p EXP k))))
                   else (real_of_num 0)) [13]
              proof
                assume prime p [14];
                assume 1 <= k [15];
                assume p EXP k < 2 + n [16];
                assume 2 <= p EXP k [17];
                (?p' k'.
                     1 <= k' /\
                     prime p' /\
                     p EXP k * p = p' EXP (2 * k' + 1))
                ==> real_le (real_of_num 0)
                    (ln (real_of_num (aprimedivisor (p EXP k * p)))) [18]
                proof
                  assume ?p' k'.
                             1 <= k' /\
                             prime p' /\
                             p EXP k * p = p' EXP (2 * k' + 1) [19];
                  p EXP k * p = p EXP (k + 1) [20]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [EXP_ADD; EXP_1; MULT_AC]),17,16,15,14,19;
                  real_le (real_of_num 0) (ln (real_of_num p)) [21] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC
  [LN_POS;
  REAL_OF_NUM_LE;
  PRIME_GE_2;
  REAL_LE_REFL;
  ARITH_RULE (parse_term "2 <= n ==> 1 <= n")]),17,16,15,14,19;
                  real_le (real_of_num 0)
                  (ln (real_of_num (aprimedivisor (p EXP (k + 1))))) [22]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [APRIMEDIVISOR_PRIMEPOW; ARITH_RULE (parse_term "1 <= k + 1")]),17,16,15,14,19,21;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "p EXP k * p = p EXP (k + 1)") SUBST1_TAC),17,16,15,14,19,20,22;
                ~(?p' k'.
                      1 <= k' /\
                      prime p' /\
                      p EXP k * p = p' EXP (2 * k' + 1))
                ==> real_le (real_of_num 0) (real_of_num 0) [23]
                proof
                  assume ~(?p' k'.
                               1 <= k' /\
                               prime p' /\
                               p EXP k * p = p' EXP (2 * k' + 1)) [24];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [REAL_LE_REFL]),17,16,15,14,24;
                real_le (real_of_num 0)
                (if ?p' k'.
                        1 <= k' /\
                        prime p' /\
                        p EXP k * p = p' EXP (2 * k' + 1)
                 then ln (real_of_num (aprimedivisor (p EXP k * p)))
                 else (real_of_num 0)) [25]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (COND_CASES_TAC),17,16,15,14,18,23;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [APRIMEDIVISOR_PRIMEPOW]),17,16,15,14,25;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),5,4,12,11,13;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),5,4,10;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "k:num") MP_TAC)),5,4,9;
        real_le (real_of_num 0)
        (if ?p k.
                1 <= k /\
                prime p /\
                r * aprimedivisor r = p EXP (2 * k + 1)
         then ln (real_of_num (aprimedivisor (r * aprimedivisor r)))
         else (real_of_num 0)) [26]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM (X_CHOOSE_THEN (parse_term "p:num") MP_TAC)),5,4,7,8;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,7,26;
      ~(?p k. 1 <= k /\ prime p /\ r = p EXP k)
      ==> real_le (real_of_num 0)
          (if ?p k.
                  1 <= k /\
                  prime p /\
                  (if ?p k. 1 <= k /\ prime p /\ r = p EXP k
                   then r * aprimedivisor r
                   else r) =
                  p EXP (2 * k + 1)
           then ln
                (real_of_num (aprimedivisor
                              (if ?p k.
                                      1 <= k /\ prime p /\ r = p EXP k
                               then r * aprimedivisor r
                               else r)))
           else (real_of_num 0)) [27]
      proof
        assume ~(?p k. 1 <= k /\ prime p /\ r = p EXP k) [28];
        (?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k + 1))
        ==> real_le (real_of_num 0)
            (ln (real_of_num (aprimedivisor r))) [29]
        proof
          assume ?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k + 1) [30];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [ARITH_RULE (parse_term "1 <= k ==> 1 <= 2 * k + 1")]),5,4,28,30;
        ~(?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k + 1))
        ==> real_le (real_of_num 0) (real_of_num 0) [31]
        proof
          assume ~(?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k + 1)) [32];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [REAL_LE_REFL]),5,4,28,32;
        real_le (real_of_num 0)
        (if ?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k + 1)
         then ln (real_of_num (aprimedivisor r))
         else (real_of_num 0)) [33]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),5,4,28,29,31;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,28,33;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "?p k. 1 <= k /\\ prime p /\\ (r = p EXP k)")),5,4,6,27;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  !s.
      2 <= s /\
      s < 2 + n /\
      ~((if ?p k. 1 <= k /\ prime p /\ s = p EXP (2 * k + 1)
         then ln (real_of_num (aprimedivisor s))
         else (real_of_num 0)) =
        (real_of_num 0))
      ==> (?r.
               2 <= r /\
               r < 2 + n /\
               (if ?p k. 1 <= k /\ prime p /\ r = p EXP k
                then r * aprimedivisor r
                else r) =
               s) [34]
  proof
    let s be num;
    (?p k. 1 <= k /\ prime p /\ s = p EXP (2 * k + 1))
    ==> 2 <= s /\
    s < 2 + n /\
    ~((if ?p k. 1 <= k /\ prime p /\ s = p EXP (2 * k + 1)
     then ln (real_of_num (aprimedivisor s))
     else (real_of_num 0)) =
    (real_of_num 0))
    ==> (?r.
    2 <= r /\
    r < 2 + n /\
    (if ?p k. 1 <= k /\ prime p /\ r = p EXP k
     then r * aprimedivisor r
     else r) =
    s) [35]
    proof
      assume ?p k. 1 <= k /\ prime p /\ s = p EXP (2 * k + 1) [36];
      ~(ln (real_of_num (aprimedivisor s)) = (real_of_num 0))
      ==> s < 2 + n
      ==> 2 <= s
      ==> (?r.
               2 <= r /\
               r < 2 + n /\
               (if ?p k. 1 <= k /\ prime p /\ r = p EXP k
                then r * aprimedivisor r
                else r) =
               s) [37]
      proof
        assume ~(ln (real_of_num (aprimedivisor s)) = (real_of_num 0)) [38];
        assume s < 2 + n [39];
        assume 2 <= s [40];
        !p.
            (?k. 1 <= k /\ prime p /\ s = p EXP (2 * k + 1))
            ==> (?r.
                     2 <= r /\
                     r < 2 + n /\
                     (if ?p k. 1 <= k /\ prime p /\ r = p EXP k
                      then r * aprimedivisor r
                      else r) =
                     s) [41]
        proof
          let p be num;
          !k.
              1 <= k /\ prime p /\ s = p EXP (2 * k + 1)
              ==> (?r.
                       2 <= r /\
                       r < 2 + n /\
                       (if ?p k. 1 <= k /\ prime p /\ r = p EXP k
                        then r * aprimedivisor r
                        else r) =
                       s) [42]
          proof
            let k be num;
            prime p
            ==> 1 <= k
            ==> s = p EXP (2 * k + 1)
            ==> (?r.
                     2 <= r /\
                     r < 2 + n /\
                     (if ?p k. 1 <= k /\ prime p /\ r = p EXP k
                      then r * aprimedivisor r
                      else r) =
                     s) [43]
            proof
              assume prime p [44];
              assume 1 <= k [45];
              prime p
              ==> 1 <= k
              ==> ~(ln
                    (real_of_num (aprimedivisor (p EXP (2 * k + 1)))) =
                    (real_of_num 0))
              ==> p EXP (2 * k + 1) < 2 + n
              ==> 2 <= p EXP (2 * k + 1)
              ==> (?r.
                       2 <= r /\
                       r < 2 + n /\
                       (if ?p k. 1 <= k /\ prime p /\ r = p EXP k
                        then r * aprimedivisor r
                        else r) =
                       p EXP (2 * k + 1)) [46]
              proof
                assume prime p [47];
                assume 1 <= k [48];
                assume ~(ln
                         (real_of_num (aprimedivisor
                                       (p EXP (2 * k + 1)))) =
                         (real_of_num 0)) [49];
                assume p EXP (2 * k + 1) < 2 + n [50];
                assume 2 <= p EXP (2 * k + 1) [51];
                (?p' k'.
                     1 <= k' /\ prime p' /\ p EXP (2 * k) = p' EXP k')
                ==> 2 <= p EXP (2 * k) /\
                    p EXP (2 * k) < 2 + n /\
                    p EXP (2 * k) * aprimedivisor (p EXP (2 * k)) =
                    p EXP (2 * k + 1) [52]
                proof
                  assume ?p' k'.
                             1 <= k' /\
                             prime p' /\
                             p EXP (2 * k) = p' EXP k' [53];
                  ~(p = 0 /\ ~(2 * k = 0)) /\ ~(p = 1 \/ 2 * k = 0) [54]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [PRIME_1; PRIME_0; ARITH_RULE (parse_term "1 <= k ==> ~(2 * k = 0)")]),51,50,49,48,47,53;
                  2 <= p EXP (2 * k) [55] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [ARITH_RULE (parse_term "2 <= n <=> ~(n = 0) /\\ ~(n = 1)");
  EXP_EQ_0;
  EXP_EQ_1]),51,50,49,48,47,53,54;
                  p = 0 ==> 2 * k = 0 ==> 2 * k + 1 = 0 [56]
                  proof
                    assume p = 0 [57];
                    1 <= k ==> 2 * k = 0 ==> 2 * k + 1 = 0 [58]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ARITH_TAC),51,50,49,47,53,57;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "1 <= k")),51,50,49,48,47,53,57,58;
                  ~(p = 0) ==> p = 1 \/ 2 * k <= 2 * k + 1 [59]
                  proof
                    assume ~(p = 0) [60];
                    1 <= k ==> p = 1 \/ 2 * k <= 2 * k + 1 [61]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ARITH_TAC),51,50,49,47,53,60;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "1 <= k")),51,50,49,48,47,53,60,61;
                  if p = 0
                   then 2 * k = 0 ==> 2 * k + 1 = 0
                   else p = 1 \/ 2 * k <= 2 * k + 1 [62]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),51,50,49,48,47,53,56,59;
                  p EXP (2 * k) <= p EXP (2 * k + 1) /\
                  p EXP (2 * k + 1) < 2 + n [63]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LE_EXP]),51,50,49,48,47,53,62;
                  ?n'. p EXP (2 * k) <= n' /\ n' < 2 + n [64]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p EXP (2 * k + 1)")),51,50,49,48,47,53,63;
                  p EXP (2 * k) < 2 + n [65]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LET_TRANS),51,50,49,48,47,53,64;
                  2 <= p EXP (2 * k) /\ p EXP (2 * k) < 2 + n [66]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),51,50,49,48,47,53,55,65;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [APRIMEDIVISOR_PRIMEPOW;
  EXP_ADD;
  EXP_1;
  ARITH_RULE (parse_term "1 <= k ==> 1 <= 2 * k")]),51,50,49,48,47,53,66;
                ~(?p' k'.
                      1 <= k' /\ prime p' /\ p EXP (2 * k) = p' EXP k')
                ==> 2 <= p EXP (2 * k) /\
                    p EXP (2 * k) < 2 + n /\
                    p EXP (2 * k) = p EXP (2 * k + 1) [67]
                proof
                  assume ~(?p' k'.
                               1 <= k' /\
                               prime p' /\
                               p EXP (2 * k) = p' EXP k') [68];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ARITH_RULE (parse_term "1 <= k ==> 1 <= 2 * k")]),51,50,49,48,47,68;
                2 <= p EXP (2 * k) /\
                p EXP (2 * k) < 2 + n /\
                (if ?p' k'.
                        1 <= k' /\
                        prime p' /\
                        p EXP (2 * k) = p' EXP k'
                 then p EXP (2 * k) * aprimedivisor (p EXP (2 * k))
                 else p EXP (2 * k)) =
                p EXP (2 * k + 1) [69]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (COND_CASES_TAC),51,50,49,48,47,52,67;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p EXP (2 * k)")),51,50,49,48,47,69;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),40,39,38,45,44,46;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),40,39,38,43;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "k:num") MP_TAC)),40,39,38,42;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM (X_CHOOSE_THEN (parse_term "p:num") MP_TAC)),36,40,39,38,41;
      2 <= s /\
      s < 2 + n /\
      ~(ln (real_of_num (aprimedivisor s)) = (real_of_num 0))
      ==> (?r.
               2 <= r /\
               r < 2 + n /\
               (if ?p k. 1 <= k /\ prime p /\ r = p EXP k
                then r * aprimedivisor r
                else r) =
               s) [70] by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),36,37;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),36,70;
    ~(?p k. 1 <= k /\ prime p /\ s = p EXP (2 * k + 1))
    ==> 2 <= s /\
    s < 2 + n /\
    ~((if ?p k. 1 <= k /\ prime p /\ s = p EXP (2 * k + 1)
     then ln (real_of_num (aprimedivisor s))
     else (real_of_num 0)) =
    (real_of_num 0))
    ==> (?r.
    2 <= r /\
    r < 2 + n /\
    (if ?p k. 1 <= k /\ prime p /\ r = p EXP k
     then r * aprimedivisor r
     else r) =
    s) [71]
    proof
      assume ~(?p k. 1 <= k /\ prime p /\ s = p EXP (2 * k + 1)) [72];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),72;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC
  (parse_term "?p k. 1 <= k /\\ prime p /\\ (s = p EXP (2 * k + 1))")),35,71;
  (!r.
       2 <= r /\ r < 2 + n
       ==> real_le (real_of_num 0)
           (if ?p k.
                   1 <= k /\
                   prime p /\
                   (if ?p k. 1 <= k /\ prime p /\ r = p EXP k
                    then r * aprimedivisor r
                    else r) =
                   p EXP (2 * k + 1)
            then ln
                 (real_of_num (aprimedivisor
                               (if ?p k.
                                       1 <= k /\ prime p /\ r = p EXP k
                                then r * aprimedivisor r
                                else r)))
            else (real_of_num 0))) /\
  (!s.
       2 <= s /\
       s < 2 + n /\
       ~((if ?p k. 1 <= k /\ prime p /\ s = p EXP (2 * k + 1)
          then ln (real_of_num (aprimedivisor s))
          else (real_of_num 0)) =
         (real_of_num 0))
       ==> (?r.
                2 <= r /\
                r < 2 + n /\
                (if ?p k. 1 <= k /\ prime p /\ r = p EXP k
                 then r * aprimedivisor r
                 else r) =
                s)) [73] by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,34;
  !r.
      2 <= r /\ r < n + 2
      ==> real_le
          ((\r.
                if ?p k.
                       1 <= k /\
                       prime p /\
                       (if ?p k. 1 <= k /\ prime p /\ r = p EXP k
                        then r * aprimedivisor r
                        else r) =
                       p EXP (2 * k + 1)
                then ln
                     (real_of_num (aprimedivisor
                                   (if ?p k.
                                           1 <= k /\
                                           prime p /\
                                           r = p EXP k
                                    then r * aprimedivisor r
                                    else r)))
                else (real_of_num 0))
          r)
          ((\d.
                if ?p k. 1 <= k /\ prime p /\ d = p EXP (2 * k)
                then ln (real_of_num (aprimedivisor d))
                else (real_of_num 0))
          r) [74]
  proof
    let r be num;
    r < n + 2
    ==> 2 <= r
    ==> real_le
    ((\r.
    if ?p k.
           1 <= k /\
           prime p /\
           (if ?p k. 1 <= k /\ prime p /\ r = p EXP k
            then r * aprimedivisor r
            else r) =
           p EXP (2 * k + 1)
     then ln
         (real_of_num (aprimedivisor
                       (if ?p k. 1 <= k /\ prime p /\ r = p EXP k
                        then r * aprimedivisor r
                        else r)))
     else (real_of_num 0))
    r)
    ((\d.
    if ?p k. 1 <= k /\ prime p /\ d = p EXP (2 * k)
     then ln (real_of_num (aprimedivisor d))
     else (real_of_num 0))
    r) [75]
    proof
      assume r < n + 2 [76];
      assume 2 <= r [77];
      (?p k. 1 <= k /\ prime p /\ r = p EXP k)
      ==> real_le
          (if ?p k.
                  1 <= k /\
                  prime p /\
                  (if ?p k. 1 <= k /\ prime p /\ r = p EXP k
                   then r * aprimedivisor r
                   else r) =
                  p EXP (2 * k + 1)
           then ln
                (real_of_num (aprimedivisor
                              (if ?p k.
                                      1 <= k /\ prime p /\ r = p EXP k
                               then r * aprimedivisor r
                               else r)))
           else (real_of_num 0))
          (if ?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k)
           then ln (real_of_num (aprimedivisor r))
           else (real_of_num 0)) [78]
      proof
        assume ?p k. 1 <= k /\ prime p /\ r = p EXP k [79];
        (?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k))
        ==> real_le
            (if ?p k.
                    1 <= k /\
                    prime p /\
                    r * aprimedivisor r = p EXP (2 * k + 1)
             then ln
                  (real_of_num (aprimedivisor (r * aprimedivisor r)))
             else (real_of_num 0))
            (if ?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k)
             then ln (real_of_num (aprimedivisor r))
             else (real_of_num 0)) [80]
        proof
          assume ?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k) [81];
          !p.
              (?k. 1 <= k /\ prime p /\ r = p EXP (2 * k))
              ==> real_le
                  (if ?p k.
                          1 <= k /\
                          prime p /\
                          r * aprimedivisor r = p EXP (2 * k + 1)
                   then ln
                        (real_of_num (aprimedivisor
                                      (r * aprimedivisor r)))
                   else (real_of_num 0))
                  (ln (real_of_num (aprimedivisor r))) [82]
          proof
            let p be num;
            !k.
                1 <= k /\ prime p /\ r = p EXP (2 * k)
                ==> real_le
                    (if ?p k.
                            1 <= k /\
                            prime p /\
                            r * aprimedivisor r = p EXP (2 * k + 1)
                     then ln
                          (real_of_num (aprimedivisor
                                        (r * aprimedivisor r)))
                     else (real_of_num 0))
                    (ln (real_of_num (aprimedivisor r))) [83]
            proof
              let k be num;
              prime p
              ==> 1 <= k
              ==> r = p EXP (2 * k)
              ==> real_le
                  (if ?p k.
                          1 <= k /\
                          prime p /\
                          r * aprimedivisor r = p EXP (2 * k + 1)
                   then ln
                        (real_of_num (aprimedivisor
                                      (r * aprimedivisor r)))
                   else (real_of_num 0))
                  (ln (real_of_num (aprimedivisor r))) [84]
              proof
                assume prime p [85];
                assume 1 <= k [86];
                prime p
                ==> 1 <= k
                ==> p EXP (2 * k) < n + 2
                ==> 2 <= p EXP (2 * k)
                ==> real_le
                    (if ?p' k'.
                            1 <= k' /\
                            prime p' /\
                            p EXP (2 * k) *
                            aprimedivisor (p EXP (2 * k)) =
                            p' EXP (2 * k' + 1)
                     then ln
                          (real_of_num (aprimedivisor
                                        (p EXP (2 * k) *
                                         aprimedivisor (p EXP (2 * k)))))
                     else (real_of_num 0))
                    (ln (real_of_num (aprimedivisor (p EXP (2 * k))))) [87]
                proof
                  assume prime p [88];
                  assume 1 <= k [89];
                  assume p EXP (2 * k) < n + 2 [90];
                  assume 2 <= p EXP (2 * k) [91];
                  p EXP (2 * k) * p = p EXP (2 * k + 1) [92]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [EXP_ADD; EXP_1; MULT_AC]),91,90,89,88;
                  (?p' k'.
                       1 <= k' /\
                       prime p' /\
                       p EXP (2 * k + 1) = p' EXP (2 * k' + 1))
                  ==> real_le
                      (ln
                      (real_of_num (aprimedivisor (p EXP (2 * k + 1)))))
                      (ln (real_of_num p)) [93]
                  proof
                    assume ?p' k'.
                               1 <= k' /\
                               prime p' /\
                               p EXP (2 * k + 1) = p' EXP (2 * k' + 1) [94];
                  qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC
  [APRIMEDIVISOR_PRIMEPOW;
  REAL_LE_REFL;
  ARITH_RULE (parse_term "1 <= k ==> 1 <= 2 * k + 1")]),91,90,89,88,94;
                  ~(?p' k'.
                        1 <= k' /\
                        prime p' /\
                        p EXP (2 * k + 1) = p' EXP (2 * k' + 1))
                  ==> real_le (real_of_num 0) (ln (real_of_num p)) [95]
                  proof
                    assume ~(?p' k'.
                                 1 <= k' /\
                                 prime p' /\
                                 p EXP (2 * k + 1) =
                                 p' EXP (2 * k' + 1)) [96];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),91,90,89,88,96;
                  real_le
                  (if ?p' k'.
                          1 <= k' /\
                          prime p' /\
                          p EXP (2 * k + 1) = p' EXP (2 * k' + 1)
                   then ln
                        (real_of_num (aprimedivisor (p EXP (2 * k + 1))))
                   else (real_of_num 0))
                  (ln (real_of_num p)) [97]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (COND_CASES_TAC),91,90,89,88,93,95;
                  real_le
                  (if ?p' k'.
                          1 <= k' /\
                          prime p' /\
                          p EXP (2 * k) * p = p' EXP (2 * k' + 1)
                   then ln
                        (real_of_num (aprimedivisor (p EXP (2 * k) * p)))
                   else (real_of_num 0))
                  (ln (real_of_num p)) [98]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "p EXP (2 * k) * p = p EXP (2 * k + 1)") SUBST1_TAC),91,90,89,88,92,97;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [APRIMEDIVISOR_PRIMEPOW; ARITH_RULE (parse_term "1 <= k ==> 1 <= 2 * k")]),91,90,89,88,98;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),77,76,86,85,87;
            qed
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),77,76,84;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "k:num") MP_TAC)),77,76,83;
          real_le
          (if ?p k.
                  1 <= k /\
                  prime p /\
                  r * aprimedivisor r = p EXP (2 * k + 1)
           then ln (real_of_num (aprimedivisor (r * aprimedivisor r)))
           else (real_of_num 0))
          (ln (real_of_num (aprimedivisor r))) [99]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM (X_CHOOSE_THEN (parse_term "p:num") MP_TAC)),77,76,81,82;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),77,76,81,99;
        ~(?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k))
        ==> real_le
            (if ?p k.
                    1 <= k /\
                    prime p /\
                    r * aprimedivisor r = p EXP (2 * k + 1)
             then ln
                  (real_of_num (aprimedivisor (r * aprimedivisor r)))
             else (real_of_num 0))
            (if ?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k)
             then ln (real_of_num (aprimedivisor r))
             else (real_of_num 0)) [100]
        proof
          assume ~(?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k)) [101];
          (?p k.
               1 <= k /\
               prime p /\
               r * aprimedivisor r = p EXP (2 * k + 1))
          ==> real_le
              (ln (real_of_num (aprimedivisor (r * aprimedivisor r))))
              (real_of_num 0) [102]
          proof
            assume ?p k.
                       1 <= k /\
                       prime p /\
                       r * aprimedivisor r = p EXP (2 * k + 1) [103];
            !p.
                (?k.
                     1 <= k /\
                     prime p /\
                     r * aprimedivisor r = p EXP (2 * k + 1))
                ==> real_le
                    (ln
                    (real_of_num (aprimedivisor (r * aprimedivisor r))))
                    (real_of_num 0) [104]
            proof
              let p be num;
              !k.
                  1 <= k /\
                  prime p /\
                  r * aprimedivisor r = p EXP (2 * k + 1)
                  ==> real_le
                      (ln
                      (real_of_num (aprimedivisor (r * aprimedivisor r))))
                      (real_of_num 0) [105]
              proof
                let k be num;
                r * aprimedivisor r = p EXP (2 * k + 1)
                ==> prime p
                ==> 1 <= k
                ==> (?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k)) [106]
                proof
                  assume r * aprimedivisor r = p EXP (2 * k + 1) [107];
                  assume prime p [108];
                  assume 1 <= k [109];
                  !q.
                      aprimedivisor r = q
                      ==> r * q = p EXP (2 * k + 1)
                      ==> prime q /\ num_divides q r
                      ==> r = p EXP (2 * k) [110]
                  proof
                    let q be num;
                    assume aprimedivisor r = q [111];
                    assume r * q = p EXP (2 * k + 1) [112];
                    num_divides q r ==> prime q ==> r = p EXP (2 * k) [113]
                    proof
                      assume num_divides q r [114];
                      assume prime q [115];
                      prime q /\ num_divides q (p EXP (2 * k + 1)) [116]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [divides; MULT_SYM]),77,76,109,108,112,111,115,114;
                      ?n. prime q /\ num_divides q (p EXP n) [117]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "2 * k + 1")),77,76,109,108,112,111,115,114,116;
                      num_divides q p [118]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC PRIME_DIVEXP),77,76,109,108,112,111,115,114,117;
                      num_divides q p ==> r = p EXP (2 * k) [119]
                      proof
                        assume num_divides q p [120];
                        q = p [121]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [prime]),77,76,109,108,112,111,115,114,120;
                        num_divides p p
                        ==> num_divides p r
                        ==> prime p
                        ==> aprimedivisor r = p
                        ==> r * p = p EXP (2 * k + 1)
                        ==> r = p EXP (2 * k) [122]
                        proof
                          assume num_divides p p [123];
                          assume num_divides p r [124];
                          assume prime p [125];
                          assume aprimedivisor r = p [126];
                          assume r * p = p EXP (2 * k + 1) [127];
                          r = p EXP (2 * k) \/ p = 0
                          ==> r = p EXP (2 * k) [128]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_0]),77,76,109,125,126,125,124,123;
                          r * p = p EXP (2 * k + 1)
                          ==> r = p EXP (2 * k) [129]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXP_ADD; EXP_1; EQ_MULT_RCANCEL]),77,76,109,125,126,125,124,123,128;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "r * p = p EXP (2 * k + 1)")),77,76,109,125,127,126,125,124,123,129;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "q = p:num") SUBST_ALL_TAC),77,76,109,108,112,111,115,114,120,121,122;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "q divides p") ASSUME_TAC),77,76,109,108,112,111,115,114,118,119;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),77,76,109,108,112,111,113;
                  prime (aprimedivisor r) /\
                  num_divides (aprimedivisor r) r
                  ==> r = p EXP (2 * k) [130]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "q = aprimedivisor r")),77,76,109,108,107,110;
                  (~(r = 1)
                   ==> prime (aprimedivisor r) /\
                       num_divides (aprimedivisor r) r)
                  ==> r = p EXP (2 * k) [131]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "2 <= n ==> ~(n = 1)")]),77,76,109,108,107,130;
                  r = p EXP (2 * k) [132]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "r:num") APRIMEDIVISOR)),77,76,109,108,107,131;
                  1 <= k /\ prime p /\ r = p EXP (2 * k) [133]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),77,76,109,108,107,132;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "p:num"; parse_term "k:num"]),77,76,109,108,107,133;
                1 <= k /\
                prime p /\
                r * aprimedivisor r = p EXP (2 * k + 1)
                ==> (?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k)) [134]
                  by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),77,76,106;
                ~(?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k))
                ==> 1 <= k /\
                    prime p /\
                    r * aprimedivisor r = p EXP (2 * k + 1)
                ==> real_le
                    (ln
                    (real_of_num (aprimedivisor (r * aprimedivisor r))))
                    (real_of_num 0) [135]
                  by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "(b ==> a) ==> ~a ==> b ==> c"))),77,76,134;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) ((o) UNDISCH_TAC (check is_neg)) concl)),77,76,101,135;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "k:num") MP_TAC)),77,76,101,105;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM (X_CHOOSE_THEN (parse_term "p:num") MP_TAC)),77,76,101,103,104;
          ~(?p k.
                1 <= k /\
                prime p /\
                r * aprimedivisor r = p EXP (2 * k + 1))
          ==> real_le (real_of_num 0) (real_of_num 0) [136]
          proof
            assume ~(?p k.
                         1 <= k /\
                         prime p /\
                         r * aprimedivisor r = p EXP (2 * k + 1)) [137];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [REAL_LE_REFL]),77,76,101,137;
          real_le
          (if ?p k.
                  1 <= k /\
                  prime p /\
                  r * aprimedivisor r = p EXP (2 * k + 1)
           then ln (real_of_num (aprimedivisor (r * aprimedivisor r)))
           else (real_of_num 0))
          (real_of_num 0) [138]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),77,76,101,102,136;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),77,76,101,138;
        real_le
        (if ?p k.
                1 <= k /\
                prime p /\
                r * aprimedivisor r = p EXP (2 * k + 1)
         then ln (real_of_num (aprimedivisor (r * aprimedivisor r)))
         else (real_of_num 0))
        (if ?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k)
         then ln (real_of_num (aprimedivisor r))
         else (real_of_num 0)) [139]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "?p k. 1 <= k /\\ prime p /\\ (r = p EXP (2 * k))")),77,76,80,100;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),77,76,79,139;
      ~(?p k. 1 <= k /\ prime p /\ r = p EXP k)
      ==> real_le
          (if ?p k.
                  1 <= k /\
                  prime p /\
                  (if ?p k. 1 <= k /\ prime p /\ r = p EXP k
                   then r * aprimedivisor r
                   else r) =
                  p EXP (2 * k + 1)
           then ln
                (real_of_num (aprimedivisor
                              (if ?p k.
                                      1 <= k /\ prime p /\ r = p EXP k
                               then r * aprimedivisor r
                               else r)))
           else (real_of_num 0))
          (if ?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k)
           then ln (real_of_num (aprimedivisor r))
           else (real_of_num 0)) [140]
      proof
        assume ~(?p k. 1 <= k /\ prime p /\ r = p EXP k) [141];
        (?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k))
        ==> (?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k + 1))
        ==> real_le (ln (real_of_num (aprimedivisor r)))
            (ln (real_of_num (aprimedivisor r))) [142]
        proof
          assume ?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k) [143];
          assume ?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k + 1) [144];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [REAL_LE_REFL]),77,76,141,144,143;
        ~(?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k))
        ==> (?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k + 1))
        ==> real_le (ln (real_of_num (aprimedivisor r)))
            (real_of_num 0) [145]
        proof
          assume ~(?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k)) [146];
          assume ?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k + 1) [147];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC
  [ARITH_RULE (parse_term "1 <= k ==> 1 <= 2 * k /\\ 1 <= 2 * k + 1")]),77,76,141,147,146;
        (?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k))
        ==> ~(?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k + 1))
        ==> real_le (real_of_num 0)
            (ln (real_of_num (aprimedivisor r))) [148]
        proof
          assume ?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k) [149];
          assume ~(?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k + 1)) [150];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC
  [ARITH_RULE (parse_term "1 <= k ==> 1 <= 2 * k /\\ 1 <= 2 * k + 1")]),77,76,141,150,149;
        ~(?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k))
        ==> ~(?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k + 1))
        ==> real_le (real_of_num 0) (real_of_num 0) [151]
        proof
          assume ~(?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k)) [152];
          assume ~(?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k + 1)) [153];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [REAL_LE_REFL]),77,76,141,153,152;
        real_le
        (if ?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k + 1)
         then ln (real_of_num (aprimedivisor r))
         else (real_of_num 0))
        (if ?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k)
         then ln (real_of_num (aprimedivisor r))
         else (real_of_num 0)) [154]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 4 (REPEAT COND_CASES_TAC),77,76,141,142,145,148,151;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),77,76,141,154;
      real_le
      (if ?p k.
              1 <= k /\
              prime p /\
              (if ?p k. 1 <= k /\ prime p /\ r = p EXP k
               then r * aprimedivisor r
               else r) =
              p EXP (2 * k + 1)
       then ln
            (real_of_num (aprimedivisor
                          (if ?p k. 1 <= k /\ prime p /\ r = p EXP k
                           then r * aprimedivisor r
                           else r)))
       else (real_of_num 0))
      (if ?p k. 1 <= k /\ prime p /\ r = p EXP (2 * k)
       then ln (real_of_num (aprimedivisor r))
       else (real_of_num 0)) [155]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "?p k. 1 <= k /\\ prime p /\\ (r = p EXP k)")),77,76,78,140;
    qed
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [])),77,76,155;
  qed by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC)),75;
  real_le
  (psum (2,n)
  (\r.
       if ?p k.
              1 <= k /\
              prime p /\
              (if ?p k. 1 <= k /\ prime p /\ r = p EXP k
               then r * aprimedivisor r
               else r) =
              p EXP (2 * k + 1)
       then ln
            (real_of_num (aprimedivisor
                          (if ?p k. 1 <= k /\ prime p /\ r = p EXP k
                           then r * aprimedivisor r
                           else r)))
       else (real_of_num 0)))
  (psum (2,n)
  (\d.
       if ?p k. 1 <= k /\ prime p /\ d = p EXP (2 * k)
       then ln (real_of_num (aprimedivisor d))
       else (real_of_num 0))) [156]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC SUM_LE),74;
  real_le
  (psum (2,n)
  (\d.
       if ?p k. 1 <= k /\ prime p /\ d = p EXP (2 * k + 1)
       then ln (real_of_num (aprimedivisor d))
       else (real_of_num 0)))
  (psum (2,n)
  (\r.
       if ?p k.
              1 <= k /\
              prime p /\
              (if ?p k. 1 <= k /\ prime p /\ r = p EXP k
               then r * aprimedivisor r
               else r) =
              p EXP (2 * k + 1)
       then ln
            (real_of_num (aprimedivisor
                          (if ?p k. 1 <= k /\ prime p /\ r = p EXP k
                           then r * aprimedivisor r
                           else r)))
       else (real_of_num 0)))
  ==> real_le
      (psum (2,n)
      (\d.
           if ?p k. 1 <= k /\ prime p /\ d = p EXP (2 * k + 1)
           then ln (real_of_num (aprimedivisor d))
           else (real_of_num 0)))
      (psum (2,n)
      (\d.
           if ?p k. 1 <= k /\ prime p /\ d = p EXP (2 * k)
           then ln (real_of_num (aprimedivisor d))
           else (real_of_num 0))) [157]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "b <= c ==> a <= b ==> a <= c"))),156;
  ((!r.
        2 <= r /\ r < 2 + n
        ==> real_le (real_of_num 0)
            (if ?p k.
                    1 <= k /\
                    prime p /\
                    (if ?p k. 1 <= k /\ prime p /\ r = p EXP k
                     then r * aprimedivisor r
                     else r) =
                    p EXP (2 * k + 1)
             then ln
                  (real_of_num (aprimedivisor
                                (if ?p k.
                                        1 <= k /\
                                        prime p /\
                                        r = p EXP k
                                 then r * aprimedivisor r
                                 else r)))
             else (real_of_num 0))) /\
   (!s.
        2 <= s /\
        s < 2 + n /\
        ~((if ?p k. 1 <= k /\ prime p /\ s = p EXP (2 * k + 1)
           then ln (real_of_num (aprimedivisor s))
           else (real_of_num 0)) =
          (real_of_num 0))
        ==> (?r.
                 2 <= r /\
                 r < 2 + n /\
                 (if ?p k. 1 <= k /\ prime p /\ r = p EXP k
                  then r * aprimedivisor r
                  else r) =
                 s))
   ==> real_le
       (psum (2,n)
       (\d.
            if ?p k. 1 <= k /\ prime p /\ d = p EXP (2 * k + 1)
            then ln (real_of_num (aprimedivisor d))
            else (real_of_num 0)))
       (psum (2,n)
       (\r.
            if ?p k.
                   1 <= k /\
                   prime p /\
                   (if ?p k. 1 <= k /\ prime p /\ r = p EXP k
                    then r * aprimedivisor r
                    else r) =
                   p EXP (2 * k + 1)
            then ln
                 (real_of_num (aprimedivisor
                               (if ?p k.
                                       1 <= k /\ prime p /\ r = p EXP k
                                then r * aprimedivisor r
                                else r)))
            else (real_of_num 0))))
  ==> real_le
      (psum (2,n)
      (\d.
           if ?p k. 1 <= k /\ prime p /\ d = p EXP (2 * k + 1)
           then ln (real_of_num (aprimedivisor d))
           else (real_of_num 0)))
      (psum (2,n)
      (\d.
           if ?p k. 1 <= k /\ prime p /\ d = p EXP (2 * k)
           then ln (real_of_num (aprimedivisor d))
           else (real_of_num 0))) [158]
    by MIZ3_HOL_BRANCHES [] 2 (ANTS_TAC),73,157;
  ((!r.
        2 <= r /\ r < 2 + n
        ==> real_le (real_of_num 0)
            ((\d.
                  if ?p k. 1 <= k /\ prime p /\ d = p EXP (2 * k + 1)
                  then ln (real_of_num (aprimedivisor d))
                  else (real_of_num 0))
            ((\d.
                  if ?p k. 1 <= k /\ prime p /\ d = p EXP k
                  then d * aprimedivisor d
                  else d)
            r))) /\
   (!s.
        2 <= s /\
        s < 2 + n /\
        ~((\d.
               if ?p k. 1 <= k /\ prime p /\ d = p EXP (2 * k + 1)
               then ln (real_of_num (aprimedivisor d))
               else (real_of_num 0))
          s =
          (real_of_num 0))
        ==> (?r.
                 2 <= r /\
                 r < 2 + n /\
                 (\d.
                      if ?p k. 1 <= k /\ prime p /\ d = p EXP k
                      then d * aprimedivisor d
                      else d)
                 r =
                 s))
   ==> real_le
       (psum (2,n)
       (\d.
            if ?p k. 1 <= k /\ prime p /\ d = p EXP (2 * k + 1)
            then ln (real_of_num (aprimedivisor d))
            else (real_of_num 0)))
       (psum (2,n)
       (\r.
            (\d.
                 if ?p k. 1 <= k /\ prime p /\ d = p EXP (2 * k + 1)
                 then ln (real_of_num (aprimedivisor d))
                 else (real_of_num 0))
            ((\d.
                  if ?p k. 1 <= k /\ prime p /\ d = p EXP k
                  then d * aprimedivisor d
                  else d)
            r))))
  ==> real_le
      (psum (2,n)
      (\d.
           if ?p k. 1 <= k /\ prime p /\ d = p EXP (2 * k + 1)
           then ln (real_of_num (aprimedivisor d))
           else (real_of_num 0)))
      (psum (2,n)
      (\d.
           if ?p k. 1 <= k /\ prime p /\ d = p EXP (2 * k)
           then ln (real_of_num (aprimedivisor d))
           else (real_of_num 0))) [159]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [])),158;
qed by MIZ3_HOL_BRANCHES [] 1 (MP_TAC
  (SPECL
     [parse_term
        "\\d. if ?p k. 1 <= k /\\ prime p /\\ (d = p EXP (2 * k + 1))\n                    then ln(&(aprimedivisor d)) else &0";
     parse_term
       "\\d. if ?p k. 1 <= k /\\ prime p /\\ (d = p EXP k)\n                  then d * (aprimedivisor d) else d";
     parse_term "2";
     parse_term "n:num";
     parse_term "2";
     parse_term "n:num"] SUM_SURJECT)),159;
|miz}));;

let PSI_RESIDUES_COMPARE = Miz3_inline.prove
 (`!n. sum(1,n) (\d. if ?p k. 1 <= k /\ prime p /\ (d = p EXP (2 * k + 1))
                     then ln(&(aprimedivisor d)) else &0)
       <= sum(1,n) (\d. if ?p k. 1 <= k /\ prime p /\ (d = p EXP (2 * k))
                        then ln(&(aprimedivisor d)) else &0)`,
  ("@binding:100/bertrand.ml:1788:4:PSI_RESIDUES_COMPARE:0", {miz|!n. (sum (1,n)
(\d.
     if exists p k. 1 <= k /\ prime p /\ d = p EXP (2 * k + 1)
     then ln (&(aprimedivisor d))
     else &0) <=
sum (1,n)
(\d.
     if exists p k. 1 <= k /\ prime p /\ d = p EXP (2 * k)
     then ln (&(aprimedivisor d))
     else &0))
proof
  let n be num;
  cases;
  suppose n = 0 [case_hyp];
  qed by ASM_REWRITE_TAC [sum; REAL_LE_REFL], case_hyp;
  suppose ~(n = 0) [case_hyp2];
    now [branch]
      assume exists p k. 1 <= k /\ prime p /\ 1 = p EXP (2 * k + 1) [hyp];
      assume exists p k. 1 <= k /\ prime p /\ 1 = p EXP (2 * k) [hyp2];
      thus ln (&(aprimedivisor 1)) = &0 by ASM_MESON_TAC
        [EXP_EQ_1;
        PRIME_1;
        ARITH_RULE `1 <= k ==> ~(2 * k = 0) /\ ~(2 * k + 1 = 0)`], case_hyp2, hyp, hyp2;
    end;
    now [branch2]
      assume exists p k. 1 <= k /\ prime p /\ 1 = p EXP (2 * k + 1) [hyp3];
      assume ~(exists p k. 1 <= k /\ prime p /\ 1 = p EXP (2 * k)) [hyp4];
      thus ln (&(aprimedivisor 1)) = &0 by ASM_MESON_TAC
        [EXP_EQ_1;
        PRIME_1;
        ARITH_RULE `1 <= k ==> ~(2 * k = 0) /\ ~(2 * k + 1 = 0)`], case_hyp2, hyp3, hyp4;
    end;
    now [branch3]
      assume ~(exists p k. 1 <= k /\ prime p /\ 1 = p EXP (2 * k + 1)) [hyp5];
      assume exists p k. 1 <= k /\ prime p /\ 1 = p EXP (2 * k) [hyp6];
      thus ln (&(aprimedivisor 1)) = &0 by ASM_MESON_TAC
        [EXP_EQ_1;
        PRIME_1;
        ARITH_RULE `1 <= k ==> ~(2 * k = 0) /\ ~(2 * k + 1 = 0)`], case_hyp2, hyp5, hyp6;
    end;
    (if exists p k. 1 <= k /\ prime p /\ 1 = p EXP (2 * k + 1)
     then ln (&(aprimedivisor 1))
     else &0) =
    &0 /\
    (if exists p k. 1 <= k /\ prime p /\ 1 = p EXP (2 * k)
     then ln (&(aprimedivisor 1))
     else &0) =
    &0 [sufficient4] by REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC [])), case_hyp2, branch, branch2, branch3;
    sum (1 + 1,n - 1)
    (\d.
         if exists p k. 1 <= k /\ prime p /\ d = p EXP (2 * k + 1)
         then ln (&(aprimedivisor d))
         else &0) <=
    sum (1 + 1,n - 1)
    (\d.
         if exists p k. 1 <= k /\ prime p /\ d = p EXP (2 * k)
         then ln (&(aprimedivisor d))
         else &0) /\
    (if exists p k. 1 <= k /\ prime p /\ 1 = p EXP (2 * k + 1)
     then ln (&(aprimedivisor 1))
     else &0) =
    &0 /\
    (if exists p k. 1 <= k /\ prime p /\ 1 = p EXP (2 * k)
     then ln (&(aprimedivisor 1))
     else &0) =
    &0 [sufficient3] by REWRITE_TAC [PSI_RESIDUES_COMPARE_2; ARITH], sufficient4;
    (if exists p k. 1 <= k /\ prime p /\ 1 = p EXP (2 * k + 1)
     then ln (&(aprimedivisor 1))
     else &0) +
    sum (1 + 1,n - 1)
    (\d.
         if exists p k. 1 <= k /\ prime p /\ d = p EXP (2 * k + 1)
         then ln (&(aprimedivisor d))
         else &0) <=
    (if exists p k. 1 <= k /\ prime p /\ 1 = p EXP (2 * k)
     then ln (&(aprimedivisor 1))
     else &0) +
    sum (1 + 1,n - 1)
    (\d.
         if exists p k. 1 <= k /\ prime p /\ d = p EXP (2 * k)
         then ln (&(aprimedivisor d))
         else &0) [sufficient2] by MATCH_MP_TAC
      (REAL_ARITH
         `b <= d /\ (a = &0) /\ (c = &0) ==> a + b <= c + d`), sufficient3;
    sum (1,1 + n - 1)
    (\d.
         if exists p k. 1 <= k /\ prime p /\ d = p EXP (2 * k + 1)
         then ln (&(aprimedivisor d))
         else &0) <=
    sum (1,1 + n - 1)
    (\d.
         if exists p k. 1 <= k /\ prime p /\ d = p EXP (2 * k)
         then ln (&(aprimedivisor d))
         else &0) [sufficient] by REWRITE_TAC [GSYM SUM_SPLIT; SUM_1], sufficient2;
  qed by FIRST_ASSUM
    ((o) SUBST1_TAC
       (MATCH_MP (ARITH_RULE `~(n = 0) ==> (n = 1 + (n - 1))`))), case_hyp2, sufficient;
end;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The even residual reduces to the square root case.                        *)
(* ------------------------------------------------------------------------- *)

let PSI_SQRT = Miz3_inline.prove
 (`!n. psi(ISQRT(n)) =
        sum(1,n) (\d. if ?p k. 1 <= k /\ prime p /\ (d = p EXP (2 * k))
                      then ln(&(aprimedivisor d)) else &0)`,
  ("@binding:100/bertrand.ml:1809:4:PSI_SQRT:0", {miz|!n.
    psi (ISQRT n) =
    psum (1,n)
    (\d.
         if ?p k. 1 <= k /\ prime p /\ d = p EXP (2 * k)
         then ln (real_of_num (aprimedivisor d))
         else (real_of_num 0)) [1]
proof
  psum (1,ISQRT 0) (\d. mangoldt d) =
  psum (1,0)
  (\d.
       if ?p k. 1 <= k /\ prime p /\ d = p EXP (2 * k)
       then ln (real_of_num (aprimedivisor d))
       else (real_of_num 0)) [2]
    by REWRITE_TAC [ISQRT_0; sum; ISQRT_SUC];
  !n.
      psum (1,ISQRT n) (\d. mangoldt d) =
      psum (1,n)
      (\d.
           if ?p k. 1 <= k /\ prime p /\ d = p EXP (2 * k)
           then ln (real_of_num (aprimedivisor d))
           else (real_of_num 0))
      ==> psum (1,ISQRT (SUC n)) (\d. mangoldt d) =
          psum (1,SUC n)
          (\d.
               if ?p k. 1 <= k /\ prime p /\ d = p EXP (2 * k)
               then ln (real_of_num (aprimedivisor d))
               else (real_of_num 0)) [3]
  proof
    let n be num;
    assume psum (1,ISQRT n) (\d. mangoldt d) =
           psum (1,n)
           (\d.
                if ?p k. 1 <= k /\ prime p /\ d = p EXP (2 * k)
                then ln (real_of_num (aprimedivisor d))
                else (real_of_num 0)) [4];
    (?m. SUC n = m EXP 2)
    ==> psum (1,(if ?m. SUC n = m EXP 2 then SUC (ISQRT n) else ISQRT n))
    (\d. mangoldt d) =
    real_add
    (psum (1,n)
    (\d.
    if ?p k. 1 <= k /\ prime p /\ d = p EXP (2 * k)
     then ln (real_of_num (aprimedivisor d))
     else (real_of_num 0)))
    (if ?p k. 1 <= k /\ prime p /\ 1 + n = p EXP (2 * k)
     then ln (real_of_num (aprimedivisor (1 + n)))
     else (real_of_num 0)) [5]
    proof
      assume ?m. SUC n = m EXP 2 [6];
      !m.
          SUC n = m EXP 2
          ==> mangoldt (1 + ISQRT n) =
              (if ?p k. 1 <= k /\ prime p /\ 1 + n = p EXP (2 * k)
               then ln (real_of_num (aprimedivisor (1 + n)))
               else (real_of_num 0)) [7]
      proof
        let m be num;
        assume SUC n = m EXP 2 [8];
        (?m. SUC n = m EXP 2)
        ==> ISQRT (SUC n) = SUC (ISQRT n)
        ==> (1 + ISQRT n) EXP 2 = SUC n [9]
        proof
          assume ?m. SUC n = m EXP 2 [10];
          ISQRT (m EXP SUC 1) <= m /\ m < ISQRT (m EXP SUC 1) + 1
          ==> ISQRT (m EXP SUC 1) <= m /\ m <= ISQRT (m EXP SUC 1) [11]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),4,8,10;
          ISQRT (m EXP SUC 1) EXP SUC 1 <= m EXP SUC 1 /\
          m EXP SUC 1 < (ISQRT (m EXP SUC 1) + 1) EXP SUC 1
          ==> ISQRT (m EXP SUC 1) EXP SUC 1 <= m EXP SUC 1 /\
              m EXP SUC 1 <= ISQRT (m EXP SUC 1) EXP SUC 1 [12]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [EXP_MONO_LE; EXP_MONO_LT; NOT_SUC]),4,8,10,11;
          ISQRT (m EXP 2) EXP 2 <= m EXP 2 /\
          m EXP 2 < (ISQRT (m EXP 2) + 1) EXP 2
          ==> ISQRT (m EXP 2) EXP 2 = m EXP 2 [13]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [num_CONV (parse_term "2"); GSYM LE_ANTISYM]),4,8,10,12;
          ISQRT (SUC n) EXP 2 <= SUC n /\
          SUC n < (ISQRT (SUC n) + 1) EXP 2
          ==> ISQRT (SUC n) EXP 2 = SUC n [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,8,10,13;
          ISQRT (SUC n) EXP 2 = SUC n [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (SPEC (parse_term "SUC n") ISQRT_WORKS)),4,8,10,14;
          ISQRT (SUC n) = SUC (ISQRT n) ==> SUC (ISQRT n) EXP 2 = SUC n [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),4,8,10,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "1 + n = SUC n")]),4,8,10,16;
        ~(?m. SUC n = m EXP 2)
        ==> ISQRT (SUC n) = ISQRT n
        ==> (1 + ISQRT n) EXP 2 = SUC n [17]
        proof
          assume ~(?m. SUC n = m EXP 2) [18];
        qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),4,8,18;
        ISQRT (SUC n) =
        (if ?m. SUC n = m EXP 2 then SUC (ISQRT n) else ISQRT n)
        ==> (1 + ISQRT n) EXP 2 = SUC n [19]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),4,8,9,17;
        (1 + ISQRT n) EXP 2 = SUC n [20]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (SPEC (parse_term "n:num") ISQRT_SUC)),4,8,19;
        (1 + ISQRT n) EXP SUC 1 <= m EXP SUC 1 /\
        m EXP SUC 1 <= (1 + ISQRT n) EXP SUC 1
        ==> 1 + ISQRT n <= m /\ m <= 1 + ISQRT n [21]
          by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [EXP_MONO_LE; EXP_MONO_LT; NOT_SUC]),4,8;
        (1 + ISQRT n) EXP 2 = SUC n ==> 1 + ISQRT n = m [22]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [num_CONV (parse_term "2"); GSYM LE_ANTISYM]),4,8,21;
        1 + ISQRT n = m [23]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "(1 + ISQRT n) EXP 2 = SUC n") MP_TAC),4,8,20,22;
        (?p k. 1 <= k /\ prime p /\ m = p EXP k)
        ==> ln (real_of_num (aprimedivisor m)) =
            (if T
             then ln (real_of_num (aprimedivisor (m EXP 2)))
             else (real_of_num 0)) [24]
        proof
          assume ?p k. 1 <= k /\ prime p /\ m = p EXP k [25];
          !p.
              (prime p /\ num_divides p m) =
              (prime p /\ num_divides p (m EXP 2)) [26]
          proof
            let p be num;
            prime p ==> num_divides p m = num_divides p (m EXP 2) [27]
            proof
              assume prime p [28];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [PRIME_DIVEXP_EQ; ARITH_EQ]),4,8,25,28;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(a ==> (b <=> c)) ==> (a /\\ b <=> a /\\ c)"))),4,8,25,27;
          (\p. prime p /\ num_divides p m) =
          (\p. prime p /\ num_divides p (m EXP 2)) [29]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ABS_TAC),4,8,25,26;
          ln (real_of_num (@p. prime p /\ num_divides p m)) =
          ln (real_of_num (@p. prime p /\ num_divides p (m EXP 2))) [30]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT AP_TERM_TAC),4,8,25,29;
          ln (real_of_num (aprimedivisor m)) =
          ln (real_of_num (aprimedivisor (m EXP 2))) [31]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [aprimedivisor]),4,8,25,30;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,8,25,31;
        ~(?p k. 1 <= k /\ prime p /\ m = p EXP k)
        ==> (real_of_num 0) =
            (if F
             then ln (real_of_num (aprimedivisor (m EXP 2)))
             else (real_of_num 0)) [32]
        proof
          assume ~(?p k. 1 <= k /\ prime p /\ m = p EXP k) [33];
        qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),4,8,33;
        (if ?p k. 1 <= k /\ prime p /\ m = p EXP k
         then ln (real_of_num (aprimedivisor m))
         else (real_of_num 0)) =
        (if ?p k. 1 <= k /\ prime p /\ m = p EXP k
         then ln (real_of_num (aprimedivisor (m EXP 2)))
         else (real_of_num 0)) [34]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),4,8,24,32;
        (if ?p k. 1 <= k /\ prime p /\ m = p EXP k
         then ln (real_of_num (aprimedivisor m))
         else (real_of_num 0)) =
        (if ?p k. 1 <= k /\ prime p /\ m EXP 2 = p EXP k EXP 2
         then ln (real_of_num (aprimedivisor (m EXP 2)))
         else (real_of_num 0)) [35]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXP_MONO_EQ; ARITH_EQ]),4,8,34;
        (if ?p k. 1 <= k /\ prime p /\ m = p EXP k
         then ln (real_of_num (aprimedivisor m))
         else (real_of_num 0)) =
        (if ?p k. 1 <= k /\ prime p /\ m EXP 2 = p EXP (k * 2)
         then ln (real_of_num (aprimedivisor (m EXP 2)))
         else (real_of_num 0)) [36]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXP_MULT]),4,8,35;
        (if ?p k. 1 <= k /\ prime p /\ m = p EXP k
         then ln (real_of_num (aprimedivisor m))
         else (real_of_num 0)) =
        (if ?p k. 1 <= k /\ prime p /\ m EXP 2 = p EXP (2 * k)
         then ln (real_of_num (aprimedivisor (m EXP 2)))
         else (real_of_num 0)) [37]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [MULT_SYM]),4,8,36;
        mangoldt m =
        (if ?p k. 1 <= k /\ prime p /\ m EXP 2 = p EXP (2 * k)
         then ln (real_of_num (aprimedivisor (m EXP 2)))
         else (real_of_num 0)) [38]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [mangoldt; primepow]),4,8,37;
        mangoldt m =
        (if ?p k. 1 <= k /\ prime p /\ 1 + n = p EXP (2 * k)
         then ln (real_of_num (aprimedivisor (1 + n)))
         else (real_of_num 0)) [39]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [ARITH_RULE (parse_term "1 + n = SUC n")]),4,8,38;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "1 + ISQRT n = m") SUBST1_TAC),4,8,23,39;
      mangoldt (1 + ISQRT n) =
      (if ?p k. 1 <= k /\ prime p /\ 1 + n = p EXP (2 * k)
       then ln (real_of_num (aprimedivisor (1 + n)))
       else (real_of_num 0)) [40]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM (X_CHOOSE_TAC (parse_term "m:num"))),4,6,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [REAL_EQ_ADD_LCANCEL; sum]),4,6,40;
    ~(?m. SUC n = m EXP 2)
    ==> psum (1,(if ?m. SUC n = m EXP 2 then SUC (ISQRT n) else ISQRT n))
    (\d. mangoldt d) =
    real_add
    (psum (1,n)
    (\d.
    if ?p k. 1 <= k /\ prime p /\ d = p EXP (2 * k)
     then ln (real_of_num (aprimedivisor d))
     else (real_of_num 0)))
    (if ?p k. 1 <= k /\ prime p /\ 1 + n = p EXP (2 * k)
     then ln (real_of_num (aprimedivisor (1 + n)))
     else (real_of_num 0)) [41]
    proof
      assume ~(?m. SUC n = m EXP 2) [42];
      ~(?p k. 1 <= k /\ prime p /\ 1 + n = p EXP k EXP 2) [43]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [ARITH_RULE (parse_term "1 + n = SUC n")]),4,42;
      ~(?p k. 1 <= k /\ prime p /\ 1 + n = p EXP (k * 2)) [44]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EXP_MULT]),4,42,43;
      ~(?p k. 1 <= k /\ prime p /\ 1 + n = p EXP (2 * k)) [45]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [MULT_SYM]),4,42,44;
      ~(?p k. 1 <= k /\ prime p /\ 1 + n = p EXP (2 * k))
      ==> psum
          (1,(if ?m. SUC n = m EXP 2 then SUC (ISQRT n) else ISQRT n))
          (\d. mangoldt d) =
          real_add
          (psum (1,n)
          (\d.
               if ?p k. 1 <= k /\ prime p /\ d = p EXP (2 * k)
               then ln (real_of_num (aprimedivisor d))
               else (real_of_num 0)))
          (if ?p k. 1 <= k /\ prime p /\ 1 + n = p EXP (2 * k)
           then ln (real_of_num (aprimedivisor (1 + n)))
           else (real_of_num 0)) [46]
      proof
        assume ~(?p k. 1 <= k /\ prime p /\ 1 + n = p EXP (2 * k)) [47];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [REAL_ADD_RID]),4,42,47;
    qed by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term "~(?p k. 1 <= k /\\ prime p /\\ (1 + n = p EXP (2 * k)))")
  ASSUME_TAC),4,42,45,46;
    psum (1,(if ?m. SUC n = m EXP 2 then SUC (ISQRT n) else ISQRT n))
    (\d. mangoldt d) =
    real_add
    (psum (1,n)
    (\d.
    if ?p k. 1 <= k /\ prime p /\ d = p EXP (2 * k)
     then ln (real_of_num (aprimedivisor d))
     else (real_of_num 0)))
    (if ?p k. 1 <= k /\ prime p /\ 1 + n = p EXP (2 * k)
     then ln (real_of_num (aprimedivisor (1 + n)))
     else (real_of_num 0)) [48]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "?m. SUC n = m EXP 2")),4,5,41;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ISQRT_0; sum; ISQRT_SUC]),4,48;
  !n.
      psum (1,ISQRT n) (\d. mangoldt d) =
      psum (1,n)
      (\d.
           if ?p k. 1 <= k /\ prime p /\ d = p EXP (2 * k)
           then ln (real_of_num (aprimedivisor d))
           else (real_of_num 0)) [49]
    by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [psi]),49;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence the main comparison result.                                         *)
(* ------------------------------------------------------------------------- *)

let PSI_THETA = Miz3_inline.prove
 (`!n. theta(n) + psi(ISQRT n) <= psi(n) /\
       psi(n) <= theta(n) + &2 * psi(ISQRT n)`,
  ("@binding:100/bertrand.ml:1853:4:PSI_THETA:0", {miz|!n. (theta n + psi (ISQRT n) <= psi n /\
psi n <= theta n + &2 * psi (ISQRT n))
proof
  let n be num;
  now [sufficient8]
    let r be num;
    thus 1 <= r
    ==> &0 <=
        (\d.
             if exists p k. 1 <= k /\ prime p /\ d = p EXP (2 * k + 1)
             then ln (&(aprimedivisor d))
             else &0)
        r
    proof
      assume 1 <= r [hyp];
      &0 <=
      (if exists p k. 1 <= k /\ prime p /\ r = p EXP (2 * k + 1)
       then ln (&(aprimedivisor r))
       else &0) [sufficient9]
      proof
        cases;
        suppose exists p k. 1 <= k /\ prime p /\ r = p EXP (2 * k + 1) [case_hyp];
          now [sufficient10]
            let p be num;
            thus (exists k. 1 <= k /\ prime p /\ r = p EXP (2 * k + 1))
            ==> &0 <= ln (&(aprimedivisor r))
            proof
              now [sufficient11]
                let k be num;
                thus 1 <= k /\ prime p /\ r = p EXP (2 * k + 1)
                ==> &0 <= ln (&(aprimedivisor r))
                proof
                  now [sufficient12]
                    assume 1 <= k [hyp2];
                    assume prime p [hyp3];
                    thus r = p EXP (2 * k + 1) ==> &0 <= ln (&(aprimedivisor r))
                    proof
                      &1 <= &p [sufficient15] by (REWRITE_TAC [REAL_OF_NUM_LE] THEN ASM_MESON_TAC [PRIME_0; ARITH_RULE `~(p = 0) ==> 1 <= p`]), hyp, hyp2, hyp3;
                      &0 <= ln (&p) [sufficient14] by MATCH_MP_TAC LN_POS, sufficient15;
                      &0 <= ln (&(aprimedivisor (p EXP (2 * k + 1)))) [sufficient13] by ASM_SIMP_TAC
                        [APRIMEDIVISOR_PRIMEPOW;
                        ARITH_RULE `1 <= k ==> 1 <= 2 * k + 1`], hyp, hyp2, hyp3, sufficient14;
                    qed by DISCH_THEN SUBST1_TAC, hyp, hyp2, hyp3, sufficient13;
                  end;
                qed by REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)), hyp, sufficient12;
              end;
            qed by DISCH_THEN (X_CHOOSE_THEN `k:num` MP_TAC), hyp, sufficient11;
          end;
          &0 <= ln (&(aprimedivisor r)) [reduced] by FIRST_X_ASSUM (X_CHOOSE_THEN `p:num` MP_TAC), hyp, case_hyp, sufficient10;
        qed by REWRITE_TAC, case_hyp, reduced;
        suppose ~(exists p k. 1 <= k /\ prime p /\ r = p EXP (2 * k + 1)) [case_hyp2];
        qed by (ASM_REWRITE_TAC [] THEN REWRITE_TAC [REAL_LE_REFL]), hyp, case_hyp2;
      end;
    qed by REWRITE_TAC [], sufficient9;
  end;
  forall n.
      1 <= n
      ==> &0 <=
          (\d.
               if exists p k. 1 <= k /\ prime p /\ d = p EXP (2 * k + 1)
               then ln (&(aprimedivisor d))
               else &0)
          n [sufficient7] by X_GEN_TAC `r:num`, sufficient8;
  &0 <=
  sum (1,n)
  (\d.
       if exists p k. 1 <= k /\ prime p /\ d = p EXP (2 * k + 1)
       then ln (&(aprimedivisor d))
       else &0) [sufficient6] by MATCH_MP_TAC SUM_POS_GEN, sufficient7;
  sum (1,n)
  (\d.
       if exists p k. 1 <= k /\ prime p /\ d = p EXP (2 * k + 1)
       then ln (&(aprimedivisor d))
       else &0) <=
  psi (ISQRT n)
  ==> &0 <=
      sum (1,n)
      (\d.
           if exists p k. 1 <= k /\ prime p /\ d = p EXP (2 * k + 1)
           then ln (&(aprimedivisor d))
           else &0) [sufficient5] by DISCH_THEN (K ALL_TAC), sufficient6;
  sum (1,n)
  (\d.
       if exists p k. 1 <= k /\ prime p /\ d = p EXP (2 * k + 1)
       then ln (&(aprimedivisor d))
       else &0) <=
  psi (ISQRT n)
  ==> theta n + psi (ISQRT n) <=
      theta n +
      psi (ISQRT n) +
      sum (1,n)
      (\d.
           if exists p k. 1 <= k /\ prime p /\ d = p EXP (2 * k + 1)
           then ln (&(aprimedivisor d))
           else &0) /\
      theta n +
      psi (ISQRT n) +
      sum (1,n)
      (\d.
           if exists p k. 1 <= k /\ prime p /\ d = p EXP (2 * k + 1)
           then ln (&(aprimedivisor d))
           else &0) <=
      theta n + &2 * psi (ISQRT n) [sufficient4] by SIMP_TAC [REAL_MUL_2; GSYM REAL_ADD_ASSOC; REAL_LE_LADD; REAL_LE_ADDR], sufficient5;
  sum (1,n)
  (\d.
       if exists p k. 1 <= k /\ prime p /\ d = p EXP (2 * k + 1)
       then ln (&(aprimedivisor d))
       else &0) <=
  sum (1,n)
  (\d.
       if exists p k. 1 <= k /\ prime p /\ d = p EXP (2 * k)
       then ln (&(aprimedivisor d))
       else &0)
  ==> theta n + psi (ISQRT n) <=
      theta n +
      sum (1,n)
      (\d.
           if exists p k. 1 <= k /\ prime p /\ d = p EXP (2 * k)
           then ln (&(aprimedivisor d))
           else &0) +
      sum (1,n)
      (\d.
           if exists p k. 1 <= k /\ prime p /\ d = p EXP (2 * k + 1)
           then ln (&(aprimedivisor d))
           else &0) /\
      theta n +
      sum (1,n)
      (\d.
           if exists p k. 1 <= k /\ prime p /\ d = p EXP (2 * k)
           then ln (&(aprimedivisor d))
           else &0) +
      sum (1,n)
      (\d.
           if exists p k. 1 <= k /\ prime p /\ d = p EXP (2 * k + 1)
           then ln (&(aprimedivisor d))
           else &0) <=
      theta n + &2 * psi (ISQRT n) [sufficient3] by REWRITE_TAC [GSYM PSI_SQRT], sufficient4;
  theta n + psi (ISQRT n) <=
  theta n +
  sum (1,n)
  (\d.
       if exists p k. 1 <= k /\ prime p /\ d = p EXP (2 * k)
       then ln (&(aprimedivisor d))
       else &0) +
  sum (1,n)
  (\d.
       if exists p k. 1 <= k /\ prime p /\ d = p EXP (2 * k + 1)
       then ln (&(aprimedivisor d))
       else &0) /\
  theta n +
  sum (1,n)
  (\d.
       if exists p k. 1 <= k /\ prime p /\ d = p EXP (2 * k)
       then ln (&(aprimedivisor d))
       else &0) +
  sum (1,n)
  (\d.
       if exists p k. 1 <= k /\ prime p /\ d = p EXP (2 * k + 1)
       then ln (&(aprimedivisor d))
       else &0) <=
  theta n + &2 * psi (ISQRT n) [sufficient2] by MP_TAC (SPEC `n:num` PSI_RESIDUES_COMPARE), sufficient3;
  theta n + psi (ISQRT n) <=
  theta n +
  sum (1,n)
  (\d.
       if exists p k. 1 <= k /\ prime p /\ d = p EXP (2 * k)
       then ln (&(aprimedivisor d))
       else &0) +
  sum (1,n)
  (\d.
       if exists p k. 1 <= k /\ prime p /\ d = p EXP (2 * k + 1)
       then ln (&(aprimedivisor d))
       else &0) /\
  psi n <= theta n + &2 * psi (ISQRT n) [sufficient] by GEN_REWRITE_TAC ((o) RAND_CONV LAND_CONV) [PSI_SPLIT], sufficient2;
qed by GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [PSI_SPLIT], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A trivial one-way comparison is immediate.                                *)
(* ------------------------------------------------------------------------- *)

let THETA_LE_PSI = Miz3_inline.prove
 (`!n. theta(n) <= psi(n)`,
  ("@binding:100/bertrand.ml:1878:4:THETA_LE_PSI:0", {miz|forall n. theta n <= psi n
proof
  let n be num;
  now [sufficient3]
    let p be num;
    thus 1 <= p /\ p < n + 1
    ==> (\p. if prime p then ln (&p) else &0) p <= (\d. mangoldt d) p
    proof
      assume 1 <= p /\ p < n + 1 [hyp];
      cases;
      suppose prime p [case_hyp];
        aprimedivisor p = p [sufficient6] by ASM_MESON_TAC [APRIMEDIVISOR_PRIMEPOW; EXP_1; LE_REFL], hyp, case_hyp;
        ln (&p) <= ln (&(aprimedivisor p)) [sufficient5] by SUBGOAL_THEN `aprimedivisor p = p`
          (fun th -> REWRITE_TAC [th; REAL_LE_REFL]), hyp, case_hyp, sufficient6;
        ln (&p) <= mangoldt p [sufficient4] by ASM_SIMP_TAC [mangoldt; PRIME_PRIMEPOW], hyp, case_hyp, sufficient5;
      qed by ASM_REWRITE_TAC [MANGOLDT_POS], hyp, case_hyp, sufficient4;
      suppose ~prime p [case_hyp2];
      qed by ASM_REWRITE_TAC [MANGOLDT_POS], case_hyp2;
    end;
  end;
  forall r.
      1 <= r /\ r < n + 1
      ==> (\p. if prime p then ln (&p) else &0) r <= (\d. mangoldt d) r [sufficient2] by X_GEN_TAC `p:num`, sufficient3;
  sum (1,n) (\p. if prime p then ln (&p) else &0) <=
  sum (1,n) (\d. mangoldt d) [sufficient] by MATCH_MP_TAC SUM_LE, sufficient2;
qed by REWRITE_TAC [theta; psi], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A tighter bound on psi on a smaller range, to reduce later case analysis. *)
(* ------------------------------------------------------------------------- *)

let PSI_UBOUND_30 = Miz3_inline.prove
 (`!n. n <= 30 ==> psi(n) <= &65 / &64 * &n`,
  ("@binding:100/bertrand.ml:1892:4:PSI_UBOUND_30:0", {miz|forall n. n <= 30 ==> psi n <= &65 / &64 * &n by exec_tactic "let lemma =\n  prove\n    ((parse_term \"a <= b /\\\\ l <= a /\\\\ rest ==> l <= a /\\\\ l <= b /\\\\ rest\"),\n      (MESON_TAC [REAL_LE_TRANS]))\nand tac = time (CONV_TAC (thenc_ (LAND_CONV LN_N2_CONV) REALCALC_REL_CONV)) in\nthen_\n  (then_\n     (then_\n        (then_\n           (then_\n              (REWRITE_TAC [ARITH_RULE (parse_term \"n <= 30 <=> n < 31\")])\n              (CONV_TAC EXPAND_CASES_CONV)) (REWRITE_TAC PSI_LIST_300))\n        (REWRITE_TAC [LN_1])) (CONV_TAC REAL_RAT_REDUCE_CONV))\n  (REPEAT\n     (orelse_\n        (orelse_\n           (then_\n              (then_ (MATCH_MP_TAC lemma)\n                 (CONV_TAC (LAND_CONV REAL_RAT_REDUCE_CONV)))\n              (GEN_REWRITE_TAC I [TAUT (parse_term \"T /\\\\ a <=> a\")]))\n           (thenl_ CONJ_TAC [then_ tac NO_TAC; ALL_TAC])) tac))";
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Bounds for theta, derived from those for psi.                             *)
(* ------------------------------------------------------------------------- *)

let THETA_UBOUND_3_2 = Miz3_inline.prove
 (`!n. theta(n) <= &3 / &2 * &n`,
  ("@binding:100/bertrand.ml:1913:4:THETA_UBOUND_3_2:0", {miz|forall n. theta n <= &3 / &2 * &n by MESON_TAC [REAL_LE_TRANS; PSI_UBOUND_3_2; THETA_LE_PSI];
|miz}));;

let THETA_LBOUND_1_2 = Miz3_inline.prove
 (`!n. 5 <= n ==> &1 / &2 * &n <= theta(n)`,
  ("@binding:100/bertrand.ml:1917:4:THETA_LBOUND_1_2:0", {miz|!(n:num).
    5 <= (n:num)
    ==> (real_le:real->real->bool)
        ((real_mul:real->real->real)
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_of_num:num->real)2))
        ((real_of_num:num->real)(n:num)))
        ((theta:num->real) (n:num)) [1]
proof
  let n be num;
  assume 5 <= (n:num) [2];
  (n:num) >= 900
  ==> (real_le:real->real->bool)
      ((real_mul:real->real->real)
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2))
      ((real_of_num:num->real)(n:num)))
      ((theta:num->real) (n:num)) [3]
  proof
    assume (n:num) >= 900 [4];
    (real_le:real->real->bool)
    ((real_pow:real->num->real)
    ((real_of_num:num->real)((ISQRT:num->num) (n:num)))
    2)
    ((real_of_num:num->real)(n:num)) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [REAL_OF_NUM_POW; REAL_OF_NUM_LE; ISQRT_WORKS]),2,4;
    (n:num) >= 900 ==> 900 <= (n:num) [6]
      by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),2;
    900 <= (n:num) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "n >= 900")),2,4,6;
    (real_le:real->real->bool) ((real_of_num:num->real)900)
    ((real_of_num:num->real)(n:num)) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_LE]),2,4,7;
    (real_le:real->real->bool)
    ((real_div:real->real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)30)))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)30)))
    ((real_of_num:num->real)(n:num)) [9]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),2,4,8;
    (real_le:real->real->bool) ((real_of_num:num->real)1)
    ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_mul:real->real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)30))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)30)))) [10]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC
  [REAL_MUL_ASSOC; GSYM REAL_LE_LDIV_EQ; REAL_LT_DIV; REAL_OF_NUM_LT; ARITH]),2,4,9;
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_of_num:num->real)(n:num)) /\
    (real_le:real->real->bool) ((real_of_num:num->real)1)
    ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_mul:real->real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)30))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)30)))) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_POS]),2,4,10;
    (real_le:real->real->bool)
    ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_of_num:num->real)1))
    ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_mul:real->real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)30))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)30))))) [12]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_LE_LMUL),2,4,11;
    (real_le:real->real->bool) ((real_of_num:num->real)(n:num))
    ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_mul:real->real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)30))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)30))))) [13]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID]),2,4,12;
    (real_le:real->real->bool) ((real_of_num:num->real)(n:num))
    ((real_pow:real->num->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)30)))
    2) [14]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [REAL_POW_2; REAL_ARITH (parse_term "(a * b) * (a * b) = a * a * b * b")]),2,4,13;
    (real_le:real->real->bool)
    ((real_pow:real->num->real)
    ((real_of_num:num->real)((ISQRT:num->num) (n:num)))
    2)
    ((real_of_num:num->real)(n:num)) /\
    (real_le:real->real->bool) ((real_of_num:num->real)(n:num))
    ((real_pow:real->num->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)30)))
    2) [15] by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),2,4,5,14;
    ?(y:real).
    (real_le:real->real->bool)
    ((real_pow:real->num->real)
    ((real_of_num:num->real)((ISQRT:num->num) (n:num)))
    2)
    (y:real) /\
    (real_le:real->real->bool) (y:real)
    ((real_pow:real->num->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)30)))
    2) [16]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "&n")),2,4,15;
    (real_le:real->real->bool)
    ((real_pow:real->num->real)
    ((real_of_num:num->real)((ISQRT:num->num) (n:num)))
    2)
    ((real_pow:real->num->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)30)))
    2) [17]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),2,4,16;
    (real_lt:real->real->bool)
    ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)30)))
    ((real_of_num:num->real)((ISQRT:num->num) (n:num)))
    ==> (real_lt:real->real->bool)
    ((real_pow:real->num->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)30)))
    2)
    ((real_pow:real->num->real)
    ((real_of_num:num->real)((ISQRT:num->num) (n:num)))
    2) [18]
    proof
      assume (real_lt:real->real->bool)
             ((real_mul:real->real->real)
              ((real_of_num:num->real)(n:num))
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)30)))
             ((real_of_num:num->real)((ISQRT:num->num) (n:num))) [19];
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)30)) [20]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC REAL_RAT_REDUCE_CONV),2,4,19;
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_of_num:num->real)(n:num)) /\
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)30)) [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_POS]),2,4,19,20;
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)30))) [22]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL),2,4,19,21;
      ~(2 = 0) /\
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)30))) [23]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC NUM_REDUCE_CONV),2,4,19,22;
      ~(2 = 0) /\
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)30))) /\
      (real_lt:real->real->bool)
      ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)30)))
      ((real_of_num:num->real)((ISQRT:num->num) (n:num))) [24]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),2,4,19,23;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_POW_LT2),2,4,19,24;
    ~(real_le:real->real->bool)
    ((real_of_num:num->real)((ISQRT:num->num) (n:num)))
    ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)30)))
    ==> ~(real_le:real->real->bool)
    ((real_pow:real->num->real)
    ((real_of_num:num->real)((ISQRT:num->num) (n:num)))
    2)
    ((real_pow:real->num->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)30)))
    2) [25]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_NOT_LE]),2,4,18;
    (real_le:real->real->bool)
    ((real_pow:real->num->real)
    ((real_of_num:num->real)((ISQRT:num->num) (n:num)))
    2)
    ((real_pow:real->num->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)30)))
    2)
    ==> (real_le:real->real->bool)
    ((real_of_num:num->real)((ISQRT:num->num) (n:num)))
    ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)30))) [26]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM]),2,4,25;
    (real_le:real->real->bool)
    ((real_of_num:num->real)((ISQRT:num->num) (n:num)))
    ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)30))) [27]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "&(ISQRT n) pow 2 <= (&n * &1 / &30) pow 2") MP_TAC),2,4,17,26;
    (real_le:real->real->bool)
    ((real_of_num:num->real)((ISQRT:num->num) (n:num)))
    ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_mul:real->real->real) ((real_of_num:num->real)1)
    ((real_mul:real->real->real)
    ((real_inv:real->real) ((real_of_num:num->real)20))
    ((real_inv:real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)3)
    ((real_inv:real->real) ((real_of_num:num->real)2))))))) [28]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),2,4,27;
    (real_le:real->real->bool)
    ((real_of_num:num->real)((ISQRT:num->num) (n:num)))
    ((real_div:real->real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)20)))
    ((real_div:real->real->real) ((real_of_num:num->real)3)
    ((real_of_num:num->real)2))) [29]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [real_div; GSYM REAL_MUL_ASSOC]),2,4,28;
    (real_le:real->real->bool)
    ((real_mul:real->real->real)
    ((real_of_num:num->real)((ISQRT:num->num) (n:num)))
    ((real_div:real->real->real) ((real_of_num:num->real)3)
    ((real_of_num:num->real)2)))
    ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)20))) [30]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [GSYM REAL_LE_RDIV_EQ; REAL_LT_DIV; REAL_OF_NUM_LT; ARITH]),2,4,29;
    (real_le:real->real->bool)
    ((real_mul:real->real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)3)
    ((real_of_num:num->real)2))
    ((real_of_num:num->real)((ISQRT:num->num) (n:num))))
    ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)20))) [31]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM]),2,4,30;
    (real_le:real->real->bool) ((psi:num->real) ((ISQRT:num->num) (n:num)))
    ((real_mul:real->real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)3)
    ((real_of_num:num->real)2))
    ((real_of_num:num->real)((ISQRT:num->num) (n:num)))) /\
    (real_le:real->real->bool)
    ((real_mul:real->real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)3)
    ((real_of_num:num->real)2))
    ((real_of_num:num->real)((ISQRT:num->num) (n:num))))
    ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)20))) [32]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [PSI_UBOUND_3_2]),2,4,31;
    ?(y:real).
    (real_le:real->real->bool) ((psi:num->real) ((ISQRT:num->num) (n:num)))
    (y:real) /\
    (real_le:real->real->bool) (y:real)
    ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)20))) [33]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "&3 / &2 * &(ISQRT n)")),2,4,32;
    (real_le:real->real->bool) ((psi:num->real) ((ISQRT:num->num) (n:num)))
    ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)20))) [34]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),2,4,33;
    (real_le:real->real->bool) ((psi:num->real) ((ISQRT:num->num) (n:num)))
    ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_mul:real->real->real)
    ((real_sub:real->real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)3)
    ((real_inv:real->real) ((real_of_num:num->real)5)))
    ((real_mul:real->real->real) ((real_of_num:num->real)1)
    ((real_inv:real->real) ((real_of_num:num->real)2))))
    ((real_inv:real->real) ((real_of_num:num->real)2)))) [35]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),2,4,34;
    (real_le:real->real->bool) ((psi:num->real) ((ISQRT:num->num) (n:num)))
    ((real_div:real->real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_sub:real->real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)3)
    ((real_of_num:num->real)5))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2))))
    ((real_of_num:num->real)2)) [36]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [real_div; GSYM REAL_MUL_ASSOC]),2,4,35;
    (real_le:real->real->bool)
    ((real_mul:real->real->real) ((psi:num->real) ((ISQRT:num->num) (n:num)))
    ((real_of_num:num->real)2))
    ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_sub:real->real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)3)
    ((real_of_num:num->real)5))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2)))) [37]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [GSYM REAL_LE_RDIV_EQ; REAL_OF_NUM_LT; ARITH]),2,4,36;
    (real_le:real->real->bool)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((psi:num->real) ((ISQRT:num->num) (n:num))))
    ((real_mul:real->real->real)
    ((real_sub:real->real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)3)
    ((real_of_num:num->real)5))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2)))
    ((real_of_num:num->real)(n:num))) [38]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [REAL_MUL_SYM]),2,4,37;
    (real_le:real->real->bool)
    ((real_mul:real->real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)3)
    ((real_of_num:num->real)5))
    ((real_of_num:num->real)(n:num)))
    ((psi:num->real) (n:num))
    ==> (real_le:real->real->bool) ((psi:num->real) (n:num))
    ((real_add:real->real->real) ((theta:num->real) (n:num))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((psi:num->real) ((ISQRT:num->num) (n:num)))))
    ==> (real_le:real->real->bool)
    ((real_mul:real->real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2))
    ((real_of_num:num->real)(n:num)))
    ((theta:num->real) (n:num)) [39]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term
        "d <= (a - b) * n ==> a * n <= ps ==> ps <= th + d ==> b * n <= th"))),2,4,38;
    (4 <= (n:num)
    ==> (real_le:real->real->bool)
    ((real_mul:real->real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)3)
    ((real_of_num:num->real)5))
    ((real_of_num:num->real)(n:num)))
    ((psi:num->real) (n:num)))
    ==> (real_le:real->real->bool) ((psi:num->real) (n:num))
    ((real_add:real->real->real) ((theta:num->real) (n:num))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((psi:num->real) ((ISQRT:num->num) (n:num)))))
    ==> (real_le:real->real->bool)
    ((real_mul:real->real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2))
    ((real_of_num:num->real)(n:num)))
    ((theta:num->real) (n:num)) [40]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "n >= 900 ==> 4 <= n")]),2,4,39;
    (real_le:real->real->bool) ((psi:num->real) (n:num))
    ((real_add:real->real->real) ((theta:num->real) (n:num))
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((psi:num->real) ((ISQRT:num->num) (n:num)))))
    ==> (real_le:real->real->bool)
    ((real_mul:real->real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2))
    ((real_of_num:num->real)(n:num)))
    ((theta:num->real) (n:num)) [41]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (SPEC (parse_term "n:num") PSI_LBOUND_3_5)),2,4,40;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (CONJUNCT2 (SPEC (parse_term "n:num") PSI_THETA))),2,4,41;
  ~((n:num) >= 900)
  ==> (real_le:real->real->bool)
      ((real_mul:real->real->real)
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2))
      ((real_of_num:num->real)(n:num)))
      ((theta:num->real) (n:num)) [42]
  proof
    assume ~((n:num) >= 900) [43];
    (n:num) < 413
    ==> (real_le:real->real->bool)
    ((real_mul:real->real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2))
    ((real_of_num:num->real)(n:num)))
    ((theta:num->real) (n:num)) [44]
    proof
      assume (n:num) < 413 [45];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (exec_tactic "let lemma =\n  prove\n    ((parse_term \"a <= b /\\\\ b <= l /\\\\ rest ==> a <= l /\\\\ b <= l /\\\\ rest\"),\n      (MESON_TAC [REAL_LE_TRANS]))\nand tac = time (CONV_TAC (thenc_ (RAND_CONV LN_N2_CONV) REALCALC_REL_CONV)) in\nthen_\n  (then_\n     (then_\n        (then_\n           (then_\n              (then_\n                 (then_\n                    (then_\n                       (then_ (UNDISCH_TAC (parse_term \"5 <= n\"))\n                          (UNDISCH_TAC (parse_term \"n < 413\")))\n                       (SPEC_TAC ((parse_term \"n:num\"), (parse_term \"n:num\"))))\n                    (POP_ASSUM_LIST (K ALL_TAC)))\n                 (CONV_TAC EXPAND_CASES_CONV)) (CONV_TAC NUM_REDUCE_CONV))\n           (REWRITE_TAC (THETA_LIST 412))) (REWRITE_TAC [LN_1; ARITH]))\n     (CONV_TAC REAL_RAT_REDUCE_CONV))\n  (REPEAT\n     (orelse_\n        (orelse_\n           (then_\n              (then_ (MATCH_MP_TAC lemma)\n                 (CONV_TAC (LAND_CONV REAL_RAT_REDUCE_CONV)))\n              (GEN_REWRITE_TAC I [TAUT (parse_term \"T /\\\\ a <=> a\")]))\n           (thenl_ CONJ_TAC [then_ tac NO_TAC; ALL_TAC])) tac))"),2,43,45;
    ~((n:num) < 413)
    ==> (real_le:real->real->bool)
    ((real_mul:real->real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2))
    ((real_of_num:num->real)(n:num)))
    ((theta:num->real) (n:num)) [46]
    proof
      assume ~((n:num) < 413) [47];
      ~((n:num) >= 900) ==> (n:num) <= 900 [48]
        by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),2,47;
      (n:num) <= 900 [49]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(n >= 900)")),2,43,47,48;
      (ISQRT:num->num) (n:num) EXP (SUC:num->num) 1 <= (n:num) /\
      (n:num) <= 30 EXP (SUC:num->num) 1 [50]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ARITH; ISQRT_WORKS]),2,43,47,49;
      ?(n':num).
          (ISQRT:num->num) (n:num) EXP (SUC:num->num) 1 <= (n':num) /\
          (n':num) <= 30 EXP (SUC:num->num) 1 [51]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "n:num")),2,43,47,50;
      (ISQRT:num->num) (n:num) EXP (SUC:num->num) 1 <=
      30 EXP (SUC:num->num) 1 [52]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC LE_TRANS),2,43,47,51;
      (ISQRT:num->num) (n:num) EXP (SUC:num->num) 1 <=
      30 EXP (SUC:num->num) 1
      ==> (ISQRT:num->num) (n:num) <= 30 [53]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [EXP_MONO_LE; NOT_SUC]),2,43,47;
      (ISQRT:num->num) (n:num) <= 30 [54]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(ISQRT n) EXP (SUC 1) <= 30 EXP (SUC 1)") MP_TAC),2,43,47,52,53;
      (real_le:real->real->bool)
      ((psi:num->real) ((ISQRT:num->num) (n:num)))
      ((real_mul:real->real->real)
       ((real_div:real->real->real) ((real_of_num:num->real)65)
       ((real_of_num:num->real)64))
      ((real_of_num:num->real)((ISQRT:num->num) (n:num)))) [55]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC PSI_UBOUND_30),2,43,47,54;
      (real_le:real->real->bool)
      ((real_pow:real->num->real)
       ((real_of_num:num->real)((ISQRT:num->num) (n:num)))
      2)
      ((real_of_num:num->real)(n:num)) [56]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [REAL_OF_NUM_POW; REAL_OF_NUM_LE; ISQRT_WORKS]),2,43,47;
      ~((n:num) < 413) ==> 413 <= (n:num) [57]
        by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),2,43;
      413 <= (n:num) [58]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(n < 413)")),2,43,47,57;
      (real_le:real->real->bool) ((real_of_num:num->real)413)
      ((real_of_num:num->real)(n:num)) [59]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_LE]),2,43,47,58;
      (real_le:real->real->bool)
      ((real_div:real->real->real) ((real_of_num:num->real)105625)
      ((real_of_num:num->real)256))
      ((real_of_num:num->real)413) /\
      (real_le:real->real->bool) ((real_of_num:num->real)413)
      ((real_of_num:num->real)(n:num)) [60]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),2,43,47,59;
      ?(y:real).
          (real_le:real->real->bool)
          ((real_div:real->real->real) ((real_of_num:num->real)105625)
          ((real_of_num:num->real)256))
          (y:real) /\
          (real_le:real->real->bool) (y:real)
          ((real_of_num:num->real)(n:num)) [61]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "&413")),2,43,47,60;
      (real_le:real->real->bool)
      ((real_div:real->real->real) ((real_of_num:num->real)105625)
      ((real_of_num:num->real)256))
      ((real_of_num:num->real)(n:num)) [62]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),2,43,47,61;
      (real_le:real->real->bool)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_div:real->real->real) ((real_of_num:num->real)256)
      ((real_of_num:num->real)105625)))
      ((real_of_num:num->real)(n:num)) [63]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),2,43,47,62;
      (real_le:real->real->bool) ((real_of_num:num->real)1)
      ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_div:real->real->real) ((real_of_num:num->real)256)
      ((real_of_num:num->real)105625))) [64]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [GSYM REAL_LE_LDIV_EQ; REAL_LT_DIV; REAL_OF_NUM_LT; ARITH]),2,43,47,63;
      (real_le:real->real->bool) ((real_of_num:num->real)1)
      ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_mul:real->real->real)
       ((real_div:real->real->real) ((real_of_num:num->real)16)
       ((real_of_num:num->real)325))
      ((real_div:real->real->real) ((real_of_num:num->real)16)
      ((real_of_num:num->real)325)))) [65]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),2,43,47,64;
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_of_num:num->real)(n:num)) /\
      (real_le:real->real->bool) ((real_of_num:num->real)1)
      ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_mul:real->real->real)
       ((real_div:real->real->real) ((real_of_num:num->real)16)
       ((real_of_num:num->real)325))
      ((real_div:real->real->real) ((real_of_num:num->real)16)
      ((real_of_num:num->real)325)))) [66]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_POS]),2,43,47,65;
      (real_le:real->real->bool)
      ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)1))
      ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_mul:real->real->real)
       ((real_div:real->real->real) ((real_of_num:num->real)16)
       ((real_of_num:num->real)325))
      ((real_div:real->real->real) ((real_of_num:num->real)16)
      ((real_of_num:num->real)325))))) [67]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_LMUL),2,43,47,66;
      (real_le:real->real->bool) ((real_of_num:num->real)(n:num))
      ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_mul:real->real->real)
       ((real_div:real->real->real) ((real_of_num:num->real)16)
       ((real_of_num:num->real)325))
      ((real_div:real->real->real) ((real_of_num:num->real)16)
      ((real_of_num:num->real)325))))) [68]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID]),2,43,47,67;
      (real_le:real->real->bool) ((real_of_num:num->real)(n:num))
      ((real_pow:real->num->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_div:real->real->real) ((real_of_num:num->real)16)
       ((real_of_num:num->real)325)))
      2) [69]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC
  [REAL_POW_2; REAL_ARITH (parse_term "(a * b) * (a * b) = a * a * b * b")]),2,43,47,68;
      (real_le:real->real->bool)
      ((real_pow:real->num->real)
       ((real_of_num:num->real)((ISQRT:num->num) (n:num)))
      2)
      ((real_of_num:num->real)(n:num)) /\
      (real_le:real->real->bool) ((real_of_num:num->real)(n:num))
      ((real_pow:real->num->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_div:real->real->real) ((real_of_num:num->real)16)
       ((real_of_num:num->real)325)))
      2) [70]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),2,43,47,56,69;
      ?(y:real).
          (real_le:real->real->bool)
          ((real_pow:real->num->real)
           ((real_of_num:num->real)((ISQRT:num->num) (n:num)))
          2)
          (y:real) /\
          (real_le:real->real->bool) (y:real)
          ((real_pow:real->num->real)
           ((real_mul:real->real->real)
            ((real_of_num:num->real)(n:num))
           ((real_div:real->real->real) ((real_of_num:num->real)16)
           ((real_of_num:num->real)325)))
          2) [71]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "&n")),2,43,47,70;
      (real_le:real->real->bool)
      ((real_pow:real->num->real)
       ((real_of_num:num->real)((ISQRT:num->num) (n:num)))
      2)
      ((real_pow:real->num->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_div:real->real->real) ((real_of_num:num->real)16)
       ((real_of_num:num->real)325)))
      2) [72]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),2,43,47,71;
      (real_lt:real->real->bool)
      ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_div:real->real->real) ((real_of_num:num->real)16)
      ((real_of_num:num->real)325)))
      ((real_of_num:num->real)((ISQRT:num->num) (n:num)))
      ==> (real_lt:real->real->bool)
          ((real_pow:real->num->real)
           ((real_mul:real->real->real)
            ((real_of_num:num->real)(n:num))
           ((real_div:real->real->real) ((real_of_num:num->real)16)
           ((real_of_num:num->real)325)))
          2)
          ((real_pow:real->num->real)
           ((real_of_num:num->real)((ISQRT:num->num) (n:num)))
          2) [73]
      proof
        assume (real_lt:real->real->bool)
               ((real_mul:real->real->real)
                ((real_of_num:num->real)(n:num))
               ((real_div:real->real->real) ((real_of_num:num->real)16)
               ((real_of_num:num->real)325)))
               ((real_of_num:num->real)((ISQRT:num->num) (n:num))) [74];
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_div:real->real->real) ((real_of_num:num->real)16)
        ((real_of_num:num->real)325)) [75]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (CONV_TAC REAL_RAT_REDUCE_CONV),2,43,47,74;
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_of_num:num->real)(n:num)) /\
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_div:real->real->real) ((real_of_num:num->real)16)
        ((real_of_num:num->real)325)) [76]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [REAL_POS]),2,43,47,74,75;
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_div:real->real->real) ((real_of_num:num->real)16)
        ((real_of_num:num->real)325))) [77]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL),2,43,47,74,76;
        ~(2 = 0) /\
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_div:real->real->real) ((real_of_num:num->real)16)
        ((real_of_num:num->real)325))) [78]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (CONV_TAC NUM_REDUCE_CONV),2,43,47,74,77;
        ~(2 = 0) /\
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_div:real->real->real) ((real_of_num:num->real)16)
        ((real_of_num:num->real)325))) /\
        (real_lt:real->real->bool)
        ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_div:real->real->real) ((real_of_num:num->real)16)
        ((real_of_num:num->real)325)))
        ((real_of_num:num->real)((ISQRT:num->num) (n:num))) [79]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),2,43,47,74,78;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_POW_LT2),2,43,47,74,79;
      ~(real_le:real->real->bool)
       ((real_of_num:num->real)((ISQRT:num->num) (n:num)))
       ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_div:real->real->real) ((real_of_num:num->real)16)
       ((real_of_num:num->real)325)))
      ==> ~(real_le:real->real->bool)
           ((real_pow:real->num->real)
            ((real_of_num:num->real)((ISQRT:num->num) (n:num)))
           2)
           ((real_pow:real->num->real)
            ((real_mul:real->real->real)
             ((real_of_num:num->real)(n:num))
            ((real_div:real->real->real) ((real_of_num:num->real)16)
            ((real_of_num:num->real)325)))
           2) [80]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_NOT_LE]),2,43,47,73;
      (real_le:real->real->bool)
      ((real_pow:real->num->real)
       ((real_of_num:num->real)((ISQRT:num->num) (n:num)))
      2)
      ((real_pow:real->num->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_div:real->real->real) ((real_of_num:num->real)16)
       ((real_of_num:num->real)325)))
      2)
      ==> (real_le:real->real->bool)
          ((real_of_num:num->real)((ISQRT:num->num) (n:num)))
          ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
          ((real_div:real->real->real) ((real_of_num:num->real)16)
          ((real_of_num:num->real)325))) [81]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM]),2,43,47,80;
      (real_le:real->real->bool)
      ((real_of_num:num->real)((ISQRT:num->num) (n:num)))
      ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_div:real->real->real) ((real_of_num:num->real)16)
      ((real_of_num:num->real)325))) [82] by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "&(ISQRT n) pow 2 <= (&n * &16 / &325) pow 2")
  MP_TAC),2,43,47,72,81;
      (real_le:real->real->bool)
      ((real_of_num:num->real)((ISQRT:num->num) (n:num)))
      ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_mul:real->real->real) ((real_of_num:num->real)1)
      ((real_mul:real->real->real)
       ((real_inv:real->real) ((real_of_num:num->real)20))
      ((real_inv:real->real)
      ((real_mul:real->real->real) ((real_of_num:num->real)65)
      ((real_inv:real->real) ((real_of_num:num->real)64))))))) [83]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),2,43,47,82;
      (real_le:real->real->bool)
      ((real_of_num:num->real)((ISQRT:num->num) (n:num)))
      ((real_div:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)20)))
      ((real_div:real->real->real) ((real_of_num:num->real)65)
      ((real_of_num:num->real)64))) [84]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [real_div; GSYM REAL_MUL_ASSOC]),2,43,47,83;
      (real_le:real->real->bool)
      ((real_mul:real->real->real)
       ((real_of_num:num->real)((ISQRT:num->num) (n:num)))
      ((real_div:real->real->real) ((real_of_num:num->real)65)
      ((real_of_num:num->real)64)))
      ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)20))) [85]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [GSYM REAL_LE_RDIV_EQ; REAL_LT_DIV; REAL_OF_NUM_LT; ARITH]),2,43,47,84;
      (real_le:real->real->bool)
      ((real_mul:real->real->real)
       ((real_div:real->real->real) ((real_of_num:num->real)65)
       ((real_of_num:num->real)64))
      ((real_of_num:num->real)((ISQRT:num->num) (n:num))))
      ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)20))) [86]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM]),2,43,47,85;
      (real_le:real->real->bool)
      ((psi:num->real) ((ISQRT:num->num) (n:num)))
      ((real_mul:real->real->real)
       ((real_div:real->real->real) ((real_of_num:num->real)65)
       ((real_of_num:num->real)64))
      ((real_of_num:num->real)((ISQRT:num->num) (n:num)))) /\
      (real_le:real->real->bool)
      ((real_mul:real->real->real)
       ((real_div:real->real->real) ((real_of_num:num->real)65)
       ((real_of_num:num->real)64))
      ((real_of_num:num->real)((ISQRT:num->num) (n:num))))
      ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)20))) [87]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),2,43,47,55,86;
      ?(y:real).
          (real_le:real->real->bool)
          ((psi:num->real) ((ISQRT:num->num) (n:num)))
          (y:real) /\
          (real_le:real->real->bool) (y:real)
          ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)20))) [88]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "&65 / &64 * &(ISQRT n)")),2,43,47,87;
      (real_le:real->real->bool)
      ((psi:num->real) ((ISQRT:num->num) (n:num)))
      ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)20))) [89]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),2,43,47,88;
      (real_le:real->real->bool)
      ((psi:num->real) ((ISQRT:num->num) (n:num)))
      ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_mul:real->real->real)
       ((real_sub:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)3)
        ((real_inv:real->real) ((real_of_num:num->real)5)))
       ((real_mul:real->real->real) ((real_of_num:num->real)1)
       ((real_inv:real->real) ((real_of_num:num->real)2))))
      ((real_inv:real->real) ((real_of_num:num->real)2)))) [90]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),2,43,47,89;
      (real_le:real->real->bool)
      ((psi:num->real) ((ISQRT:num->num) (n:num)))
      ((real_div:real->real->real)
       ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
       ((real_sub:real->real->real)
        ((real_div:real->real->real) ((real_of_num:num->real)3)
        ((real_of_num:num->real)5))
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2))))
      ((real_of_num:num->real)2)) [91]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [real_div; GSYM REAL_MUL_ASSOC]),2,43,47,90;
      (real_le:real->real->bool)
      ((real_mul:real->real->real)
       ((psi:num->real) ((ISQRT:num->num) (n:num)))
      ((real_of_num:num->real)2))
      ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_sub:real->real->real)
       ((real_div:real->real->real) ((real_of_num:num->real)3)
       ((real_of_num:num->real)5))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2)))) [92]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [GSYM REAL_LE_RDIV_EQ; REAL_OF_NUM_LT; ARITH]),2,43,47,91;
      (real_le:real->real->bool)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((psi:num->real) ((ISQRT:num->num) (n:num))))
      ((real_mul:real->real->real)
       ((real_sub:real->real->real)
        ((real_div:real->real->real) ((real_of_num:num->real)3)
        ((real_of_num:num->real)5))
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)2)))
      ((real_of_num:num->real)(n:num))) [93]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_MUL_SYM]),2,43,47,92;
      (real_le:real->real->bool)
      ((real_mul:real->real->real)
       ((real_div:real->real->real) ((real_of_num:num->real)3)
       ((real_of_num:num->real)5))
      ((real_of_num:num->real)(n:num)))
      ((psi:num->real) (n:num))
      ==> (real_le:real->real->bool) ((psi:num->real) (n:num))
          ((real_add:real->real->real) ((theta:num->real) (n:num))
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((psi:num->real) ((ISQRT:num->num) (n:num)))))
      ==> (real_le:real->real->bool)
          ((real_mul:real->real->real)
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)2))
          ((real_of_num:num->real)(n:num)))
          ((theta:num->real) (n:num)) [94]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term
        "d <= (a - b) * n ==> a * n <= ps ==> ps <= th + d ==> b * n <= th"))),2,43,47,93;
      (4 <= (n:num)
       ==> (real_le:real->real->bool)
           ((real_mul:real->real->real)
            ((real_div:real->real->real) ((real_of_num:num->real)3)
            ((real_of_num:num->real)5))
           ((real_of_num:num->real)(n:num)))
           ((psi:num->real) (n:num)))
      ==> (real_le:real->real->bool) ((psi:num->real) (n:num))
          ((real_add:real->real->real) ((theta:num->real) (n:num))
          ((real_mul:real->real->real) ((real_of_num:num->real)2)
          ((psi:num->real) ((ISQRT:num->num) (n:num)))))
      ==> (real_le:real->real->bool)
          ((real_mul:real->real->real)
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)2))
          ((real_of_num:num->real)(n:num)))
          ((theta:num->real) (n:num)) [95]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "5 <= n ==> 4 <= n")]),2,43,47,94;
      (real_le:real->real->bool) ((psi:num->real) (n:num))
      ((real_add:real->real->real) ((theta:num->real) (n:num))
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((psi:num->real) ((ISQRT:num->num) (n:num)))))
      ==> (real_le:real->real->bool)
          ((real_mul:real->real->real)
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)2))
          ((real_of_num:num->real)(n:num)))
          ((theta:num->real) (n:num)) [96]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (SPEC (parse_term "n:num") PSI_LBOUND_3_5)),2,43,47,95;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (CONJUNCT2 (SPEC (parse_term "n:num") PSI_THETA))),2,43,47,96;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "n < 413")),2,43,44,46;
qed
  by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "n >= 900")),2,3,42;
|miz}));;

(* ========================================================================= *)
(* Tighten the bounds on weak PNT to get the Bertrand conjecture.            *)
(* ========================================================================= *)

let FLOOR_POS = Miz3_inline.prove
 (`!x. &0 <= x ==> &0 <= floor x`,
  ("@binding:100/bertrand.ml:2022:4:FLOOR_POS:0", {miz|forall x. &0 <= x ==> &0 <= floor x
proof
  let x be real;
  assume &0 <= x [hyp];
  cases;
  suppose x < &1 [case_hyp];
  qed by ASM_MESON_TAC [FLOOR_EQ_0; REAL_LE_REFL], hyp, case_hyp;
  suppose ~(x < &1) [case_hyp2];
    ~(x < &1) ==> x < floor x + &1 ==> &0 <= floor x [sufficient2] by REAL_ARITH_TAC, hyp;
    x < floor x + &1 ==> &0 <= floor x [sufficient] by MATCH_MP_TAC, sufficient2, case_hyp2;
  qed by MP_TAC (last (CONJUNCTS (SPEC `x:real` FLOOR))), hyp, case_hyp2, sufficient;
end;
|miz}));;

let FLOOR_NUM_EXISTS = Miz3_inline.prove
 (`!x. &0 <= x ==> ?k. floor x = &k`,
  ("@binding:100/bertrand.ml:2029:4:FLOOR_NUM_EXISTS:0", {miz|forall x. &0 <= x ==> (exists k. floor x = &k)
proof
  let x be real;
  assume &0 <= x [hyp];
  integer (floor x) ==> (exists k. floor x = &k) [sufficient] by (REWRITE_TAC [integer] THEN ASM_MESON_TAC [FLOOR_POS; REAL_ARITH `&0 <= x ==> (abs x = x)`]), hyp;
qed by MP_TAC (CONJUNCT1 (SPEC `x:real` FLOOR)), hyp, sufficient;
|miz}));;

let FLOOR_DIV_INTERVAL = Miz3_inline.prove
 (`!n d k. ~(d = 0)
           ==> ((floor(&n / &d) = &k) =
                  if k = 0 then &n < &d
                  else &n / &(k + 1) < &d /\ &d <= &n / &k)`,
  ("@binding:100/bertrand.ml:2035:4:FLOOR_DIV_INTERVAL:0", {miz|!n d k. (~(d = 0)
==> (floor (&n / &d) = &k <=>
     (if k = 0 then &n < &d else &n / &(k + 1) < &d /\ &d <= &n / &k)))
proof
  let n d k be num;
  assume ~(d = 0) [hyp];
  cases;
  suppose k = 0 [case_hyp];
    &0 * &d <= &n /\ &n < &1 * &d <=> n < d [sufficient2] by ASM_REWRITE_TAC [REAL_MUL_LZERO; REAL_POS; REAL_MUL_LID; REAL_OF_NUM_LT];
    &0 <= &n / &d /\ &n / &d < &1 <=> &n < &d [sufficient] by ASM_SIMP_TAC
      [REAL_LE_RDIV_EQ;
      REAL_LT_LDIV_EQ;
      REAL_OF_NUM_LT;
      ARITH_RULE `0 < d <=> ~(d = 0)`], hyp, case_hyp, sufficient2;
  qed by ASM_REWRITE_TAC [FLOOR_EQ_0], hyp, case_hyp, sufficient;
  suppose ~(k = 0) [case_hyp2];
    &k * &d <= &n /\ &n < (&k + &1) * &d <=>
    &n < &d * &(k + 1) /\ &d * &k <= &n [sufficient4] by REWRITE_TAC [REAL_MUL_AC; CONJ_ACI; REAL_OF_NUM_ADD];
    &k <= &n / &d /\ &n / &d < &k + &1 <=>
    (if k = 0 then &n < &d else &n / &(k + 1) < &d /\ &d <= &n / &k) [sufficient3] by ASM_SIMP_TAC
      [REAL_LE_RDIV_EQ;
      REAL_LT_LDIV_EQ;
      REAL_OF_NUM_LT;
      ARITH_RULE `0 < d <=> ~(d = 0)`;
      ARITH_RULE `0 < k + 1`], hyp, case_hyp2, sufficient4;
  qed by REWRITE_TAC [GSYM FLOOR_UNIQUE; INTEGER_CLOSED], sufficient3;
end;
|miz}));;

let FLOOR_DIV_EXISTS = Miz3_inline.prove
 (`!n d. ~(d = 0)
         ==> ?k. (floor(&n / &d) = &k) /\
                 d * k <= n /\ n < d * (k + 1)`,
  ("@binding:100/bertrand.ml:2051:4:FLOOR_DIV_EXISTS:0", {miz|!n d. (~(d = 0)
==> (exists k. floor (&n / &d) = &k /\ d * k <= n /\ n < d * (k + 1)))
proof
  let n d be num;
  assume ~(d = 0) [hyp];
  exists k. floor (&n / &d) = &k [first] by ASM_SIMP_TAC [FLOOR_NUM_EXISTS; REAL_LE_DIV; REAL_POS];
  (exists k. floor (&n / &d) = &k)
  ==> (exists k. floor (&n / &d) = &k /\ d * k <= n /\ n < d * (k + 1)) [second]
  proof
    forall k.
        floor (&n / &d) = &k
        ==> floor (&n / &d) = &k /\ d * k <= n /\ n < d * (k + 1) [sufficient]
    proof
      let k be num;
      (if k = 0 then &n < &d else &n / &(k + 1) < &d /\ &d <= &n / &k)
      ==> d * k <= n /\ n < d * (k + 1) [sufficient3]
      proof
        cases;
        suppose k = 0 [case_hyp];
        qed by ASM_REWRITE_TAC [MULT_CLAUSES; LE_0; ADD_CLAUSES; REAL_OF_NUM_LT], case_hyp;
        suppose ~(k = 0) [case_hyp2];
          &n < &d * &(k + 1) /\ &d * &k <= &n ==> d * k <= n /\ n < d * (k + 1) [sufficient4] by REWRITE_TAC [REAL_OF_NUM_MUL; REAL_OF_NUM_LT; REAL_OF_NUM_LE; CONJ_ACI];
          &n / &(k + 1) < &d /\ &d <= &n / &k ==> d * k <= n /\ n < d * (k + 1) [reduced] by ASM_SIMP_TAC
            [REAL_LT_LDIV_EQ;
            REAL_LE_RDIV_EQ;
            REAL_OF_NUM_LT;
            ARITH_RULE `0 < k + 1 /\ (~(k = 0) ==> 0 < k)`], hyp, case_hyp2, sufficient4;
        qed by REWRITE_TAC, case_hyp2, reduced;
      end;
      floor (&n / &d) = &k ==> d * k <= n /\ n < d * (k + 1) [sufficient2] by ASM_SIMP_TAC [FLOOR_DIV_INTERVAL], hyp, sufficient3;
    qed by SIMP_TAC [], hyp, sufficient2;
  qed by MATCH_MP_TAC MONO_EXISTS, sufficient;
qed by SUBGOAL_THEN `?k. floor (&n / &d) = &k` MP_TAC, hyp, first, second;
|miz}));;

let FLOOR_HALF_INTERVAL = Miz3_inline.prove
 (`!n d. ~(d = 0)
         ==> (floor (&n / &d) - &2 * floor (&(n DIV 2) / &d) =
                if ?k. ODD k /\ n DIV (k + 1) < d /\ d <= n DIV k
                then &1 else &0)`,
  ("@binding:100/bertrand.ml:2067:4:FLOOR_HALF_INTERVAL:0", {miz|!n d.
    ~(d = 0)
    ==> real_sub (floor (real_div (real_of_num n) (real_of_num d)))
        (real_mul (real_of_num 2)
        (floor (real_div (real_of_num (n DIV 2)) (real_of_num d)))) =
        (if ?k. ODD k /\ n DIV (k + 1) < d /\ d <= n DIV k
         then (real_of_num 1)
         else (real_of_num 0)) [1]
proof
  !d n.
      ~(d = 0)
      ==> real_sub (floor (real_div (real_of_num n) (real_of_num d)))
          (real_mul (real_of_num 2)
          (floor (real_div (real_of_num (n DIV 2)) (real_of_num d)))) =
          (if ?k. ODD k /\ n DIV (k + 1) < d /\ d <= n DIV k
           then (real_of_num 1)
           else (real_of_num 0)) [2]
  proof
    let d n be num;
    assume ~(d = 0) [3];
    !k1.
    n DIV 2 < d * (k1 + 1)
    ==> d * k1 <= n DIV 2
    ==> (?k.
       floor (real_div (real_of_num n) (real_of_num d)) =
       (real_of_num k) /\
       d * k <= n /\
       n < d * (k + 1))
    ==> real_sub (floor (real_div (real_of_num n) (real_of_num d)))
    (real_mul (real_of_num 2) (real_of_num k1)) =
    (if ?k. ODD k /\ n DIV (k + 1) < d /\ d <= n DIV k
     then (real_of_num 1)
     else (real_of_num 0)) [4]
    proof
      let k1 be num;
      assume n DIV 2 < d * (k1 + 1) [5];
      assume d * k1 <= n DIV 2 [6];
      !k2.
          n < d * (k2 + 1)
          ==> d * k2 <= n
          ==> real_sub (real_of_num k2)
              (real_mul (real_of_num 2) (real_of_num k1)) =
              (if ?k. ODD k /\ n DIV (k + 1) < d /\ d <= n DIV k
               then (real_of_num 1)
               else (real_of_num 0)) [7]
      proof
        let k2 be num;
        assume n < d * (k2 + 1) [8];
        assume d * k2 <= n [9];
        2 * d * k1 <= n
        ==> n < 2 * d * (k1 + 1)
        ==> real_sub (real_of_num k2)
            (real_mul (real_of_num 2) (real_of_num k1)) =
            (if ?k. ODD k /\ n < (k + 1) * d /\ k * d <= n
             then (real_of_num 1)
             else (real_of_num 0)) [10]
        proof
          assume 2 * d * k1 <= n [11];
          n < 2 * d * (k1 + 1)
          ==> real_sub (real_of_num k2)
              (real_mul (real_of_num 2) (real_of_num k1)) =
              (if ?k. ODD k /\ n < (k + 1) * d /\ k * d <= n
               then (real_of_num 1)
               else (real_of_num 0)) [12]
          proof
            assume n < 2 * d * (k1 + 1) [13];
            d * 2 * k1 < d * (k2 + 1) /\ d * k2 < d * 2 * (k1 + 1) [14]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [LET_TRANS; MULT_AC]),3,9,8,11,13;
            n < 2 * d * (k1 + 1)
            ==> 2 * d * k1 <= n
            ==> n < d * (2 * k1 + 1)
            ==> d * 2 * k1 <= n
            ==> real_sub (real_of_num (2 * k1))
                (real_mul (real_of_num 2) (real_of_num k1)) =
                (if ?k. ODD k /\ n < (k + 1) * d /\ k * d <= n
                 then (real_of_num 1)
                 else (real_of_num 0)) [15]
            proof
              assume n < 2 * d * (k1 + 1) [16];
              assume 2 * d * k1 <= n [17];
              assume n < d * (2 * k1 + 1) [18];
              assume d * 2 * k1 <= n [19];
              (?k. ODD k /\ n < (k + 1) * d /\ k * d <= n)
              ==> (real_of_num 0) = (real_of_num 1) [20]
              proof
                assume ?k. ODD k /\ n < (k + 1) * d /\ k * d <= n [21];
                !k. ODD k /\ n < (k + 1) * d /\ k * d <= n ==> F [22]
                proof
                  let k be num;
                  k * d <= n ==> n < (k + 1) * d ==> ODD k ==> F [23]
                  proof
                    assume k * d <= n [24];
                    assume n < (k + 1) * d [25];
                    !k3.
                        (2 * k3 + 1) * d <= n
                        ==> n < ((2 * k3 + 1) + 1) * d
                        ==> F [26]
                    proof
                      let k3 be num;
                      assume (2 * k3 + 1) * d <= n [27];
                      assume n < ((2 * k3 + 1) + 1) * d [28];
                      d * 2 * k1 < d * ((2 * k3 + 1) + 1) /\
                      d * (2 * k3 + 1) < d * 2 * (k1 + 1) [29]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [LET_TRANS; MULT_AC]),3,19,18,17,16,28,27;
                      (2 * k1 + 1) * d <= n
                      ==> n < ((2 * k1 + 1) + 1) * d
                      ==> F [30]
                      proof
                        assume (2 * k1 + 1) * d <= n [31];
                        assume n < ((2 * k1 + 1) + 1) * d [32];
                        (2 * k1 + 1) * d <= n /\
                        n < ((2 * k1 + 1) + 1) * d /\
                        n < 2 * d * (k1 + 1) /\
                        2 * d * k1 <= n /\
                        n < d * (2 * k1 + 1) /\
                        d * 2 * k1 <= n /\
                        ~(d = 0)
                        ==> F [33] from ARITH_TAC;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),3,19,18,17,16,32,31,33;
                      ~(2 * k1 < (2 * k3 + 1) + 1 /\
                        2 * k3 + 1 < 2 * (k1 + 1)) [34]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) SUBST_ALL_TAC
     (MATCH_MP
        (ARITH_RULE
           (parse_term
              "2 * k1 < (2 * k3 + 1) + 1 /\\ 2 * k3 + 1 < 2 * (k1 + 1)\n    ==> (k3 = k1)"))))),3,19,18,17,16,28,27,30;
                      d * 2 * k1 < d * ((2 * k3 + 1) + 1) /\
                      d * (2 * k3 + 1) < d * 2 * (k1 + 1)
                      ==> F [35]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LT_MULT_LCANCEL]),3,19,18,17,16,28,27,34;
                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "d * 2 * k1 < d * ((2 * k3 + 1) + 1) /\\\n                d * (2 * k3 + 1) < d * 2 * (k1 + 1)")
  MP_TAC),3,19,18,17,16,28,27,29,35;
                    ~(?m. k = 2 * m + 1) [36]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "k3:num") SUBST_ALL_TAC)),3,19,18,17,16,25,24,26;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ODD_EXISTS; ADD1]),3,19,18,17,16,25,24,36;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)),3,19,18,17,16,23;
                F [37]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (X_CHOOSE_THEN (parse_term "k:num") MP_TAC)),3,19,18,17,16,21,22;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_OF_NUM_EQ; ARITH_EQ]),3,19,18,17,16,21,37;
              ~(?k. ODD k /\ n < (k + 1) * d /\ k * d <= n)
              ==> (real_of_num 0) = (real_of_num 0) [38]
              proof
                assume ~(?k. ODD k /\ n < (k + 1) * d /\ k * d <= n) [39];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [REAL_OF_NUM_EQ; ARITH_EQ]),3,19,18,17,16,39;
              (real_of_num 0) =
              (if ?k. ODD k /\ n < (k + 1) * d /\ k * d <= n
               then (real_of_num 1)
               else (real_of_num 0)) [40]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (COND_CASES_TAC),3,19,18,17,16,20,38;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL; REAL_ADD_SUB; REAL_SUB_REFL]),3,19,18,17,16,40;
            n < 2 * d * (k1 + 1)
            ==> 2 * d * k1 <= n
            ==> n < d * ((2 * k1 + 1) + 1)
            ==> d * (2 * k1 + 1) <= n
            ==> real_sub (real_of_num (2 * k1 + 1))
                (real_mul (real_of_num 2) (real_of_num k1)) =
                (if ?k. ODD k /\ n < (k + 1) * d /\ k * d <= n
                 then (real_of_num 1)
                 else (real_of_num 0)) [41]
            proof
              assume n < 2 * d * (k1 + 1) [42];
              assume 2 * d * k1 <= n [43];
              assume n < d * ((2 * k1 + 1) + 1) [44];
              assume d * (2 * k1 + 1) <= n [45];
              (?k. ODD k /\ n < (k + 1) * d /\ k * d <= n)
              ==> (real_of_num 1) = (real_of_num 1) [46]
              proof
                assume ?k. ODD k /\ n < (k + 1) * d /\ k * d <= n [47];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [REAL_OF_NUM_EQ; ARITH_EQ]),3,45,44,43,42,47;
              ~(?k. ODD k /\ n < (k + 1) * d /\ k * d <= n)
              ==> (real_of_num 1) = (real_of_num 0) [48]
              proof
                assume ~(?k. ODD k /\ n < (k + 1) * d /\ k * d <= n) [49];
                n < ((2 * k1 + 1) + 1) * d /\ (2 * k1 + 1) * d <= n [50]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [MULT_AC]),3,45,44,43,42;
                ~(ODD (2 * k1 + 1) /\
                  n < ((2 * k1 + 1) + 1) * d /\
                  (2 * k1 + 1) * d <= n)
                ==> F [51]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ARITH_ODD; ODD_ADD; ODD_MULT]),3,45,44,43,42,50;
                (!k. ~(ODD k /\ n < (k + 1) * d /\ k * d <= n)) ==> F [52]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "2 * k1 + 1")))),3,45,44,43,42,51;
                F [53]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [NOT_EXISTS_THM]))),3,45,44,43,42,49,52;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_OF_NUM_EQ; ARITH_EQ]),3,45,44,43,42,49,53;
              (real_of_num 1) =
              (if ?k. ODD k /\ n < (k + 1) * d /\ k * d <= n
               then (real_of_num 1)
               else (real_of_num 0)) [54]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (COND_CASES_TAC),3,45,44,43,42,46,48;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL; REAL_ADD_SUB; REAL_SUB_REFL]),3,45,44,43,42,54;
            k2 = 2 * k1 \/ k2 = 2 * k1 + 1
            ==> real_sub (real_of_num k2)
                (real_mul (real_of_num 2) (real_of_num k1)) =
                (if ?k. ODD k /\ n < (k + 1) * d /\ k * d <= n
                 then (real_of_num 1)
                 else (real_of_num 0)) [55]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN SUBST_ALL_TAC)),3,9,8,11,13,15,41;
            2 * k1 < k2 + 1 /\ k2 < 2 * (k1 + 1)
            ==> real_sub (real_of_num k2)
                (real_mul (real_of_num 2) (real_of_num k1)) =
                (if ?k. ODD k /\ n < (k + 1) * d /\ k * d <= n
                 then (real_of_num 1)
                 else (real_of_num 0)) [56]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP
        (ARITH_RULE
           (parse_term
              "2 * k1 < k2 + 1 /\\ k2 < 2 * (k1 + 1)\n      ==> (k2 = 2 * k1) \\/ (k2 = 2 * k1 + 1)"))))),3,9,8,11,13,55;
            d * 2 * k1 < d * (k2 + 1) /\ d * k2 < d * 2 * (k1 + 1)
            ==> real_sub (real_of_num k2)
                (real_mul (real_of_num 2) (real_of_num k1)) =
                (if ?k. ODD k /\ n < (k + 1) * d /\ k * d <= n
                 then (real_of_num 1)
                 else (real_of_num 0)) [57]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LT_MULT_LCANCEL]),3,9,8,11,13,56;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "d * 2 * k1 < d * (k2 + 1) /\\ d * k2 < d * 2 * (k1 + 1)")
  MP_TAC),3,9,8,11,13,14,57;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_TAC),3,9,8,11,12;
        2 * d * k1 <= n
        ==> ~(2 * d * (k1 + 1) <= n)
        ==> real_sub (real_of_num k2)
            (real_mul (real_of_num 2) (real_of_num k1)) =
            (if ?k. ~(ODD k ==> ~(~((k + 1) * d <= n) /\ k * d <= n))
             then (real_of_num 1)
             else (real_of_num 0)) [58]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [NOT_LE; NOT_IMP]),3,9,8,10;
        d * k1 <= n DIV 2
        ==> n DIV 2 < d * (k1 + 1)
        ==> real_sub (real_of_num k2)
            (real_mul (real_of_num 2) (real_of_num k1)) =
            (if ?k. ~(ODD k ==> ~(n DIV (k + 1) < d /\ d <= n DIV k))
             then (real_of_num 1)
             else (real_of_num 0)) [59]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (exec_tactic "let lemma =\n  prove ((parse_term \"ODD(k) ==> ~(k = 0)\"), (MESON_TAC [EVEN; NOT_EVEN])) in\nSIMP_TAC [GSYM NOT_LE; LE_LDIV_EQ; LE_RDIV_EQ; ARITH_EQ; lemma; ADD_EQ_0]"),3,9,8,58;
        d * k1 <= n DIV 2
        ==> n DIV 2 < d * (k1 + 1)
        ==> real_sub (real_of_num k2)
            (real_mul (real_of_num 2) (real_of_num k1)) =
            (if ?k. ODD k /\ n DIV (k + 1) < d /\ d <= n DIV k
             then (real_of_num 1)
             else (real_of_num 0)) [60]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "a /\\ b /\\ c <=> ~(a ==> ~(b /\\ c))")]),3,9,8,59;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "n DIV 2 < d * (k1 + 1)"; parse_term "d * k1 <= n DIV 2"]),3,6,5,9,8,60;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "k2:num")
     (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC))),3,6,5,7;
    (?k.
    floor (real_div (real_of_num (n DIV 2)) (real_of_num d)) =
    (real_of_num k) /\
    d * k <= n DIV 2 /\
    n DIV 2 < d * (k + 1))
    ==> (?k.
    floor (real_div (real_of_num n) (real_of_num d)) = (real_of_num k) /\
    d * k <= n /\
    n < d * (k + 1))
    ==> real_sub (floor (real_div (real_of_num n) (real_of_num d)))
    (real_mul (real_of_num 2)
    (floor (real_div (real_of_num (n DIV 2)) (real_of_num d)))) =
    (if ?k. ODD k /\ n DIV (k + 1) < d /\ d <= n DIV k
     then (real_of_num 1)
     else (real_of_num 0)) [61] by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "k1:num")
     (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC))),3,4;
    (?k.
    floor (real_div (real_of_num n) (real_of_num d)) = (real_of_num k) /\
    d * k <= n /\
    n < d * (k + 1))
    ==> real_sub (floor (real_div (real_of_num n) (real_of_num d)))
    (real_mul (real_of_num 2)
    (floor (real_div (real_of_num (n DIV 2)) (real_of_num d)))) =
    (if ?k. ODD k /\ n DIV (k + 1) < d /\ d <= n DIV k
     then (real_of_num 1)
     else (real_of_num 0)) [62]
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "n DIV 2"))) (MATCH_MP FLOOR_DIV_EXISTS))),3,61;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (SPEC (parse_term "n:num"))) (MATCH_MP FLOOR_DIV_EXISTS))),3,62;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let SUM_EXPAND_LEMMA = Miz3_inline.prove
 (`!n m k. (m + 2 * k = n)
         ==> (sum (1,n DIV (2 * k + 1))
                  (\d. if ?k. ODD k /\ n DIV (k + 1) < d /\ d <= n DIV k
                       then mangoldt d else &0) =
              sum (1,n) (\d. --(&1) pow (d + 1) * psi (n DIV d)) -
              sum (1,2 * k)
                  (\d. --(&1) pow (d + 1) * psi (n DIV d)))`,
  ("@binding:100/bertrand.ml:2113:4:SUM_EXPAND_LEMMA:0", {miz|!n m k.
    m + 2 * k = n
    ==> psum (1,n DIV (2 * k + 1))
        (\d.
             if ?k. ODD k /\ n DIV (k + 1) < d /\ d <= n DIV k
             then mangoldt d
             else (real_of_num 0)) =
        real_sub
        (psum (1,n)
        (\d.
             real_mul (real_pow (real_neg (real_of_num 1)) (d + 1))
             (psi (n DIV d))))
        (psum (1,2 * k)
        (\d.
             real_mul (real_pow (real_neg (real_of_num 1)) (d + 1))
             (psi (n DIV d)))) [1]
proof
  let n be num;
  n = 0
  ==> (!m k.
           m + 2 * k = n
           ==> psum (1,n DIV (2 * k + 1))
               (\d.
                    if ?k. ODD k /\ n DIV (k + 1) < d /\ d <= n DIV k
                    then mangoldt d
                    else (real_of_num 0)) =
               real_sub
               (psum (1,n)
               (\d.
                    real_mul
                    (real_pow (real_neg (real_of_num 1)) (d + 1))
                    (psi (n DIV d))))
               (psum (1,2 * k)
               (\d.
                    real_mul
                    (real_pow (real_neg (real_of_num 1)) (d + 1))
                    (psi (n DIV d))))) [2]
  proof
    assume n = 0 [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [DIV_0; ADD_EQ_0; ARITH_EQ; REAL_SUB_REFL; sum]),3;
  ~(n = 0)
  ==> (!m k.
           m + 2 * k = n
           ==> psum (1,n DIV (2 * k + 1))
               (\d.
                    if ?k. ODD k /\ n DIV (k + 1) < d /\ d <= n DIV k
                    then mangoldt d
                    else (real_of_num 0)) =
               real_sub
               (psum (1,n)
               (\d.
                    real_mul
                    (real_pow (real_neg (real_of_num 1)) (d + 1))
                    (psi (n DIV d))))
               (psum (1,2 * k)
               (\d.
                    real_mul
                    (real_pow (real_neg (real_of_num 1)) (d + 1))
                    (psi (n DIV d))))) [4]
  proof
    assume ~(n = 0) [5];
    !m.
    (!m'.
    m' < m
    ==> (!k.
            m' + 2 * k = n
            ==> psum (1,n DIV (2 * k + 1))
                (\d.
                     if ?k. ODD k /\ n DIV (k + 1) < d /\ d <= n DIV k
                     then mangoldt d
                     else (real_of_num 0)) =
                real_sub
                (psum (1,n)
                (\d.
                     real_mul
                     (real_pow (real_neg (real_of_num 1)) (d + 1))
                     (psi (n DIV d))))
                (psum (1,2 * k)
                (\d.
                     real_mul
                     (real_pow (real_neg (real_of_num 1)) (d + 1))
                     (psi (n DIV d))))))
    ==> (!k.
       m + 2 * k = n
       ==> psum (1,n DIV (2 * k + 1))
           (\d.
                if ?k. ODD k /\ n DIV (k + 1) < d /\ d <= n DIV k
                then mangoldt d
                else (real_of_num 0)) =
           real_sub
           (psum (1,n)
           (\d.
                real_mul (real_pow (real_neg (real_of_num 1)) (d + 1))
                (psi (n DIV d))))
           (psum (1,2 * k)
           (\d.
                real_mul (real_pow (real_neg (real_of_num 1)) (d + 1))
                (psi (n DIV d))))) [6]
    proof
      let m be num;
      m = 0
      ==> (!m'.
               m' < m
               ==> (!k.
                        m' + 2 * k = n
                        ==> psum (1,n DIV (2 * k + 1))
                            (\d.
                                 if ?k.
                                        ODD k /\
                                        n DIV (k + 1) < d /\
                                        d <= n DIV k
                                 then mangoldt d
                                 else (real_of_num 0)) =
                            real_sub
                            (psum (1,n)
                            (\d.
                                 real_mul
                                 (real_pow (real_neg (real_of_num 1))
                                 (d + 1))
                                 (psi (n DIV d))))
                            (psum (1,2 * k)
                            (\d.
                                 real_mul
                                 (real_pow (real_neg (real_of_num 1))
                                 (d + 1))
                                 (psi (n DIV d))))))
      ==> (!k.
               m + 2 * k = n
               ==> psum (1,n DIV (2 * k + 1))
                   (\d.
                        if ?k.
                               ODD k /\
                               n DIV (k + 1) < d /\
                               d <= n DIV k
                        then mangoldt d
                        else (real_of_num 0)) =
                   real_sub
                   (psum (1,n)
                   (\d.
                        real_mul
                        (real_pow (real_neg (real_of_num 1)) (d + 1))
                        (psi (n DIV d))))
                   (psum (1,2 * k)
                   (\d.
                        real_mul
                        (real_pow (real_neg (real_of_num 1)) (d + 1))
                        (psi (n DIV d))))) [7]
      proof
        assume m = 0 [8];
        n DIV (n + 1) = 0 [9] by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC
  [DIV_EQ_0; ARITH_RULE (parse_term "n < n + 1 /\\ ~(n + 1 = 0)")]),5,8;
        !k.
            2 * k = n
            ==> psum (1,n DIV (n + 1))
                (\d.
                     if ?k. ODD k /\ n DIV (k + 1) < d /\ d <= n DIV k
                     then mangoldt d
                     else (real_of_num 0)) =
                (real_of_num 0) [10] by MIZ3_HOL_BRANCHES [""; ""] 1 (SUBGOAL_THEN (parse_term "n DIV (n + 1) = 0")
  (fun th -> REWRITE_TAC [th; sum])),5,8,9;
        !k.
            2 * k = n
            ==> psum (1,n DIV (n + 1))
                (\d.
                     if ?k. ODD k /\ n DIV (k + 1) < d /\ d <= n DIV k
                     then mangoldt d
                     else (real_of_num 0)) =
                real_sub
                (psum (1,n)
                (\d.
                     real_mul
                     (real_pow (real_neg (real_of_num 1)) (d + 1))
                     (psi (n DIV d))))
                (psum (1,n)
                (\d.
                     real_mul
                     (real_pow (real_neg (real_of_num 1)) (d + 1))
                     (psi (n DIV d)))) [11]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [DIV_REFL; SUM_1; DIV_1; REAL_SUB_REFL]),5,8,10;
        !k.
            m + 2 * k = n
            ==> psum (1,n DIV (2 * k + 1))
                (\d.
                     if ?k. ODD k /\ n DIV (k + 1) < d /\ d <= n DIV k
                     then mangoldt d
                     else (real_of_num 0)) =
                real_sub
                (psum (1,n)
                (\d.
                     real_mul
                     (real_pow (real_neg (real_of_num 1)) (d + 1))
                     (psi (n DIV d))))
                (psum (1,2 * k)
                (\d.
                     real_mul
                     (real_pow (real_neg (real_of_num 1)) (d + 1))
                     (psi (n DIV d)))) [12]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [ADD_CLAUSES]),5,8,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (K ALL_TAC)),5,8,12;
      ~(m = 0)
      ==> (!m'.
               m' < m
               ==> (!k.
                        m' + 2 * k = n
                        ==> psum (1,n DIV (2 * k + 1))
                            (\d.
                                 if ?k.
                                        ODD k /\
                                        n DIV (k + 1) < d /\
                                        d <= n DIV k
                                 then mangoldt d
                                 else (real_of_num 0)) =
                            real_sub
                            (psum (1,n)
                            (\d.
                                 real_mul
                                 (real_pow (real_neg (real_of_num 1))
                                 (d + 1))
                                 (psi (n DIV d))))
                            (psum (1,2 * k)
                            (\d.
                                 real_mul
                                 (real_pow (real_neg (real_of_num 1))
                                 (d + 1))
                                 (psi (n DIV d))))))
      ==> (!k.
               m + 2 * k = n
               ==> psum (1,n DIV (2 * k + 1))
                   (\d.
                        if ?k.
                               ODD k /\
                               n DIV (k + 1) < d /\
                               d <= n DIV k
                        then mangoldt d
                        else (real_of_num 0)) =
                   real_sub
                   (psum (1,n)
                   (\d.
                        real_mul
                        (real_pow (real_neg (real_of_num 1)) (d + 1))
                        (psi (n DIV d))))
                   (psum (1,2 * k)
                   (\d.
                        real_mul
                        (real_pow (real_neg (real_of_num 1)) (d + 1))
                        (psi (n DIV d))))) [13]
      proof
        assume ~(m = 0) [14];
        m = 1
        ==> (!m'.
                 m' < m
                 ==> (!k.
                          m' + 2 * k = n
                          ==> psum (1,n DIV (2 * k + 1))
                              (\d.
                                   if ?k.
                                          ODD k /\
                                          n DIV (k + 1) < d /\
                                          d <= n DIV k
                                   then mangoldt d
                                   else (real_of_num 0)) =
                              real_sub
                              (psum (1,n)
                              (\d.
                                   real_mul
                                   (real_pow (real_neg (real_of_num 1))
                                   (d + 1))
                                   (psi (n DIV d))))
                              (psum (1,2 * k)
                              (\d.
                                   real_mul
                                   (real_pow (real_neg (real_of_num 1))
                                   (d + 1))
                                   (psi (n DIV d))))))
        ==> (!k.
                 m + 2 * k = n
                 ==> psum (1,n DIV (2 * k + 1))
                     (\d.
                          if ?k.
                                 ODD k /\
                                 n DIV (k + 1) < d /\
                                 d <= n DIV k
                          then mangoldt d
                          else (real_of_num 0)) =
                     real_sub
                     (psum (1,n)
                     (\d.
                          real_mul
                          (real_pow (real_neg (real_of_num 1)) (d + 1))
                          (psi (n DIV d))))
                     (psum (1,2 * k)
                     (\d.
                          real_mul
                          (real_pow (real_neg (real_of_num 1)) (d + 1))
                          (psi (n DIV d))))) [15]
        proof
          assume m = 1 [16];
          !k.
              1 + 2 * k = n
              ==> psum (1,n DIV (2 * k + 1))
                  (\d.
                       if ?k.
                              ODD k /\
                              n DIV (k + 1) < d /\
                              d <= n DIV k
                       then mangoldt d
                       else (real_of_num 0)) =
                  real_sub
                  (psum (1,n)
                  (\d.
                       real_mul
                       (real_pow (real_neg (real_of_num 1)) (d + 1))
                       (psi (n DIV d))))
                  (psum (1,2 * k)
                  (\d.
                       real_mul
                       (real_pow (real_neg (real_of_num 1)) (d + 1))
                       (psi (n DIV d)))) [17]
          proof
            let k be num;
            psi 1 = (real_of_num 0) [18]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC (Stdlib.List.cons LN_1 (PSI_LIST 1))),5,14,16;
            psi (SUC (2 * k) DIV SUC (2 * k)) = (real_of_num 0) [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [DIV_REFL; NOT_SUC]),5,14,16,18;
            psi (SUC (2 * k) DIV (1 + 2 * k)) = (real_of_num 0) [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "1 + n = SUC n")]),5,14,16,19;
            real_pow (real_neg (real_of_num 1)) (SUC (1 + 2 * k)) =
            (real_of_num 0) \/
            psi (SUC (2 * k) DIV (1 + 2 * k)) = (real_of_num 0) [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISJ2_TAC),5,14,16,20;
            real_mul
            (real_pow (real_neg (real_of_num 1)) (SUC (1 + 2 * k)))
            (psi (SUC (2 * k) DIV (1 + 2 * k))) =
            (real_of_num 0) [22]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_ENTIRE]),5,14,16,21;
            (real_of_num 0) =
            real_mul
            (real_pow (real_neg (real_of_num 1)) (SUC (1 + 2 * k)))
            (psi (SUC (2 * k) DIV (1 + 2 * k))) [23]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC SYM_CONV),5,14,16,22;
            (if ?k'.
                    ODD k' /\
                    SUC (2 * k) DIV SUC k' < 1 /\
                    1 <= SUC (2 * k) DIV k'
             then if F
                  then ln (real_of_num (aprimedivisor 1))
                  else (real_of_num 0)
             else (real_of_num 0)) =
            real_mul
            (real_pow (real_neg (real_of_num 1)) (SUC (1 + 2 * k)))
            (psi (SUC (2 * k) DIV (1 + 2 * k))) [24]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [COND_ID]),5,14,16,23;
            (if ?k'.
                    ODD k' /\
                    SUC (2 * k) DIV SUC k' < 1 /\
                    1 <= SUC (2 * k) DIV k'
             then if primepow 1
                  then ln (real_of_num (aprimedivisor 1))
                  else (real_of_num 0)
             else (real_of_num 0)) =
            real_mul
            (real_pow (real_neg (real_of_num 1)) (SUC (1 + 2 * k)))
            (psi (SUC (2 * k) DIV (1 + 2 * k))) [25]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV PRIMEPOW_CONV)),5,14,16,24;
            (if ?k'.
                    ODD k' /\
                    SUC (2 * k) DIV SUC k' < 1 /\
                    1 <= SUC (2 * k) DIV k'
             then mangoldt 1
             else (real_of_num 0)) =
            real_sub
            (real_add
             (psum (1,2 * k)
             (\d.
                  real_mul
                  (real_pow (real_neg (real_of_num 1)) (SUC d))
                  (psi (SUC (2 * k) DIV d))))
            (real_mul
             (real_pow (real_neg (real_of_num 1)) (SUC (1 + 2 * k)))
            (psi (SUC (2 * k) DIV (1 + 2 * k)))))
            (psum (1,2 * k)
            (\d.
                 real_mul (real_pow (real_neg (real_of_num 1)) (SUC d))
                 (psi (SUC (2 * k) DIV d)))) [26]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_ADD_SUB; mangoldt]),5,14,16,25;
            psum (1,SUC (2 * k) DIV SUC (2 * k))
            (\d.
                 if ?k'.
                        ODD k' /\
                        SUC (2 * k) DIV SUC k' < d /\
                        d <= SUC (2 * k) DIV k'
                 then mangoldt d
                 else (real_of_num 0)) =
            real_sub
            (psum (1,SUC (2 * k))
            (\d.
                 real_mul (real_pow (real_neg (real_of_num 1)) (SUC d))
                 (psi (SUC (2 * k) DIV d))))
            (psum (1,2 * k)
            (\d.
                 real_mul (real_pow (real_neg (real_of_num 1)) (SUC d))
                 (psi (SUC (2 * k) DIV d)))) [27]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [DIV_REFL; NOT_SUC; sum; SUM_1]),5,14,16,26;
            psum (1,(1 + 2 * k) DIV (2 * k + 1))
            (\d.
                 if ?k'.
                        ODD k' /\
                        (1 + 2 * k) DIV (k' + 1) < d /\
                        d <= (1 + 2 * k) DIV k'
                 then mangoldt d
                 else (real_of_num 0)) =
            real_sub
            (psum (1,1 + 2 * k)
            (\d.
                 real_mul (real_pow (real_neg (real_of_num 1)) (d + 1))
                 (psi ((1 + 2 * k) DIV d))))
            (psum (1,2 * k)
            (\d.
                 real_mul (real_pow (real_neg (real_of_num 1)) (d + 1))
                 (psi ((1 + 2 * k) DIV d)))) [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM ADD1; ARITH_RULE (parse_term "1 + n = SUC n")]),5,14,16,27;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),5,14,16,28;
          !k.
              m + 2 * k = n
              ==> psum (1,n DIV (2 * k + 1))
                  (\d.
                       if ?k.
                              ODD k /\
                              n DIV (k + 1) < d /\
                              d <= n DIV k
                       then mangoldt d
                       else (real_of_num 0)) =
                  real_sub
                  (psum (1,n)
                  (\d.
                       real_mul
                       (real_pow (real_neg (real_of_num 1)) (d + 1))
                       (psi (n DIV d))))
                  (psum (1,2 * k)
                  (\d.
                       real_mul
                       (real_pow (real_neg (real_of_num 1)) (d + 1))
                       (psi (n DIV d)))) [29]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),5,14,16,17;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),5,14,16,29;
        ~(m = 1)
        ==> (!m'.
                 m' < m
                 ==> (!k.
                          m' + 2 * k = n
                          ==> psum (1,n DIV (2 * k + 1))
                              (\d.
                                   if ?k.
                                          ODD k /\
                                          n DIV (k + 1) < d /\
                                          d <= n DIV k
                                   then mangoldt d
                                   else (real_of_num 0)) =
                              real_sub
                              (psum (1,n)
                              (\d.
                                   real_mul
                                   (real_pow (real_neg (real_of_num 1))
                                   (d + 1))
                                   (psi (n DIV d))))
                              (psum (1,2 * k)
                              (\d.
                                   real_mul
                                   (real_pow (real_neg (real_of_num 1))
                                   (d + 1))
                                   (psi (n DIV d))))))
        ==> (!k.
                 m + 2 * k = n
                 ==> psum (1,n DIV (2 * k + 1))
                     (\d.
                          if ?k.
                                 ODD k /\
                                 n DIV (k + 1) < d /\
                                 d <= n DIV k
                          then mangoldt d
                          else (real_of_num 0)) =
                     real_sub
                     (psum (1,n)
                     (\d.
                          real_mul
                          (real_pow (real_neg (real_of_num 1)) (d + 1))
                          (psi (n DIV d))))
                     (psum (1,2 * k)
                     (\d.
                          real_mul
                          (real_pow (real_neg (real_of_num 1)) (d + 1))
                          (psi (n DIV d))))) [30]
        proof
          assume ~(m = 1) [31];
          (!k.
               m - 2 + 2 * k = n
               ==> psum (1,n DIV (2 * k + 1))
                   (\d.
                        if ?k.
                               ODD k /\
                               n DIV (k + 1) < d /\
                               d <= n DIV k
                        then mangoldt d
                        else (real_of_num 0)) =
                   real_sub
                   (psum (1,n)
                   (\d.
                        real_mul
                        (real_pow (real_neg (real_of_num 1)) (d + 1))
                        (psi (n DIV d))))
                   (psum (1,2 * k)
                   (\d.
                        real_mul
                        (real_pow (real_neg (real_of_num 1)) (d + 1))
                        (psi (n DIV d)))))
          ==> (!k.
                   m + 2 * k = n
                   ==> psum (1,n DIV (2 * k + 1))
                       (\d.
                            if ?k.
                                   ODD k /\
                                   n DIV (k + 1) < d /\
                                   d <= n DIV k
                            then mangoldt d
                            else (real_of_num 0)) =
                       real_sub
                       (psum (1,n)
                       (\d.
                            real_mul
                            (real_pow (real_neg (real_of_num 1))
                            (d + 1))
                            (psi (n DIV d))))
                       (psum (1,2 * k)
                       (\d.
                            real_mul
                            (real_pow (real_neg (real_of_num 1))
                            (d + 1))
                            (psi (n DIV d))))) [32]
          proof
            assume !k.
                       m - 2 + 2 * k = n
                       ==> psum (1,n DIV (2 * k + 1))
                           (\d.
                                if ?k.
                                       ODD k /\
                                       n DIV (k + 1) < d /\
                                       d <= n DIV k
                                then mangoldt d
                                else (real_of_num 0)) =
                           real_sub
                           (psum (1,n)
                           (\d.
                                real_mul
                                (real_pow (real_neg (real_of_num 1))
                                (d + 1))
                                (psi (n DIV d))))
                           (psum (1,2 * k)
                           (\d.
                                real_mul
                                (real_pow (real_neg (real_of_num 1))
                                (d + 1))
                                (psi (n DIV d)))) [33];
            !k.
                m + 2 * k = n
                ==> psum (1,n DIV (2 * k + 1))
                    (\d.
                         if ?k.
                                ODD k /\
                                n DIV (k + 1) < d /\
                                d <= n DIV k
                         then mangoldt d
                         else (real_of_num 0)) =
                    real_sub
                    (psum (1,n)
                    (\d.
                         real_mul
                         (real_pow (real_neg (real_of_num 1)) (d + 1))
                         (psi (n DIV d))))
                    (psum (1,2 * k)
                    (\d.
                         real_mul
                         (real_pow (real_neg (real_of_num 1)) (d + 1))
                         (psi (n DIV d)))) [34]
            proof
              let k be num;
              m + 2 * k = n
              ==> psum (1,n DIV (2 * k + 1))
                  (\d.
                       if ?k.
                              ODD k /\
                              n DIV (k + 1) < d /\
                              d <= n DIV k
                       then mangoldt d
                       else (real_of_num 0)) =
                  real_sub
                  (psum (1,n)
                  (\d.
                       real_mul
                       (real_pow (real_neg (real_of_num 1)) (d + 1))
                       (psi (n DIV d))))
                  (psum (1,2 * k)
                  (\d.
                       real_mul
                       (real_pow (real_neg (real_of_num 1)) (d + 1))
                       (psi (n DIV d)))) [35]
              proof
                assume m + 2 * k = n [36];
                m + 2 * k = n /\ ~(m = 1) /\ ~(m = 0) /\ ~(n = 0)
                ==> m - 2 + 2 * SUC k = n [37] from ARITH_TAC;
                m - 2 + 2 * SUC k = n [38]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),5,14,31,36,37;
                ~(2 * k + 1 = 0) /\ 2 * k + 1 <= SUC (2 * k) + 1 [39]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ARITH_TAC),5,14,31,36;
                n DIV (SUC (2 * k) + 1) <= n DIV (2 * k + 1) [40]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC DIV_MONO2),5,14,31,36,39;
                !r.
                    1 + n DIV (SUC (2 * k) + 1) <= r /\
                    r < 1 + n DIV (2 * k + 1)
                    ==> (\d.
                             if ?k.
                                    ODD k /\
                                    n DIV (k + 1) < d /\
                                    d <= n DIV k
                             then mangoldt d
                             else (real_of_num 0))
                        r =
                        (\d. mangoldt d) r [41]
                proof
                  let r be num;
                  r < 1 + n DIV (2 * k + 1)
                  ==> 1 + n DIV (SUC (2 * k) + 1) <= r
                  ==> (\d.
                           if ?k.
                                  ODD k /\
                                  n DIV (k + 1) < d /\
                                  d <= n DIV k
                           then mangoldt d
                           else (real_of_num 0))
                      r =
                      (\d. mangoldt d) r [42]
                  proof
                    assume r < 1 + n DIV (2 * k + 1) [43];
                    assume 1 + n DIV (SUC (2 * k) + 1) <= r [44];
                    (?k. ODD k /\ n DIV (k + 1) < r /\ r <= n DIV k)
                    ==> mangoldt r = mangoldt r [45]
                    proof
                      assume ?k.
                                 ODD k /\
                                 n DIV (k + 1) < r /\
                                 r <= n DIV k [46];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,14,31,36,44,43,46;
                    ~(?k. ODD k /\ n DIV (k + 1) < r /\ r <= n DIV k)
                    ==> (real_of_num 0) = mangoldt r [47]
                    proof
                      assume ~(?k.
                                   ODD k /\
                                   n DIV (k + 1) < r /\
                                   r <= n DIV k) [48];
                      ~(1 + n DIV ((2 * k + 1) + 1) <= r)
                      ==> (real_of_num 0) = mangoldt r [49]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ARITH_RULE (parse_term "(2 * k + 1) + 1 = SUC(2 * k) + 1")]),5,14,31,36,44,43;
                      ~(n DIV ((2 * k + 1) + 1) < r)
                      ==> (real_of_num 0) = mangoldt r [50]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ARITH_RULE (parse_term "n < r <=> 1 + n <= r")]),5,14,31,36,44,43,49;
                      ~(n DIV ((2 * k + 1) + 1) < r /\
                        r <= n DIV (2 * k + 1))
                      ==> (real_of_num 0) = mangoldt r [51]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ARITH_RULE (parse_term "n <= r <=> n < 1 + r")]),5,14,31,36,44,43,50;
                      ~(ODD (2 * k + 1) /\
                        n DIV ((2 * k + 1) + 1) < r /\
                        r <= n DIV (2 * k + 1))
                      ==> (real_of_num 0) = mangoldt r [52]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ODD_ADD; ODD_MULT; ARITH_ODD]),5,14,31,36,44,43,51;
                      (!k.
                           ~(ODD k /\
                             n DIV (k + 1) < r /\
                             r <= n DIV k))
                      ==> (real_of_num 0) = mangoldt r [53]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "2 * k + 1")))),5,14,31,36,44,43,52;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [NOT_EXISTS_THM]))),5,14,31,36,44,43,48,53;
                    (if ?k. ODD k /\ n DIV (k + 1) < r /\ r <= n DIV k
                     then mangoldt r
                     else (real_of_num 0)) =
                    mangoldt r [54]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),5,14,31,36,44,43,45,47;
                  qed
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),5,14,31,36,44,43,54;
                qed
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT STRIP_TAC)),5,14,31,36,42;
                n DIV (SUC (2 * k) + 1) <= n DIV (2 * k + 1) /\
                (!r.
                     1 + n DIV (SUC (2 * k) + 1) <= r /\
                     r < 1 + n DIV (2 * k + 1)
                     ==> (\d.
                              if ?k.
                                     ODD k /\
                                     n DIV (k + 1) < d /\
                                     d <= n DIV k
                              then mangoldt d
                              else (real_of_num 0))
                         r =
                         (\d. mangoldt d) r) [55]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC)),5,14,31,36,40,41;
                real_sub
                (psum (1,n DIV (2 * k + 1))
                (\d.
                     if ?k. ODD k /\ n DIV (k + 1) < d /\ d <= n DIV k
                     then mangoldt d
                     else (real_of_num 0)))
                (psum (1,n DIV (SUC (2 * k) + 1))
                (\d.
                     if ?k. ODD k /\ n DIV (k + 1) < d /\ d <= n DIV k
                     then mangoldt d
                     else (real_of_num 0))) =
                real_sub (psum (1,n DIV (2 * k + 1)) (\d. mangoldt d))
                (psum (1,n DIV (SUC (2 * k) + 1)) (\d. mangoldt d)) [56]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC SUM_DIFFERENCES_EQ),5,14,31,36,55;
                ~(SUC (2 * k) + 1 = 0) /\
                SUC (2 * k) + 1 <= 2 * SUC k + 1 [57]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ARITH_TAC),5,14,31,36;
                n DIV (2 * SUC k + 1) <= n DIV (SUC (2 * k) + 1) [58]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC DIV_MONO2),5,14,31,36,57;
                !r.
                    1 + n DIV (2 * SUC k + 1) <= r /\
                    r < 1 + n DIV (SUC (2 * k) + 1)
                    ==> (\d.
                             if ?k.
                                    ODD k /\
                                    n DIV (k + 1) < d /\
                                    d <= n DIV k
                             then mangoldt d
                             else (real_of_num 0))
                        r =
                        (real_of_num 0) [59]
                proof
                  let r be num;
                  r < 1 + n DIV (2 * k + 2)
                  ==> 1 + n DIV (2 * k + 3) <= r
                  ==> (if ?k.
                              ODD k /\
                              n DIV (k + 1) < r /\
                              r <= n DIV k
                       then mangoldt r
                       else (real_of_num 0)) =
                      (real_of_num 0) [60]
                  proof
                    assume r < 1 + n DIV (2 * k + 2) [61];
                    assume 1 + n DIV (2 * k + 3) <= r [62];
                    (?k. ODD k /\ n DIV (k + 1) < r /\ r <= n DIV k)
                    ==> mangoldt r = (real_of_num 0) [63]
                    proof
                      assume ?k.
                                 ODD k /\
                                 n DIV (k + 1) < r /\
                                 r <= n DIV k [64];
                      !oj.
                          ODD oj /\ n DIV (oj + 1) < r /\ r <= n DIV oj
                          ==> mangoldt r = (real_of_num 0) [65]
                      proof
                        let oj be num;
                        (?m. oj = SUC (2 * m))
                        ==> n DIV (oj + 1) < r /\ r <= n DIV oj
                        ==> mangoldt r = (real_of_num 0) [66]
                        proof
                          assume ?m. oj = SUC (2 * m) [67];
                          !j.
                              n DIV (SUC (2 * j) + 1) < r /\
                              r <= n DIV SUC (2 * j)
                              ==> mangoldt r = (real_of_num 0) [68]
                          proof
                            let j be num;
                            (2 * j + 1) * r <= n
                            ==> n < (2 * j + 2) * r
                            ==> n < (2 * k + 3) * r
                            ==> (2 * k + 2) * r <= n
                            ==> mangoldt r = (real_of_num 0) [69]
                            proof
                              assume (2 * j + 1) * r <= n [70];
                              assume n < (2 * j + 2) * r [71];
                              assume n < (2 * k + 3) * r [72];
                              assume (2 * k + 2) * r <= n [73];
                              (2 * j + 1) * r < (2 * k + 3) * r /\
                              (2 * k + 2) * r < (2 * j + 2) * r [74]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [LET_TRANS]),5,14,31,36,73,72,71,70;
                              r = 0
                              ==> (2 * j + 1 < 2 * k + 3 /\ ~(r = 0)) /\
                                  2 * k + 2 < 2 * j + 2 /\
                                  ~(r = 0)
                              ==> mangoldt r = (real_of_num 0) [75]
                              proof
                                assume r = 0 [76];
                              qed
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,14,31,36,73,72,71,70,76;
                              ~(r = 0)
                              ==> (2 * j + 1 < 2 * k + 3 /\ ~(r = 0)) /\
                                  2 * k + 2 < 2 * j + 2 /\
                                  ~(r = 0)
                              ==> mangoldt r = (real_of_num 0) [77]
                              proof
                                assume ~(r = 0) [78];
                                ~(r = 0)
                                ==> (2 * k + 1) * r <= n
                                ==> n < (2 * k + 2) * r
                                ==> mangoldt r = (real_of_num 0) [79]
                                proof
                                  assume ~(r = 0) [80];
                                  assume (2 * k + 1) * r <= n [81];
                                  assume n < (2 * k + 2) * r [82];
                                qed
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [LET_TRANS; LT_REFL; MULT_AC]),5,14,31,36,73,72,82,81,80;
                                2 * j + 1 < 2 * k + 3 /\
                                2 * k + 2 < 2 * j + 2
                                ==> mangoldt r = (real_of_num 0) [83]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) SUBST_ALL_TAC
     (MATCH_MP
        (ARITH_RULE
           (parse_term
              "2 * j + 1 < 2 * k + 3 /\\ 2 * k + 2 < 2 * j + 2 ==> (j = k)"))))),5,14,31,36,73,72,71,70,78,79;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,14,31,36,73,72,71,70,78,83;
                              (2 * j + 1 < 2 * k + 3 /\ ~(r = 0)) /\
                              2 * k + 2 < 2 * j + 2 /\
                              ~(r = 0)
                              ==> mangoldt r = (real_of_num 0) [84]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "r = 0")),5,14,31,36,73,72,71,70,75,77;
                              (2 * j + 1) * r < (2 * k + 3) * r /\
                              (2 * k + 2) * r < (2 * j + 2) * r
                              ==> mangoldt r = (real_of_num 0) [85]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LT_MULT_RCANCEL]),5,14,31,36,73,72,71,70,84;
                            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(2 * j + 1) * r < (2 * k + 3) * r /\\\n                (2 * k + 2) * r < (2 * j + 2) * r")
  MP_TAC),5,14,31,36,73,72,71,70,74,85;
                            (2 * k + 2) * r <= n
                            ==> n < (2 * k + 3) * r
                            ==> n < (2 * j + 2) * r /\
                                (2 * j + 1) * r <= n
                            ==> mangoldt r = (real_of_num 0) [86]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT STRIP_TAC),5,14,31,36,69;
                            (2 * k + 2) * r <= n
                            ==> ~((2 * k + 3) * r <= n)
                            ==> ~((2 * j + 2) * r <= n) /\
                                (2 * j + 1) * r <= n
                            ==> mangoldt r = (real_of_num 0) [87]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [NOT_LE]),5,14,31,36,86;
                            r <= n DIV (2 * k + 2)
                            ==> n DIV (2 * k + 3) < r
                            ==> n DIV (2 * j + 2) < r /\
                                r <= n DIV (2 * j + 1)
                            ==> mangoldt r = (real_of_num 0) [88]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [GSYM NOT_LE; LE_RDIV_EQ; LE_LDIV_EQ; ADD_EQ_0; ARITH_EQ]),5,14,31,36,87;
                            n DIV (2 * k + 3) < r
                            ==> n DIV (2 * j + 2) < r /\
                                r <= n DIV (2 * j + 1)
                            ==> mangoldt r = (real_of_num 0) [89]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (MATCH_MP (ARITH_RULE (parse_term "a < 1 + b ==> a <= b"))))),5,14,31,36,61,88;
                            n DIV (2 * j + 2) < r /\
                            r <= n DIV (2 * j + 1)
                            ==> mangoldt r = (real_of_num 0) [90]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (MATCH_MP (ARITH_RULE (parse_term "1 + a <= b ==> a < b"))))),5,14,31,36,62,61,89;
                            n DIV (2 * j + 2) < r /\
                            r <= n DIV SUC (2 * j)
                            ==> mangoldt r = (real_of_num 0) [91]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "SUC(2 * k) = 2 * k + 1")]),5,14,31,36,62,61,90;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "SUC(2 * k) + 1 = 2 * k + 2")]),5,14,31,36,62,61,91;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (X_CHOOSE_THEN (parse_term "j:num") SUBST1_TAC)),5,14,31,36,62,61,67,68;
                        (?m. oj = SUC (2 * m)) /\
                        n DIV (oj + 1) < r /\
                        r <= n DIV oj
                        ==> mangoldt r = (real_of_num 0) [92]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),5,14,31,36,62,61,66;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ODD_EXISTS]),5,14,31,36,62,61,92;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (X_CHOOSE_THEN (parse_term "oj:num") MP_TAC)),5,14,31,36,62,61,64,65;
                    ~(?k. ODD k /\ n DIV (k + 1) < r /\ r <= n DIV k)
                    ==> (real_of_num 0) = (real_of_num 0) [93]
                    proof
                      assume ~(?k.
                                   ODD k /\
                                   n DIV (k + 1) < r /\
                                   r <= n DIV k) [94];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,14,31,36,62,61,94;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),5,14,31,36,62,61,63,93;
                  1 + n DIV (2 * k + 3) <= r /\
                  r < 1 + n DIV (2 * k + 2)
                  ==> (if ?k.
                              ODD k /\
                              n DIV (k + 1) < r /\
                              r <= n DIV k
                       then mangoldt r
                       else (real_of_num 0)) =
                      (real_of_num 0) [95]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),5,14,31,36,60;
                  1 + n DIV (2 * k + 3) <= r /\
                  r < 1 + n DIV (SUC (2 * k) + 1)
                  ==> (if ?k.
                              ODD k /\
                              n DIV (k + 1) < r /\
                              r <= n DIV k
                       then mangoldt r
                       else (real_of_num 0)) =
                      (real_of_num 0) [96]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "SUC(2 * k) + 1 = 2 * k + 2")]),5,14,31,36,95;
                qed
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "2 * SUC k + 1 = 2 * k + 3")])),5,14,31,36,96;
                n DIV (2 * SUC k + 1) <= n DIV (SUC (2 * k) + 1) /\
                (!r.
                     1 + n DIV (2 * SUC k + 1) <= r /\
                     r < 1 + n DIV (SUC (2 * k) + 1)
                     ==> (\d.
                              if ?k.
                                     ODD k /\
                                     n DIV (k + 1) < d /\
                                     d <= n DIV k
                              then mangoldt d
                              else (real_of_num 0))
                         r =
                         (real_of_num 0)) [97]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC)),5,14,31,36,58,59;
                psum (1,n DIV (SUC (2 * k) + 1))
                (\d.
                     if ?k. ODD k /\ n DIV (k + 1) < d /\ d <= n DIV k
                     then mangoldt d
                     else (real_of_num 0)) =
                psum (1,n DIV (2 * SUC k + 1))
                (\d.
                     if ?k. ODD k /\ n DIV (k + 1) < d /\ d <= n DIV k
                     then mangoldt d
                     else (real_of_num 0)) [98]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC SUM_MORETERMS_EQ),5,14,31,36,97;
                real_sub
                (psum (1,n DIV (2 * k + 1))
                (\d.
                     if ?k. ODD k /\ n DIV (k + 1) < d /\ d <= n DIV k
                     then mangoldt d
                     else (real_of_num 0)))
                (psum (1,n DIV (SUC (2 * k) + 1))
                (\d.
                     if ?k. ODD k /\ n DIV (k + 1) < d /\ d <= n DIV k
                     then mangoldt d
                     else (real_of_num 0))) =
                real_sub (psum (1,n DIV (2 * k + 1)) (\d. mangoldt d))
                (psum (1,n DIV (SUC (2 * k) + 1)) (\d. mangoldt d)) /\
                psum (1,n DIV (SUC (2 * k) + 1))
                (\d.
                     if ?k. ODD k /\ n DIV (k + 1) < d /\ d <= n DIV k
                     then mangoldt d
                     else (real_of_num 0)) =
                psum (1,n DIV (2 * SUC k + 1))
                (\d.
                     if ?k. ODD k /\ n DIV (k + 1) < d /\ d <= n DIV k
                     then mangoldt d
                     else (real_of_num 0)) [99]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),5,14,31,36,56,98;
                ?b.
                    real_sub
                    (psum (1,n DIV (2 * k + 1))
                    (\d.
                         if ?k.
                                ODD k /\
                                n DIV (k + 1) < d /\
                                d <= n DIV k
                         then mangoldt d
                         else (real_of_num 0)))
                    b =
                    real_sub
                    (psum (1,n DIV (2 * k + 1)) (\d. mangoldt d))
                    (psum (1,n DIV (SUC (2 * k) + 1)) (\d. mangoldt d)) /\
                    b =
                    psum (1,n DIV (2 * SUC k + 1))
                    (\d.
                         if ?k.
                                ODD k /\
                                n DIV (k + 1) < d /\
                                d <= n DIV k
                         then mangoldt d
                         else (real_of_num 0)) [100]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "sum (1,n DIV (SUC (2 * k) + 1))\n                  (\\d. if ?k. ODD k /\\ n DIV (k + 1) < d /\\ d <= n DIV k\n                       then mangoldt d else &0)")),5,14,31,36,99;
                real_sub
                (psum (1,n DIV (2 * k + 1))
                (\d.
                     if ?k. ODD k /\ n DIV (k + 1) < d /\ d <= n DIV k
                     then mangoldt d
                     else (real_of_num 0)))
                (psum (1,n DIV (2 * SUC k + 1))
                (\d.
                     if ?k. ODD k /\ n DIV (k + 1) < d /\ d <= n DIV k
                     then mangoldt d
                     else (real_of_num 0))) =
                real_sub (psum (1,n DIV (2 * k + 1)) (\d. mangoldt d))
                (psum (1,n DIV (SUC (2 * k) + 1)) (\d. mangoldt d)) [101]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH (parse_term "!b. (a - b = d) /\\ (b = c) ==> (a - c = d)"))),5,14,31,36,100;
                real_sub
                (psum (1,n DIV (2 * k + 1))
                (\d.
                     if ?k. ODD k /\ n DIV (k + 1) < d /\ d <= n DIV k
                     then mangoldt d
                     else (real_of_num 0)))
                (psum (1,n DIV (2 * SUC k + 1))
                (\d.
                     if ?k. ODD k /\ n DIV (k + 1) < d /\ d <= n DIV k
                     then mangoldt d
                     else (real_of_num 0))) =
                real_add (psi (n DIV (2 * k + 1)))
                (real_neg (psi (n DIV (SUC (2 * k) + 1)))) [102]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [psi; GSYM real_sub]),5,14,31,36,101;
                real_sub
                (psum (1,n DIV (2 * k + 1))
                (\d.
                     if ?k. ODD k /\ n DIV (k + 1) < d /\ d <= n DIV k
                     then mangoldt d
                     else (real_of_num 0)))
                (psum (1,n DIV (2 * SUC k + 1))
                (\d.
                     if ?k. ODD k /\ n DIV (k + 1) < d /\ d <= n DIV k
                     then mangoldt d
                     else (real_of_num 0))) =
                real_add (psi (n DIV (1 + 2 * k)))
                (real_neg (psi (n DIV (1 + SUC (2 * k))))) [103]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV ONCE_DEPTH_CONV) [ADD_SYM]),5,14,31,36,102;
                real_sub
                (psum (1,n DIV (2 * k + 1))
                (\d.
                     if ?k. ODD k /\ n DIV (k + 1) < d /\ d <= n DIV k
                     then mangoldt d
                     else (real_of_num 0)))
                (psum (1,n DIV (2 * SUC k + 1))
                (\d.
                     if ?k. ODD k /\ n DIV (k + 1) < d /\ d <= n DIV k
                     then mangoldt d
                     else (real_of_num 0))) =
                real_add
                (real_mul (real_pow (real_of_num 1) ((1 + 2 * k) + 1))
                (psi (n DIV (1 + 2 * k))))
                (real_mul
                 (real_neg
                 (real_pow (real_of_num 1) ((1 + SUC (2 * k)) + 1)))
                (psi (n DIV (1 + SUC (2 * k))))) [104]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [REAL_POW_ONE; REAL_MUL_LID; REAL_MUL_LNEG]),5,14,31,36,103;
                real_sub
                (psum (1,n DIV (2 * k + 1))
                (\d.
                     if ?k. ODD k /\ n DIV (k + 1) < d /\ d <= n DIV k
                     then mangoldt d
                     else (real_of_num 0)))
                (psum (1,n DIV (2 * SUC k + 1))
                (\d.
                     if ?k. ODD k /\ n DIV (k + 1) < d /\ d <= n DIV k
                     then mangoldt d
                     else (real_of_num 0))) =
                real_add
                ((\d.
                      real_mul
                      (real_pow (real_neg (real_of_num 1)) (d + 1))
                      (psi (n DIV d)))
                (1 + 2 * k))
                ((\d.
                      real_mul
                      (real_pow (real_neg (real_of_num 1)) (d + 1))
                      (psi (n DIV d)))
                (1 + SUC (2 * k))) [105]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [REAL_POW_NEG; EVEN_ADD; ARITH_EVEN; EVEN; EVEN_MULT])),5,14,31,36,104;
                psum (1,n DIV (2 * SUC k + 1))
                (\d.
                     if ?k. ODD k /\ n DIV (k + 1) < d /\ d <= n DIV k
                     then mangoldt d
                     else (real_of_num 0)) =
                real_sub
                (psum (1,n)
                (\d.
                     real_mul
                     (real_pow (real_neg (real_of_num 1)) (d + 1))
                     (psi (n DIV d))))
                (real_add
                 (real_add
                  (psum (1,2 * k)
                  (\d.
                       real_mul
                       (real_pow (real_neg (real_of_num 1)) (d + 1))
                       (psi (n DIV d))))
                 ((\d.
                       real_mul
                       (real_pow (real_neg (real_of_num 1)) (d + 1))
                       (psi (n DIV d)))
                 (1 + 2 * k)))
                ((\d.
                      real_mul
                      (real_pow (real_neg (real_of_num 1)) (d + 1))
                      (psi (n DIV d)))
                (1 + SUC (2 * k))))
                ==> psum (1,n DIV (2 * k + 1))
                    (\d.
                         if ?k.
                                ODD k /\
                                n DIV (k + 1) < d /\
                                d <= n DIV k
                         then mangoldt d
                         else (real_of_num 0)) =
                    real_sub
                    (psum (1,n)
                    (\d.
                         real_mul
                         (real_pow (real_neg (real_of_num 1)) (d + 1))
                         (psi (n DIV d))))
                    (psum (1,2 * k)
                    (\d.
                         real_mul
                         (real_pow (real_neg (real_of_num 1)) (d + 1))
                         (psi (n DIV d)))) [106]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term
        "(s - ss = x + y) ==> (ss = a - ((b + x) + y)) ==> (s = a - b)")))),5,14,31,36,105;
                psum (1,n DIV (2 * SUC k + 1))
                (\d.
                     if ?k. ODD k /\ n DIV (k + 1) < d /\ d <= n DIV k
                     then mangoldt d
                     else (real_of_num 0)) =
                real_sub
                (psum (1,n)
                (\d.
                     real_mul
                     (real_pow (real_neg (real_of_num 1)) (d + 1))
                     (psi (n DIV d))))
                (psum (1,2 * SUC k)
                (\d.
                     real_mul
                     (real_pow (real_neg (real_of_num 1)) (d + 1))
                     (psi (n DIV d))))
                ==> psum (1,n DIV (2 * k + 1))
                    (\d.
                         if ?k.
                                ODD k /\
                                n DIV (k + 1) < d /\
                                d <= n DIV k
                         then mangoldt d
                         else (real_of_num 0)) =
                    real_sub
                    (psum (1,n)
                    (\d.
                         real_mul
                         (real_pow (real_neg (real_of_num 1)) (d + 1))
                         (psi (n DIV d))))
                    (psum (1,2 * k)
                    (\d.
                         real_mul
                         (real_pow (real_neg (real_of_num 1)) (d + 1))
                         (psi (n DIV d)))) [107]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) ((o) LAND_CONV (funpow 2 RAND_CONV)) TOP_DEPTH_CONV)
  [ARITH_RULE (parse_term "2 * SUC k = SUC(SUC(2 * k))"); sum]),5,14,31,36,106;
                (m - 2 + 2 * SUC k = n
                 ==> psum (1,n DIV (2 * SUC k + 1))
                     (\d.
                          if ?k.
                                 ODD k /\
                                 n DIV (k + 1) < d /\
                                 d <= n DIV k
                          then mangoldt d
                          else (real_of_num 0)) =
                     real_sub
                     (psum (1,n)
                     (\d.
                          real_mul
                          (real_pow (real_neg (real_of_num 1)) (d + 1))
                          (psi (n DIV d))))
                     (psum (1,2 * SUC k)
                     (\d.
                          real_mul
                          (real_pow (real_neg (real_of_num 1)) (d + 1))
                          (psi (n DIV d)))))
                ==> psum (1,n DIV (2 * k + 1))
                    (\d.
                         if ?k.
                                ODD k /\
                                n DIV (k + 1) < d /\
                                d <= n DIV k
                         then mangoldt d
                         else (real_of_num 0)) =
                    real_sub
                    (psum (1,n)
                    (\d.
                         real_mul
                         (real_pow (real_neg (real_of_num 1)) (d + 1))
                         (psi (n DIV d))))
                    (psum (1,2 * k)
                    (\d.
                         real_mul
                         (real_pow (real_neg (real_of_num 1)) (d + 1))
                         (psi (n DIV d)))) [108]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ANTS_TAC),5,14,31,36,38,107;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "SUC k")))),5,14,31,33,36,108;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_TAC),5,14,31,33,35;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "k:num")),5,14,31,33,34;
          (m - 2 < m
           ==> (!k.
                    m - 2 + 2 * k = n
                    ==> psum (1,n DIV (2 * k + 1))
                        (\d.
                             if ?k.
                                    ODD k /\
                                    n DIV (k + 1) < d /\
                                    d <= n DIV k
                             then mangoldt d
                             else (real_of_num 0)) =
                        real_sub
                        (psum (1,n)
                        (\d.
                             real_mul
                             (real_pow (real_neg (real_of_num 1))
                             (d + 1))
                             (psi (n DIV d))))
                        (psum (1,2 * k)
                        (\d.
                             real_mul
                             (real_pow (real_neg (real_of_num 1))
                             (d + 1))
                             (psi (n DIV d))))))
          ==> (!k.
                   m + 2 * k = n
                   ==> psum (1,n DIV (2 * k + 1))
                       (\d.
                            if ?k.
                                   ODD k /\
                                   n DIV (k + 1) < d /\
                                   d <= n DIV k
                            then mangoldt d
                            else (real_of_num 0)) =
                       real_sub
                       (psum (1,n)
                       (\d.
                            real_mul
                            (real_pow (real_neg (real_of_num 1))
                            (d + 1))
                            (psi (n DIV d))))
                       (psum (1,2 * k)
                       (\d.
                            real_mul
                            (real_pow (real_neg (real_of_num 1))
                            (d + 1))
                            (psi (n DIV d))))) [109]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "~(m = 0) ==> m - 2 < m")]),5,14,31,32;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "m - 2")))),5,14,31,109;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "m = 1")),5,14,15,30;
    qed
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "m = 0")),5,7,13;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC num_WF),5,6;
qed by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "n = 0")),2,4;
|miz}));;

let FACT_EXPAND_PSI = Miz3_inline.prove
 (`!n. ln(&(FACT(n))) - &2 * ln(&(FACT(n DIV 2))) =
          sum(1,n) (\d. --(&1) pow (d + 1) * psi(n DIV d))`,
  ("@binding:100/bertrand.ml:2196:4:FACT_EXPAND_PSI:0", {miz|!n. (ln (&(FACT n)) - &2 * ln (&(FACT (n DIV 2))) =
sum (1,n) (\d. -- &1 pow (d + 1) * psi (n DIV d)))
proof
  let n be num;
  sum (1,n DIV 2) (\d. mangoldt d * floor (&(n DIV 2) / &d)) =
  sum (1,n) (\d. mangoldt d * floor (&(n DIV 2) / &d)) [first]
  proof
    n = n DIV 2 + n - n DIV 2 [first2] by MESON_TAC [SUB_ADD; DIV_LE; ADD_SYM; NUM_REDUCE_CONV `2 = 0`];
    sum (1,n DIV 2) (\d. mangoldt d * floor (&(n DIV 2) / &d)) =
    sum (1,n DIV 2 + n - n DIV 2)
    (\d. mangoldt d * floor (&(n DIV 2) / &d)) [second]
    proof
      forall r.
          1 + n DIV 2 <= r /\ r < (1 + n DIV 2) + n - n DIV 2
          ==> (\d. mangoldt d * floor (&(n DIV 2) / &d)) r = &0 [sufficient4]
      proof
        let r be num;
        assume 1 + n DIV 2 <= r /\ r < (1 + n DIV 2) + n - n DIV 2 [hyp];
        0 < r /\ n DIV 2 < r [first3]
        proof
          1 + n DIV 2 <= r ==> 0 < r /\ n DIV 2 < r [sufficient8] by ARITH_TAC, hyp;
        qed by MATCH_MP_TAC, sufficient8, hyp;
        0 < r /\ n DIV 2 < r ==> &(n DIV 2) / &r < &1 [second2] by SIMP_TAC [REAL_LT_LDIV_EQ; REAL_OF_NUM_LT; REAL_MUL_LID];
        &(n DIV 2) / &r < &1 [sufficient7] by SUBGOAL_THEN `0 < r /\ n DIV 2 < r` MP_TAC, hyp, first3, second2;
        &0 <= &(n DIV 2) / &r /\ &(n DIV 2) / &r < &1 [sufficient6] by SIMP_TAC [REAL_LE_DIV; REAL_POS], hyp, sufficient7;
        mangoldt r = &0 \/ &0 <= &(n DIV 2) / &r /\ &(n DIV 2) / &r < &1 [sufficient5] by DISJ2_TAC, hyp, sufficient6;
      qed by REWRITE_TAC [REAL_ENTIRE; FLOOR_EQ_0], sufficient5;
      sum (1 + n DIV 2,n - n DIV 2)
      (\d. mangoldt d * floor (&(n DIV 2) / &d)) =
      &0 [sufficient3] by MATCH_MP_TAC SUM_EQ_0, sufficient4;
      sum (1,n DIV 2) (\d. mangoldt d * floor (&(n DIV 2) / &d)) =
      sum (1,n DIV 2) (\d. mangoldt d * floor (&(n DIV 2) / &d)) +
      sum (1 + n DIV 2,n - n DIV 2)
      (\d. mangoldt d * floor (&(n DIV 2) / &d)) [sufficient2] by MATCH_MP_TAC (REAL_ARITH `(b = &0) ==> (a = a + b)`), sufficient3;
    qed by REWRITE_TAC [GSYM SUM_SPLIT], sufficient2;
  qed by SUBGOAL_THEN `n = n DIV 2 + (n - n DIV 2)`
    (fun th -> GEN_REWRITE_TAC ((o) ((o) RAND_CONV LAND_CONV) RAND_CONV) [th]), first2, second;
  sum (1,n) (\d. mangoldt d * floor (&n / &d)) -
  &2 * sum (1,n) (\d. mangoldt d * floor (&(n DIV 2) / &d)) =
  sum (1,n) (\d. -- &1 pow (d + 1) * psi (n DIV d)) [second3]
  proof
    exists y.
        sum (1,n)
        (\n'.
             mangoldt n' *
             (floor (&n / &n') - &2 * floor (&(n DIV 2) / &n'))) =
        y /\
        y = sum (1,n) (\d. -- &1 pow (d + 1) * psi (n DIV d)) [sufficient11]
    proof
      take sum (1,n)
      (\d.
           if exists k. ODD k /\ n DIV (k + 1) < d /\ d <= n DIV k
           then mangoldt d
           else &0);
      thus sum (1,n)
      (\n'. mangoldt n' * (floor (&n / &n') - &2 * floor (&(n DIV 2) / &n'))) =
      sum (1,n)
      (\d.
           if exists k. ODD k /\ n DIV (k + 1) < d /\ d <= n DIV k
           then mangoldt d
           else &0)
      proof
        forall r.
            1 <= r /\ r < n + 1
            ==> (\n'.
                     mangoldt n' *
                     (floor (&n / &n') - &2 * floor (&(n DIV 2) / &n')))
                r =
                (\d.
                     if exists k. ODD k /\ n DIV (k + 1) < d /\ d <= n DIV k
                     then mangoldt d
                     else &0)
                r [sufficient13]
        proof
          let r be num;
          assume 1 <= r /\ r < n + 1 [hyp2];
          mangoldt r *
          (if exists k. ODD k /\ n DIV (k + 1) < r /\ r <= n DIV k
           then &1
           else &0) =
          (if exists k. ODD k /\ n DIV (k + 1) < r /\ r <= n DIV k
           then mangoldt r
           else &0) [sufficient15]
          proof
            cases;
            suppose exists k. ODD k /\ n DIV (k + 1) < r /\ r <= n DIV k [case_hyp];
            qed by ASM_REWRITE_TAC [REAL_MUL_RID; REAL_MUL_RZERO], case_hyp;
            suppose ~(exists k. ODD k /\ n DIV (k + 1) < r /\ r <= n DIV k) [case_hyp2];
            qed by ASM_REWRITE_TAC [REAL_MUL_RID; REAL_MUL_RZERO], case_hyp2;
          end;
          mangoldt r * (floor (&n / &r) - &2 * floor (&(n DIV 2) / &r)) =
          (if exists k. ODD k /\ n DIV (k + 1) < r /\ r <= n DIV k
           then mangoldt r
           else &0) [sufficient14] by ASM_SIMP_TAC
            [FLOOR_HALF_INTERVAL; ARITH_RULE `1 <= d ==> ~(d = 0)`], hyp2, sufficient15;
        qed by REWRITE_TAC [], sufficient14;
      qed by MATCH_MP_TAC SUM_EQ, sufficient13;
      thus sum (1,n)
      (\d.
           if exists k. ODD k /\ n DIV (k + 1) < d /\ d <= n DIV k
           then mangoldt d
           else &0) =
      sum (1,n) (\d. -- &1 pow (d + 1) * psi (n DIV d))
      proof
        (n + 2 * 0 = n
         ==> sum (1,n DIV (2 * 0 + 1))
             (\d.
                  if exists k. ODD k /\ n DIV (k + 1) < d /\ d <= n DIV k
                  then mangoldt d
                  else &0) =
             sum (1,n) (\d. -- &1 pow (d + 1) * psi (n DIV d)) -
             sum (1,2 * 0) (\d. -- &1 pow (d + 1) * psi (n DIV d)))
        ==> sum (1,n)
            (\d.
                 if exists k. ODD k /\ n DIV (k + 1) < d /\ d <= n DIV k
                 then mangoldt d
                 else &0) =
            sum (1,n) (\d. -- &1 pow (d + 1) * psi (n DIV d)) [sufficient12] by REWRITE_TAC [ADD_CLAUSES; MULT_CLAUSES; sum; REAL_SUB_RZERO; DIV_1];
      qed by MP_TAC
        (SPECL [`n:num`; `n:num`; `0`]
           SUM_EXPAND_LEMMA), sufficient12;
    end;
    sum (1,n)
    (\n'. mangoldt n' * (floor (&n / &n') - &2 * floor (&(n DIV 2) / &n'))) =
    sum (1,n) (\d. -- &1 pow (d + 1) * psi (n DIV d)) [sufficient10] by MATCH_MP_TAC EQ_TRANS, sufficient11;
    sum (1,n)
    (\n'.
         mangoldt n' * floor (&n / &n') -
         &2 * mangoldt n' * floor (&(n DIV 2) / &n')) =
    sum (1,n) (\d. -- &1 pow (d + 1) * psi (n DIV d)) [sufficient9] by REWRITE_TAC [REAL_ARITH `m * x - &2 * m * y = m * (x - &2 * y)`], sufficient10;
  qed by REWRITE_TAC [GSYM SUM_CMUL; GSYM SUM_SUB], sufficient9;
  sum (1,n) (\d. mangoldt d * floor (&n / &d)) -
  &2 * sum (1,n DIV 2) (\d. mangoldt d * floor (&(n DIV 2) / &d)) =
  sum (1,n) (\d. -- &1 pow (d + 1) * psi (n DIV d)) [sufficient] by SUBGOAL_THEN
    `sum (1,n DIV 2) (\d. mangoldt d * floor (&(n DIV 2) / &d)) =
      sum (1,n) (\d. mangoldt d * floor (&(n DIV 2) / &d))`
    SUBST1_TAC, first, second3;
qed by REWRITE_TAC [MANGOLDT], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Show that we can get bounds by cutting off at odd/even points.            *)
(* ------------------------------------------------------------------------- *)

let PSI_MONO = Miz3_inline.prove
 (`!m n. m <= n ==> psi(m) <= psi(n)`,
  ("@binding:100/bertrand.ml:2236:4:PSI_MONO:0", {miz|forall m n. m <= n ==> psi m <= psi n
proof
  forall m n d.
      n = m + d
      ==> sum (1,m) (\d. mangoldt d) <=
          sum (1,m) (\d. mangoldt d) + sum (1 + m,d) (\d. mangoldt d) [sufficient2]
  proof
    let m n d be num;
    assume n = m + d [hyp];
    forall n. 1 + m <= n ==> &0 <= (\d. mangoldt d) n [sufficient4] by REWRITE_TAC [MANGOLDT_POS];
    &0 <= sum (1 + m,d) (\d. mangoldt d) [sufficient3] by MATCH_MP_TAC SUM_POS_GEN, sufficient4;
  qed by REWRITE_TAC [REAL_LE_ADDR], sufficient3;
  forall m n d.
      n = m + d
      ==> sum (1,m) (\d. mangoldt d) <= sum (1,m + d) (\d. mangoldt d) [sufficient] by REWRITE_TAC [GSYM SUM_SPLIT], sufficient2;
qed by SIMP_TAC [LE_EXISTS; LEFT_IMP_EXISTS_THM; psi], sufficient;
|miz}));;

let PSI_POS = Miz3_inline.prove
 (`!n. &0 <= psi(n)`,
  ("@binding:100/bertrand.ml:2243:4:PSI_POS:0", {miz|forall n. &0 <= psi n
proof
  psi 0 = &0 [sufficient] by REWRITE_TAC (Stdlib.List.cons LN_1 (PSI_LIST 0));
qed by SUBGOAL_THEN `psi(0) = &0`
  (fun th -> MESON_TAC [th; PSI_MONO; LE_0]), sufficient;
|miz}));;

let PSI_EXPANSION_CUTOFF = Miz3_inline.prove
 (`!n m p. m <= p
         ==> sum(1,2 * m) (\d. --(&1) pow (d + 1) * psi(n DIV d))
               <= sum(1,2 * p) (\d. --(&1) pow (d + 1) * psi(n DIV d)) /\
             sum(1,2 * p + 1) (\d. --(&1) pow (d + 1) * psi(n DIV d))
               <= sum(1,2 * m + 1) (\d. --(&1) pow (d + 1) * psi(n DIV d))`,
  ("@binding:100/bertrand.ml:2248:4:PSI_EXPANSION_CUTOFF:0", {miz|!n m p. (m <= p
==> sum (1,2 * m) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
    sum (1,2 * p) (\d. -- &1 pow (d + 1) * psi (n DIV d)) /\
    sum (1,2 * p + 1) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
    sum (1,2 * m + 1) (\d. -- &1 pow (d + 1) * psi (n DIV d)))
proof
  let n be num;
  forall m d.
      sum (1,2 * m) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
      sum (1,2 * (m + d)) (\d. -- &1 pow (d + 1) * psi (n DIV d)) /\
      sum (1,2 * (m + d) + 1) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
      sum (1,2 * m + 1) (\d. -- &1 pow (d + 1) * psi (n DIV d)) [sufficient3]
  proof
    let m be num;
    sum (1,2 * m) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
    sum (1,2 * (m + 0)) (\d. -- &1 pow (d + 1) * psi (n DIV d)) /\
    sum (1,2 * (m + 0) + 1) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
    sum (1,2 * m + 1) (\d. -- &1 pow (d + 1) * psi (n DIV d)) [base] by REWRITE_TAC [ADD_CLAUSES; REAL_LE_REFL];
    now [step]
      let d be num;
      assume sum (1,2 * m) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
      sum (1,2 * (m + d)) (\d. -- &1 pow (d + 1) * psi (n DIV d)) /\
      sum (1,2 * (m + d) + 1) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
      sum (1,2 * m + 1) (\d. -- &1 pow (d + 1) * psi (n DIV d)) [hyp];
      thus sum (1,2 * m) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
      sum (1,2 * (m + SUC d)) (\d. -- &1 pow (d + 1) * psi (n DIV d)) /\
      sum (1,2 * (m + SUC d) + 1) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
      sum (1,2 * m + 1) (\d. -- &1 pow (d + 1) * psi (n DIV d))
      proof
        psi (n DIV (1 + SUC (2 * (m + d)))) <= psi (n DIV (1 + 2 * (m + d))) /\
        psi (n DIV (1 + SUC (2 * (m + d) + 1))) <=
        psi (n DIV (1 + 2 * (m + d) + 1)) [sufficient9]
        proof
          thus psi (n DIV (1 + SUC (2 * (m + d)))) <= psi (n DIV (1 + 2 * (m + d)))
          proof
            ~(1 + 2 * (m + d) = 0) /\ 1 + 2 * (m + d) <= 1 + SUC (2 * (m + d)) [sufficient13] by ARITH_TAC, hyp;
            n DIV (1 + SUC (2 * (m + d))) <= n DIV (1 + 2 * (m + d)) [sufficient12] by MATCH_MP_TAC DIV_MONO2, sufficient13;
          qed by MATCH_MP_TAC PSI_MONO, sufficient12;
          thus psi (n DIV (1 + SUC (2 * (m + d) + 1))) <=
          psi (n DIV (1 + 2 * (m + d) + 1))
          proof
            ~(1 + 2 * (m + d) + 1 = 0) /\
            1 + 2 * (m + d) + 1 <= 1 + SUC (2 * (m + d) + 1) [sufficient11] by ARITH_TAC, hyp;
            n DIV (1 + SUC (2 * (m + d) + 1)) <= n DIV (1 + 2 * (m + d) + 1) [sufficient10] by MATCH_MP_TAC DIV_MONO2, sufficient11;
          qed by MATCH_MP_TAC PSI_MONO, sufficient10;
        end;
        &0 <=
        psi (n DIV (1 + 2 * (m + d))) + --psi (n DIV (1 + SUC (2 * (m + d)))) /\
        &0 <=
        psi (n DIV (1 + 2 * (m + d) + 1)) +
        --psi (n DIV (1 + SUC (2 * (m + d) + 1))) [sufficient8] by REWRITE_TAC [REAL_ARITH `&0 <= a + --b <=> b <= a`], sufficient9;
        &0 <=
        &1 pow ((1 + 2 * (m + d)) + 1) * psi (n DIV (1 + 2 * (m + d))) +
        --(&1 pow ((1 + SUC (2 * (m + d))) + 1)) *
        psi (n DIV (1 + SUC (2 * (m + d)))) /\
        &0 <=
        --(--(&1 pow ((1 + 2 * (m + d) + 1) + 1)) *
           psi (n DIV (1 + 2 * (m + d) + 1))) +
        --(&1 pow ((1 + SUC (2 * (m + d) + 1)) + 1) *
           psi (n DIV (1 + SUC (2 * (m + d) + 1)))) [sufficient7] by REWRITE_TAC [REAL_POW_ONE; REAL_MUL_LID; REAL_MUL_LNEG; REAL_NEG_NEG], sufficient8;
        &0 <=
        -- &1 pow ((1 + 2 * (m + d)) + 1) * psi (n DIV (1 + 2 * (m + d))) +
        -- &1 pow ((1 + SUC (2 * (m + d))) + 1) *
        psi (n DIV (1 + SUC (2 * (m + d)))) /\
        &0 <=
        --(-- &1 pow ((1 + 2 * (m + d) + 1) + 1) *
           psi (n DIV (1 + 2 * (m + d) + 1))) +
        --(-- &1 pow ((1 + SUC (2 * (m + d) + 1)) + 1) *
           psi (n DIV (1 + SUC (2 * (m + d) + 1)))) [sufficient6] by REWRITE_TAC [REAL_POW_NEG; EVEN_ADD; EVEN_MULT; ARITH_EVEN; EVEN], sufficient7;
        sum (1,2 * m) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
        (sum (1,2 * (m + d)) (\d. -- &1 pow (d + 1) * psi (n DIV d)) +
         -- &1 pow ((1 + 2 * (m + d)) + 1) * psi (n DIV (1 + 2 * (m + d)))) +
        -- &1 pow ((1 + SUC (2 * (m + d))) + 1) *
        psi (n DIV (1 + SUC (2 * (m + d)))) /\
        (sum (1,2 * (m + d) + 1) (\d. -- &1 pow (d + 1) * psi (n DIV d)) +
         -- &1 pow ((1 + 2 * (m + d) + 1) + 1) *
         psi (n DIV (1 + 2 * (m + d) + 1))) +
        -- &1 pow ((1 + SUC (2 * (m + d) + 1)) + 1) *
        psi (n DIV (1 + SUC (2 * (m + d) + 1))) <=
        sum (1,2 * m + 1) (\d. -- &1 pow (d + 1) * psi (n DIV d)) [sufficient5] by FIRST_ASSUM
          ((o) MATCH_MP_TAC
             (MATCH_MP
                (REAL_ARITH
                   `s1 <= s1' /\ s2' <= s2
            ==> &0 <= a + b /\ &0 <= --c + --d
                ==> s1 <= (s1' + a) + b /\ (s2' + c) + d <= s2`))), hyp, sufficient6;
        sum (1,2 * m) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
        sum (1,2 * SUC (m + d)) (\d. -- &1 pow (d + 1) * psi (n DIV d)) /\
        sum (1,2 * SUC (m + d) + 1) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
        sum (1,2 * m + 1) (\d. -- &1 pow (d + 1) * psi (n DIV d)) [sufficient4] by REWRITE_TAC
          [ARITH_RULE `2 * SUC n = SUC(SUC(2 * n))`;
          ARITH_RULE `SUC(SUC n) + 1 = SUC(SUC(n + 1))`;
          sum], sufficient5;
      qed by REWRITE_TAC [ADD_CLAUSES; REAL_LE_REFL], sufficient4;
    end;
  qed by INDUCT_TAC, base, step;
  forall m d p.
      p = m + d
      ==> sum (1,2 * m) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
          sum (1,2 * (m + d)) (\d. -- &1 pow (d + 1) * psi (n DIV d)) /\
          sum (1,2 * (m + d) + 1) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
          sum (1,2 * m + 1) (\d. -- &1 pow (d + 1) * psi (n DIV d)) [sufficient2] by SIMP_TAC [LEFT_FORALL_IMP_THM; EXISTS_REFL], sufficient3;
  forall m p d.
      p = m + d
      ==> sum (1,2 * m) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
          sum (1,2 * (m + d)) (\d. -- &1 pow (d + 1) * psi (n DIV d)) /\
          sum (1,2 * (m + d) + 1) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
          sum (1,2 * m + 1) (\d. -- &1 pow (d + 1) * psi (n DIV d)) [sufficient] by GEN_REWRITE_TAC BINDER_CONV [SWAP_FORALL_THM], sufficient2;
qed by SIMP_TAC [LE_EXISTS; LEFT_IMP_EXISTS_THM], sufficient;
|miz}));;

let FACT_PSI_BOUND_ODD = Miz3_inline.prove
 (`!n k. ODD(k)
         ==> ln(&(FACT n)) - &2 * ln(&(FACT (n DIV 2)))
             <= sum(1,k) (\d. --(&1) pow (d + 1) * psi(n DIV d))`,
  ("@binding:100/bertrand.ml:2271:4:FACT_PSI_BOUND_ODD:0", {miz|!n k. (ODD k
==> ln (&(FACT n)) - &2 * ln (&(FACT (n DIV 2))) <=
    sum (1,k) (\d. -- &1 pow (d + 1) * psi (n DIV d)))
proof
  let n k be num;
  assume ODD k [hyp];
  sum (1,n) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
  sum (1,k) (\d. -- &1 pow (d + 1) * psi (n DIV d)) [sufficient]
  proof
    cases;
    suppose k <= n [case_hyp];
      now [sufficient3]
        let m be num;
        assume SUC (2 * m) <= n [hyp2];
        thus sum (1,n) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
        sum (1,SUC (2 * m)) (\d. -- &1 pow (d + 1) * psi (n DIV d))
        proof
          exists y.
              sum (1,n) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <= y /\
              y <= sum (1,SUC (2 * m)) (\d. -- &1 pow (d + 1) * psi (n DIV d)) [sufficient4]
          proof
            take sum (1,SUC (2 * n DIV 2)) (\d. -- &1 pow (d + 1) * psi (n DIV d));
            thus sum (1,n) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
            sum (1,SUC (2 * n DIV 2)) (\d. -- &1 pow (d + 1) * psi (n DIV d))
            proof
              now [sufficient10]
                let r q be num;
                assume n DIV 2 = q [hyp3];
                assume n MOD 2 = r [hyp4];
                thus n = q * 2 + r /\ r < 2
                ==> sum (1,n) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
                    sum (1,SUC (2 * q)) (\d. -- &1 pow (d + 1) * psi (n DIV d))
                proof
                  sum (1,q * 2 + 0) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
                  sum (1,SUC (2 * q)) (\d. -- &1 pow (d + 1) * psi (n DIV d)) [first]
                  proof
                    &0 <= -- &1 pow SUC (1 + q * 2) * psi (n DIV (1 + q * 2)) [sufficient14] by REWRITE_TAC [REAL_POW_NEG; EVEN; EVEN_ADD; EVEN_MULT; ARITH_EVEN; REAL_POW_ONE; REAL_MUL_LID; PSI_POS];
                    sum (1,q * 2 + 0) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
                    sum (1,q * 2 + 1) (\d. -- &1 pow (d + 1) * psi (n DIV d)) [sufficient13] by REWRITE_TAC [GSYM ADD1; ADD_CLAUSES; sum; REAL_LE_ADDR], sufficient14;
                  qed by REWRITE_TAC [ADD1; MULT_AC; REAL_LE_REFL], sufficient13;
                  sum (1,q * 2 + 1) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
                  sum (1,SUC (2 * q)) (\d. -- &1 pow (d + 1) * psi (n DIV d)) [second] by REWRITE_TAC [ADD1; MULT_AC; REAL_LE_REFL];
                  r = 0 \/ r = 1
                  ==> sum (1,q * 2 + r) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
                      sum (1,SUC (2 * q)) (\d. -- &1 pow (d + 1) * psi (n DIV d)) [sufficient12] by DISCH_THEN (DISJ_CASES_THEN SUBST_ALL_TAC), hyp2, hyp3, hyp4, first, second;
                  r < 2
                  ==> sum (1,q * 2 + r) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
                      sum (1,SUC (2 * q)) (\d. -- &1 pow (d + 1) * psi (n DIV d)) [sufficient11] by REWRITE_TAC [ARITH_RULE `r < 2 <=> (r = 0) \/ (r = 1)`], sufficient12;
                qed by DISCH_THEN
                  (CONJUNCTS_THEN2
                     (fun th ->
                        GEN_REWRITE_TAC ((o) ((o) LAND_CONV LAND_CONV) RAND_CONV) [th])
                     MP_TAC), hyp2, hyp3, hyp4, sufficient11;
              end;
              n = n DIV 2 * 2 + n MOD 2 /\ n MOD 2 < 2
              ==> sum (1,n) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
                  sum (1,SUC (2 * n DIV 2)) (\d. -- &1 pow (d + 1) * psi (n DIV d)) [sufficient9] by MAP_EVERY ABBREV_TAC [`q = n DIV 2`; `r = n MOD 2`], hyp2, sufficient10;
              (~(2 = 0) ==> n = n DIV 2 * 2 + n MOD 2 /\ n MOD 2 < 2)
              ==> sum (1,n) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
                  sum (1,SUC (2 * n DIV 2)) (\d. -- &1 pow (d + 1) * psi (n DIV d)) [sufficient8] by REWRITE_TAC [ARITH_EQ], sufficient9;
            qed by MP_TAC (SPECL [`n:num`; `2`] DIVISION), hyp2, sufficient8;
            thus sum (1,SUC (2 * n DIV 2)) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
            sum (1,SUC (2 * m)) (\d. -- &1 pow (d + 1) * psi (n DIV d))
            proof
              SUC (2 * m) <= n ==> 2 * m <= n [sufficient7] by ARITH_TAC;
              2 * m <= n [sufficient6] by MATCH_MP_TAC, sufficient7, hyp2;
              m <= n DIV 2 [sufficient5] by SIMP_TAC [LE_RDIV_EQ; ARITH_EQ], hyp2, sufficient6;
            qed by SUBGOAL_THEN `m <= n DIV 2`
              (fun th -> SIMP_TAC [th; ADD1; PSI_EXPANSION_CUTOFF]), hyp2, sufficient5;
          end;
        qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient4;
      end;
      (exists m. k = SUC (2 * m))
      ==> sum (1,n) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
          sum (1,k) (\d. -- &1 pow (d + 1) * psi (n DIV d)) [sufficient2] by DISCH_THEN (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC), case_hyp, sufficient3;
    qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [ODD_EXISTS])), hyp, case_hyp, sufficient2;
    suppose ~(k <= n) [case_hyp2];
      forall r.
          1 + n <= r /\ r < 1 + k ==> -- &1 pow (r + 1) * psi (n DIV r) = &0 [sufficient17]
      proof
        let r be num;
        assume 1 + n <= r /\ r < 1 + k [hyp7];
        n DIV r = 0 [first2] by ASM_MESON_TAC
          [DIV_EQ_0; ARITH_RULE `1 + n <= r ==> n < r /\ ~(r = 0)`], hyp, case_hyp2, hyp7;
        psi 0 = &0 [second2] by REWRITE_TAC (Stdlib.List.cons LN_1 (PSI_LIST 0));
        psi (n DIV r) = &0 [sufficient19] by SUBGOAL_THEN `n DIV r = 0` SUBST1_TAC, hyp, case_hyp2, hyp7, first2, second2;
        -- &1 pow (r + 1) = &0 \/ psi (n DIV r) = &0 [sufficient18] by DISJ2_TAC, hyp, case_hyp2, hyp7, sufficient19;
      qed by REWRITE_TAC [REAL_ENTIRE], sufficient18;
      n <= k /\
      (forall r.
           1 + n <= r /\ r < 1 + k
           ==> (\d. -- &1 pow (d + 1) * psi (n DIV d)) r = &0) [sufficient16] by ASM_SIMP_TAC [ARITH_RULE `~(k <= n) ==> n <= k:num`], hyp, case_hyp2, sufficient17;
      sum (1,k) (\d. -- &1 pow (d + 1) * psi (n DIV d)) =
      sum (1,n) (\d. -- &1 pow (d + 1) * psi (n DIV d)) [sufficient15] by MATCH_MP_TAC SUM_MORETERMS_EQ, sufficient16;
    qed by MATCH_MP_TAC (REAL_ARITH `(b = a) ==> a <= b`), sufficient15;
  end;
qed by REWRITE_TAC [FACT_EXPAND_PSI], sufficient;
|miz}));;

let FACT_PSI_BOUND_EVEN = Miz3_inline.prove
 (`!n k. EVEN(k)
         ==> sum(1,k) (\d. --(&1) pow (d + 1) * psi(n DIV d))
             <= ln(&(FACT n)) - &2 * ln(&(FACT (n DIV 2)))`,
  ("@binding:100/bertrand.ml:2308:4:FACT_PSI_BOUND_EVEN:0", {miz|!n k. (EVEN k
==> sum (1,k) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
    ln (&(FACT n)) - &2 * ln (&(FACT (n DIV 2))))
proof
  let n k be num;
  assume EVEN k [hyp];
  sum (1,k) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
  sum (1,n) (\d. -- &1 pow (d + 1) * psi (n DIV d)) [sufficient]
  proof
    cases;
    suppose k <= n [case_hyp];
      now [sufficient3]
        let m be num;
        assume 2 * m <= n [hyp2];
        thus sum (1,2 * m) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
        sum (1,n) (\d. -- &1 pow (d + 1) * psi (n DIV d))
        proof
          exists y.
              sum (1,2 * m) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <= y /\
              y <= sum (1,n) (\d. -- &1 pow (d + 1) * psi (n DIV d)) [sufficient4]
          proof
            take sum (1,2 * n DIV 2) (\d. -- &1 pow (d + 1) * psi (n DIV d));
            thus sum (1,2 * m) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
            sum (1,2 * n DIV 2) (\d. -- &1 pow (d + 1) * psi (n DIV d))
            proof
              m <= n DIV 2 [sufficient12] by SIMP_TAC [LE_RDIV_EQ; ARITH_EQ], hyp2, hyp2;
            qed by SUBGOAL_THEN `m <= n DIV 2`
              (fun th -> SIMP_TAC [th; ADD1; PSI_EXPANSION_CUTOFF]), hyp2, sufficient12;
            thus sum (1,2 * n DIV 2) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
            sum (1,n) (\d. -- &1 pow (d + 1) * psi (n DIV d))
            proof
              now [sufficient7]
                let r q be num;
                assume n DIV 2 = q [hyp3];
                assume n MOD 2 = r [hyp4];
                thus n = q * 2 + r /\ r < 2
                ==> sum (1,2 * q) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
                    sum (1,n) (\d. -- &1 pow (d + 1) * psi (n DIV d))
                proof
                  sum (1,2 * q) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
                  sum (1,q * 2 + 0) (\d. -- &1 pow (d + 1) * psi (n DIV d)) [first] by REWRITE_TAC [ADD1; MULT_AC; ADD_CLAUSES; REAL_LE_REFL];
                  sum (1,2 * q) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
                  sum (1,q * 2 + 1) (\d. -- &1 pow (d + 1) * psi (n DIV d)) [second]
                  proof
                    &0 <= -- &1 pow SUC (1 + q * 2) * psi (n DIV (1 + q * 2)) [sufficient11] by REWRITE_TAC [REAL_POW_NEG; EVEN; EVEN_ADD; EVEN_MULT; ARITH_EVEN; REAL_POW_ONE; REAL_MUL_LID; PSI_POS];
                    sum (1,q * 2) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
                    sum (1,q * 2 + 1) (\d. -- &1 pow (d + 1) * psi (n DIV d)) [sufficient10] by REWRITE_TAC [GSYM ADD1; ADD_CLAUSES; sum; REAL_LE_ADDR], sufficient11;
                  qed by REWRITE_TAC [ADD1; MULT_AC; ADD_CLAUSES; REAL_LE_REFL], sufficient10;
                  r = 0 \/ r = 1
                  ==> sum (1,2 * q) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
                      sum (1,q * 2 + r) (\d. -- &1 pow (d + 1) * psi (n DIV d)) [sufficient9] by DISCH_THEN (DISJ_CASES_THEN SUBST_ALL_TAC), hyp2, hyp3, hyp4, first, second;
                  r < 2
                  ==> sum (1,2 * q) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
                      sum (1,q * 2 + r) (\d. -- &1 pow (d + 1) * psi (n DIV d)) [sufficient8] by REWRITE_TAC [ARITH_RULE `r < 2 <=> (r = 0) \/ (r = 1)`], sufficient9;
                qed by DISCH_THEN
                  (CONJUNCTS_THEN2
                     (fun th ->
                        GEN_REWRITE_TAC ((o) ((o) RAND_CONV LAND_CONV) RAND_CONV) [th])
                     MP_TAC), hyp2, hyp3, hyp4, sufficient8;
              end;
              n = n DIV 2 * 2 + n MOD 2 /\ n MOD 2 < 2
              ==> sum (1,2 * n DIV 2) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
                  sum (1,n) (\d. -- &1 pow (d + 1) * psi (n DIV d)) [sufficient6] by MAP_EVERY ABBREV_TAC [`q = n DIV 2`; `r = n MOD 2`], hyp2, sufficient7;
              (~(2 = 0) ==> n = n DIV 2 * 2 + n MOD 2 /\ n MOD 2 < 2)
              ==> sum (1,2 * n DIV 2) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
                  sum (1,n) (\d. -- &1 pow (d + 1) * psi (n DIV d)) [sufficient5] by REWRITE_TAC [ARITH_EQ], sufficient6;
            qed by MP_TAC (SPECL [`n:num`; `2`] DIVISION), hyp2, sufficient5;
          end;
        qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient4;
      end;
      (exists m. k = 2 * m)
      ==> sum (1,k) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
          sum (1,n) (\d. -- &1 pow (d + 1) * psi (n DIV d)) [sufficient2] by DISCH_THEN (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC), case_hyp, sufficient3;
    qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [EVEN_EXISTS])), hyp, case_hyp, sufficient2;
    suppose ~(k <= n) [case_hyp2];
      forall r.
          1 + n <= r /\ r < 1 + k ==> -- &1 pow (r + 1) * psi (n DIV r) = &0 [sufficient15]
      proof
        let r be num;
        assume 1 + n <= r /\ r < 1 + k [hyp7];
        n DIV r = 0 [first2] by ASM_MESON_TAC
          [DIV_EQ_0; ARITH_RULE `1 + n <= r ==> n < r /\ ~(r = 0)`], hyp, case_hyp2, hyp7;
        psi 0 = &0 [second2] by REWRITE_TAC (Stdlib.List.cons LN_1 (PSI_LIST 0));
        psi (n DIV r) = &0 [sufficient17] by SUBGOAL_THEN `n DIV r = 0` SUBST1_TAC, hyp, case_hyp2, hyp7, first2, second2;
        -- &1 pow (r + 1) = &0 \/ psi (n DIV r) = &0 [sufficient16] by DISJ2_TAC, hyp, case_hyp2, hyp7, sufficient17;
      qed by REWRITE_TAC [REAL_ENTIRE], sufficient16;
      n <= k /\
      (forall r.
           1 + n <= r /\ r < 1 + k
           ==> (\d. -- &1 pow (d + 1) * psi (n DIV d)) r = &0) [sufficient14] by ASM_SIMP_TAC [ARITH_RULE `~(k <= n) ==> n <= k:num`], hyp, case_hyp2, sufficient15;
      sum (1,k) (\d. -- &1 pow (d + 1) * psi (n DIV d)) =
      sum (1,n) (\d. -- &1 pow (d + 1) * psi (n DIV d)) [sufficient13] by MATCH_MP_TAC SUM_MORETERMS_EQ, sufficient14;
    qed by MATCH_MP_TAC (REAL_ARITH `(a = b) ==> a <= b`), sufficient13;
  end;
qed by REWRITE_TAC [FACT_EXPAND_PSI], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* In particular, we will use these.                                         *)
(* ------------------------------------------------------------------------- *)

let FACT_PSI_BOUND_2_3 = Miz3_inline.prove
 (`!n. psi(n) - psi(n DIV 2)
       <= ln(&(FACT n)) - &2 * ln(&(FACT (n DIV 2))) /\
       ln(&(FACT n)) - &2 * ln(&(FACT (n DIV 2)))
       <= psi(n) - psi(n DIV 2) + psi(n DIV 3)`,
  ("@binding:100/bertrand.ml:2349:4:FACT_PSI_BOUND_2_3:0", {miz|!n. (psi n - psi (n DIV 2) <= ln (&(FACT n)) - &2 * ln (&(FACT (n DIV 2))) /\
ln (&(FACT n)) - &2 * ln (&(FACT (n DIV 2))) <=
psi n - psi (n DIV 2) + psi (n DIV 3))
proof
  let n be num;
  ln (&(FACT n)) - &2 * ln (&(FACT (n DIV 2))) <=
  (-- &1 pow 2 * psi n + -- &1 pow 3 * psi (n DIV 2)) +
  -- &1 pow 4 * psi (n DIV 3)
  ==> -- &1 pow 2 * psi n + -- &1 pow 3 * psi (n DIV 2) <=
      ln (&(FACT n)) - &2 * ln (&(FACT (n DIV 2)))
  ==> psi n - psi (n DIV 2) <=
      ln (&(FACT n)) - &2 * ln (&(FACT (n DIV 2))) /\
      ln (&(FACT n)) - &2 * ln (&(FACT (n DIV 2))) <=
      psi n - psi (n DIV 2) + psi (n DIV 3) [sufficient5] by (REWRITE_TAC [REAL_POW_NEG; ARITH; REAL_POW_ONE; REAL_MUL_LID] THEN REAL_ARITH_TAC);
  ln (&(FACT n)) - &2 * ln (&(FACT (n DIV 2))) <=
  ((&0 + (\d. -- &1 pow (d + 1) * psi (n DIV d)) (1 + 0)) +
   (\d. -- &1 pow (d + 1) * psi (n DIV d)) (1 + 1)) +
  (\d. -- &1 pow (d + 1) * psi (n DIV d)) (1 + 2)
  ==> (&0 + (\d. -- &1 pow (d + 1) * psi (n DIV d)) (1 + 0)) +
      (\d. -- &1 pow (d + 1) * psi (n DIV d)) (1 + 1) <=
      ln (&(FACT n)) - &2 * ln (&(FACT (n DIV 2)))
  ==> psi n - psi (n DIV 2) <=
      ln (&(FACT n)) - &2 * ln (&(FACT (n DIV 2))) /\
      ln (&(FACT n)) - &2 * ln (&(FACT (n DIV 2))) <=
      psi n - psi (n DIV 2) + psi (n DIV 3) [sufficient4] by REWRITE_TAC [ARITH; REAL_ADD_LID; DIV_1], sufficient5;
  ln (&(FACT n)) - &2 * ln (&(FACT (n DIV 2))) <=
  sum (1,3) (\d. -- &1 pow (d + 1) * psi (n DIV d))
  ==> sum (1,2) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
      ln (&(FACT n)) - &2 * ln (&(FACT (n DIV 2)))
  ==> psi n - psi (n DIV 2) <=
      ln (&(FACT n)) - &2 * ln (&(FACT (n DIV 2))) /\
      ln (&(FACT n)) - &2 * ln (&(FACT (n DIV 2))) <=
      psi n - psi (n DIV 2) + psi (n DIV 3) [sufficient3] by CONV_TAC (ONCE_DEPTH_CONV REAL_SUM_CONV), sufficient4;
  (ODD 3
   ==> ln (&(FACT n)) - &2 * ln (&(FACT (n DIV 2))) <=
       sum (1,3) (\d. -- &1 pow (d + 1) * psi (n DIV d)))
  ==> (EVEN 2
       ==> sum (1,2) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
           ln (&(FACT n)) - &2 * ln (&(FACT (n DIV 2))))
  ==> psi n - psi (n DIV 2) <=
      ln (&(FACT n)) - &2 * ln (&(FACT (n DIV 2))) /\
      ln (&(FACT n)) - &2 * ln (&(FACT (n DIV 2))) <=
      psi n - psi (n DIV 2) + psi (n DIV 3) [sufficient2] by REWRITE_TAC [ARITH], sufficient3;
  (EVEN 2
   ==> sum (1,2) (\d. -- &1 pow (d + 1) * psi (n DIV d)) <=
       ln (&(FACT n)) - &2 * ln (&(FACT (n DIV 2))))
  ==> psi n - psi (n DIV 2) <=
      ln (&(FACT n)) - &2 * ln (&(FACT (n DIV 2))) /\
      ln (&(FACT n)) - &2 * ln (&(FACT (n DIV 2))) <=
      psi n - psi (n DIV 2) + psi (n DIV 3) [sufficient] by MP_TAC (SPECL [`n:num`; `3`] FACT_PSI_BOUND_ODD), sufficient2;
qed by MP_TAC (SPECL [`n:num`; `2`] FACT_PSI_BOUND_EVEN), sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence get a good lower bound on psi(n) - psi(n/2).                        *)
(* ------------------------------------------------------------------------- *)

let PSI_DOUBLE_LEMMA = Miz3_inline.prove
 (`!n. n >= 1200 ==> &n / &6 <= psi(n) - psi(n DIV 2)`,
  ("@binding:100/bertrand.ml:2367:4:PSI_DOUBLE_LEMMA:0", {miz|forall n. n >= 1200 ==> &n / &6 <= psi n - psi (n DIV 2)
proof
  let n be num;
  assume n >= 1200 [hyp];
  exists y.
      &n / &6 + psi (n DIV 3) <= y /\
      y <= ln (&(FACT n)) - &2 * ln (&(FACT (n DIV 2))) [sufficient3]
  proof
    take &n / &6 + &n / &2;
    thus &n / &6 + psi (n DIV 3) <= &n / &6 + &n / &2
    proof
      exists y. &3 / &2 * &(n DIV 3) <= y /\ y <= &n / &2 [sufficient35]
      proof
        take &3 / &2 * &n / &3;
        thus &3 / &2 * &(n DIV 3) <= &3 / &2 * &n / &3
        proof
          n DIV 3 * 3 <= n [sufficient41] by (MP_TAC (SPECL [`n:num`; `3`] DIVISION) THEN ARITH_TAC), hyp;
          &(n DIV 3) * &3 <= &n [sufficient40] by REWRITE_TAC [REAL_OF_NUM_MUL; REAL_OF_NUM_LE], sufficient41;
          &(n DIV 3) <= &n / &3 [sufficient39] by SIMP_TAC [REAL_LE_RDIV_EQ; REAL_OF_NUM_LT; ARITH], hyp, sufficient40;
          &0 <= &3 / &2 /\ &(n DIV 3) <= &n / &3 [sufficient38] by CONV_TAC REAL_RAT_REDUCE_CONV, hyp, sufficient39;
        qed by MATCH_MP_TAC REAL_LE_LMUL, sufficient38;
        thus &3 / &2 * &n / &3 <= &n / &2
        proof
          &n * inv (&3) * &3 * inv (&2) <= &n * inv (&2) [sufficient37] by (CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC [REAL_LE_REFL]), hyp;
          &n / &3 * &3 / &2 <= &n / &2 [sufficient36] by REWRITE_TAC [real_div; GSYM REAL_MUL_ASSOC], sufficient37;
        qed by ONCE_REWRITE_TAC [REAL_MUL_SYM], sufficient36;
      end;
      &3 / &2 * &(n DIV 3) <= &n / &2 [sufficient34] by MATCH_MP_TAC REAL_LE_TRANS, sufficient35;
      psi (n DIV 3) <= &3 / &2 * &(n DIV 3) ==> psi (n DIV 3) <= &n / &2 [sufficient33] by MATCH_MP_TAC (REAL_ARITH `a <= b ==> x <= a ==> x <= b`), sufficient34;
      psi (n DIV 3) <= &n / &2 [sufficient32] by MP_TAC (SPEC `n DIV 3` PSI_UBOUND_3_2), hyp, sufficient33;
    qed by REWRITE_TAC [REAL_LE_LADD], sufficient32;
    thus &n / &6 + &n / &2 <= ln (&(FACT n)) - &2 * ln (&(FACT (n DIV 2)))
    proof
      exists y.
          &4 * ln (&n) + &3 <= y /\
          y <= &n * (ln (&2) - (inv (&6) + inv (&2))) [sufficient8]
      proof
        take &n * &1 / &38;
        thus &4 * ln (&n) + &3 <= &n * &1 / &38
        proof
          1200 <= n [fact] by MATCH_MP (ARITH_RULE `n >= b ==> b <= n:num`), hyp;
          &1200 - &1 <= &n - &1
          ==> &4 * ln (&1 + &n - &1) + &3 <= (&1 + &n - &1) * &1 / &38 [sufficient16]
          proof
            set x = &n - &1 [definition];
            &n - &1 = x [fold] by SYM, definition;
            now [sufficient23]
              assume forall x.
                  &0 < &1 + x
                  ==> ((\x. (&1 + x) * &1 / &38 - (&4 * ln (&1 + x) + &3)) diffl
                       &1 / &38 - inv (&1 + x) * &4)
                      x [hyp2];
              thus &4 * ln (&1 + &1199) + &3 <= (&1 + &1199) * &1 / &38 /\
              (forall x.
                   &1199 <= x
                   ==> ((\x. (&1 + x) * &1 / &38 - (&4 * ln (&1 + x) + &3)) diffl
                        (\x. &1 / &38 - inv (&1 + x) * &4) x)
                       x) /\
              (forall x. &1199 <= x ==> &0 <= (\x. &1 / &38 - inv (&1 + x) * &4) x)
              proof
                thus &4 * ln (&1 + &1199) + &3 <= (&1 + &1199) * &1 / &38
                proof
                  &4 * ln (&1200) + &3 <= &600 / &19 [sufficient31] by (CONV_TAC (ONCE_DEPTH_CONV LN_N2_CONV) THEN CONV_TAC REALCALC_REL_CONV), hyp2;
                qed by CONV_TAC REAL_RAT_REDUCE_CONV, hyp2, sufficient31;
                thus (forall x.
                     &1199 <= x
                     ==> ((\x. (&1 + x) * &1 / &38 - (&4 * ln (&1 + x) + &3)) diffl
                          (\x. &1 / &38 - inv (&1 + x) * &4) x)
                         x) /\
                (forall x. &1199 <= x ==> &0 <= (\x. &1 / &38 - inv (&1 + x) * &4) x)
                proof
                  (forall x.
                       &1199 <= x
                       ==> ((\x. (&1 + x) * &1 / &38 - (&4 * ln (&1 + x) + &3)) diffl
                            &1 / &38 - inv (&1 + x) * &4)
                           x) /\
                  (forall x. &1199 <= x ==> &0 <= &1 / &38 - inv (&1 + x) * &4) [sufficient24]
                  proof
                    thus forall x.
                        &1199 <= x
                        ==> ((\x. (&1 + x) * &1 / &38 - (&4 * ln (&1 + x) + &3)) diffl
                             &1 / &38 - inv (&1 + x) * &4)
                            x
                    proof
                      let x be real;
                    qed by (DISCH_THEN (fun th -> then_ (FIRST_ASSUM MATCH_MP_TAC) (MP_TAC th)) THEN REAL_ARITH_TAC), hyp2;
                    thus forall x. &1199 <= x ==> &0 <= &1 / &38 - inv (&1 + x) * &4
                    proof
                      let x be real;
                      assume &1199 <= x [hyp3];
                      inv (&1 + x) <= inv (&1 + &1199) /\ inv (&1 + &1199) <= &1 / &38 / &4 [sufficient27]
                      proof
                        thus inv (&1 + x) <= inv (&1 + &1199)
                        proof
                          &1199 <= x ==> &1200 <= &1 + x [sufficient30] by REAL_ARITH_TAC, hyp2;
                          &1200 <= &1 + x [sufficient29] by MATCH_MP_TAC, sufficient30, hyp3;
                          &0 < &1 + &1199 /\ &1 + &1199 <= &1 + x [sufficient28] by CONV_TAC REAL_RAT_REDUCE_CONV, hyp2, hyp3, sufficient29;
                        qed by MATCH_MP_TAC REAL_LE_INV2, sufficient28;
                        thus inv (&1 + &1199) <= &1 / &38 / &4 by CONV_TAC REAL_RAT_REDUCE_CONV, hyp2, hyp3;
                      end;
                      inv (&1 + x) <= &1 / &38 / &4 [sufficient26] by FIRST_ASSUM
                        ((o) MATCH_MP_TAC
                           (MATCH_MP
                              (REAL_ARITH
                                 `a <= x ==> inv(&1 + x) <= inv(&1 + a) /\
                                     inv(&1 + a) <= b ==> inv(&1 + x) <= b`))), hyp2, hyp3, sufficient27;
                      inv (&1 + x) * &4 <= &1 / &38 [sufficient25] by SIMP_TAC [GSYM REAL_LE_RDIV_EQ; REAL_LT_DIV; REAL_OF_NUM_LT; ARITH], hyp2, hyp3, sufficient26;
                    qed by REWRITE_TAC [REAL_SUB_LE], sufficient25;
                  end;
                qed by REWRITE_TAC [], sufficient24;
              end;
            end;
            (forall x.
                 &0 < &1 + x
                 ==> ((\x. (&1 + x) * &1 / &38 - (&4 * ln (&1 + x) + &3)) diffl
                      &1 / &38 - inv (&1 + x) * &4)
                     x)
            ==> (exists d.
                     &4 * ln (&1 + &1199) + &3 <= (&1 + &1199) * &1 / &38 /\
                     (forall x.
                          &1199 <= x
                          ==> ((\x. (&1 + x) * &1 / &38 - (&4 * ln (&1 + x) + &3)) diffl
                               d x)
                              x) /\
                     (forall x. &1199 <= x ==> &0 <= d x)) [sufficient22] by exec_tactic "W\n  (fun (asl, w) ->\n     let tm =\n       mk_abs\n         ((parse_term \"x:real\"),\n           (rand (rator (rand (body (rand (lhand w))))))) in\n     then_ DISCH_TAC (EXISTS_TAC tm))", sufficient23;
            (forall x.
                 &0 < &1 + x
                 ==> ((\x. (&1 + x) * &1 / &38 - (&4 * ln (&1 + x) + &3)) diffl
                      ((&0 + &1) * &1 / &38 + &0 * (&1 + x)) -
                      ((&0 * ln (&1 + x) + (inv (&1 + x) * (&0 + &1)) * &4) + &0))
                     x)
            ==> (exists d.
                     &4 * ln (&1 + &1199) + &3 <= (&1 + &1199) * &1 / &38 /\
                     (forall x.
                          &1199 <= x
                          ==> ((\x. (&1 + x) * &1 / &38 - (&4 * ln (&1 + x) + &3)) diffl
                               d x)
                              x) /\
                     (forall x. &1199 <= x ==> &0 <= d x)) [sufficient21] by GEN_REWRITE_TAC ((o) LAND_CONV TOP_DEPTH_CONV)
              [REAL_MUL_LZERO; REAL_ADD_LID; REAL_ADD_RID; REAL_MUL_RID; REAL_MUL_LID], sufficient22;
            exists d.
                &4 * ln (&1 + &1199) + &3 <= (&1 + &1199) * &1 / &38 /\
                (forall x.
                     &1199 <= x
                     ==> ((\x. (&1 + x) * &1 / &38 - (&4 * ln (&1 + x) + &3)) diffl
                          d x)
                         x) /\
                (forall x. &1199 <= x ==> &0 <= d x) [sufficient20] by exec_tactic "W\n  (fun (asl, w) ->\n     let th =\n       DIFF_CONV\n         (lhand (rator (rand (body (rand (lhand (rand (body (rand w))))))))) in\n     MP_TAC th)", sufficient21;
            forall x. &1199 <= x ==> &4 * ln (&1 + x) + &3 <= (&1 + x) * &1 / &38 [sufficient19] by MATCH_MP_TAC OVERPOWER_LEMMA, sufficient20;
            forall x. &1199 <= x ==> &4 * ln (&1 + x) + &3 <= (&1 + x) * &1 / &38 [sufficient18] by POP_ASSUM_LIST (K ALL_TAC), fold, sufficient19;
            &1199 <= x ==> &4 * ln (&1 + x) + &3 <= (&1 + x) * &1 / &38 [sufficient17] by SPEC_TAC (`x:real`, `x:real`), fold, sufficient18;
            &1200 - &1 <= x ==> &4 * ln (&1 + x) + &3 <= (&1 + x) * &1 / &38 [result] by CONV_TAC (thenc_ (LAND_CONV NUM_REDUCE_CONV) REAL_RAT_REDUCE_CONV), fold, sufficient17;
          qed by SUBS, definition, result;
          &1200 <= &n
          ==> &4 * ln (&1 + &n - &1) + &3 <= (&1 + &n - &1) * &1 / &38 [sufficient15] by DISCH_THEN
            ((o) MP_TAC
               (MATCH_MP (REAL_ARITH `a <= n ==> a - &1 <= n - &1`))), sufficient16;
          1200 <= n ==> &4 * ln (&1 + &n - &1) + &3 <= (&1 + &n - &1) * &1 / &38 [sufficient14] by GEN_REWRITE_TAC LAND_CONV [GSYM REAL_OF_NUM_LE], sufficient15;
          &4 * ln (&1 + &n - &1) + &3 <= (&1 + &n - &1) * &1 / &38 [sufficient13] by MATCH_MP_TAC, sufficient14, fact;
        qed by SUBST1_TAC (REAL_ARITH `&n = &1 + (&n - &1)`), hyp, sufficient13;
        thus &n * &1 / &38 <= &n * (ln (&2) - (inv (&6) + inv (&2)))
        proof
          &79 / &114 <= ln (&2) [sufficient12] by (CONV_TAC (RAND_CONV LN_N2_CONV) THEN CONV_TAC REALCALC_REL_CONV), hyp;
          &1 / &38 + inv (&6) + inv (&2) <= ln (&2) [sufficient11] by CONV_TAC REAL_RAT_REDUCE_CONV, hyp, sufficient12;
          &1 / &38 <= ln (&2) - (inv (&6) + inv (&2)) [sufficient10] by SIMP_TAC [REAL_LE_SUB_LADD], hyp, sufficient11;
          &0 <= &n /\ &1 / &38 <= ln (&2) - (inv (&6) + inv (&2)) [sufficient9] by REWRITE_TAC [REAL_POS], sufficient10;
        qed by MATCH_MP_TAC REAL_LE_LMUL, sufficient9;
      end;
      &4 * ln (&n) + &3 <= &n * (ln (&2) - (inv (&6) + inv (&2))) [sufficient7] by MATCH_MP_TAC REAL_LE_TRANS, sufficient8;
      &4 * ln (&n) + &3 <= &n * ln (&2) - (&n / &6 + &n / &2) [sufficient6] by REWRITE_TAC [real_div; GSYM REAL_SUB_LDISTRIB; GSYM REAL_ADD_LDISTRIB], sufficient7;
      &4 * ln (if n = 0 then &1 else &n) + &3 <=
      &n * ln (&2) - (&n / &6 + &n / &2) [sufficient5] by ASM_SIMP_TAC [ARITH_RULE `n >= 1200 ==> ~(n = 0)`], hyp, sufficient6;
      abs (ln (&(FACT n)) - &2 * ln (&(FACT (n DIV 2))) - &n * ln (&2)) <=
      &4 * ln (if n = 0 then &1 else &n) + &3
      ==> &n / &6 + &n / &2 <= ln (&(FACT n)) - &2 * ln (&(FACT (n DIV 2))) [sufficient4] by MATCH_MP_TAC
        (REAL_ARITH
           `ltm <= nl2 - a ==> abs(lf - nl2) <= ltm ==> a <= lf`), sufficient5;
    qed by MP_TAC (SPEC `n:num` LN_FACT_DIFF_BOUNDS), hyp, sufficient4;
  end;
  &n / &6 + psi (n DIV 3) <= ln (&(FACT n)) - &2 * ln (&(FACT (n DIV 2))) [sufficient2] by MATCH_MP_TAC REAL_LE_TRANS, sufficient3;
  psi n - psi (n DIV 2) <= ln (&(FACT n)) - &2 * ln (&(FACT (n DIV 2))) /\
  ln (&(FACT n)) - &2 * ln (&(FACT (n DIV 2))) <=
  psi n - psi (n DIV 2) + psi (n DIV 3)
  ==> &n / &6 <= psi n - psi (n DIV 2) [sufficient] by MATCH_MP_TAC
    (REAL_ARITH
       `b + p3 <= a ==> u <= v /\ a <= p - p2 + p3 ==> b <= p - p2`), sufficient2;
qed by MP_TAC (SPEC `n:num` FACT_PSI_BOUND_2_3), hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence show that theta changes (could get a lower bound like n/10).        *)
(* ------------------------------------------------------------------------- *)

let THETA_DOUBLE_LEMMA = Miz3_inline.prove
 (`!n. n >= 1200 ==> theta(n DIV 2) < theta(n)`,
  ("@binding:100/bertrand.ml:2442:4:THETA_DOUBLE_LEMMA:0", {miz|forall n. n >= 1200 ==> theta (n DIV 2) < theta n
proof
  let n be num;
  assume n >= 1200 [hyp];
  &n / &6 <= psi n - psi (n DIV 2) [fact] by MATCH_MP PSI_DOUBLE_LEMMA, hyp;
  exists y. psi (ISQRT n) <= y /\ y < &n * inv (&6) * inv (&2) [sufficient9]
  proof
    take &3 / &2 * &(ISQRT n);
    (ISQRT n * 18) EXP SUC 1 < n EXP SUC 1 [first]
    proof
      exists n'. 324 * ISQRT n * ISQRT n <= n' /\ n' < n * n [sufficient20]
      proof
        take 324 * n;
        thus 324 * ISQRT n * ISQRT n <= 324 * n by REWRITE_TAC [GSYM EXP_2; ISQRT_WORKS; LE_MULT_LCANCEL];
        thus 324 * n < n * n
        proof
          n >= 1200 ==> 324 < n /\ ~(n = 0) [sufficient22] by ARITH_TAC;
          324 < n /\ ~(n = 0) [sufficient21] by MATCH_MP_TAC, sufficient22, hyp;
        qed by REWRITE_TAC [LT_MULT_RCANCEL], sufficient21;
      end;
      324 * ISQRT n * ISQRT n < n * n [sufficient19] by MATCH_MP_TAC LET_TRANS, sufficient20;
      (ISQRT n * 18) * ISQRT n * 18 < n * n [sufficient18] by MATCH_MP_TAC
        (ARITH_RULE `324 * i * i < a ==> (i * 18) * (i * 18) < a`), sufficient19;
    qed by REWRITE_TAC [EXP; EXP_1], sufficient18;
    (ISQRT n * 18) EXP SUC 1 < n EXP SUC 1 ==> ISQRT n * 18 < n [second] by REWRITE_TAC [EXP_MONO_LT; NOT_SUC];
    ISQRT n * 18 < n [sufficient17] by SUBGOAL_THEN `(ISQRT n * 18) EXP (SUC 1) < n EXP (SUC 1)` MP_TAC, hyp, first, second;
    &(ISQRT n) * &18 < &n [sufficient16] by REWRITE_TAC [REAL_OF_NUM_MUL; REAL_OF_NUM_LT], sufficient17;
    &(ISQRT n) < &n * inv (&18) [sufficient15] by SIMP_TAC [GSYM real_div; REAL_LT_RDIV_EQ; REAL_OF_NUM_LT; ARITH], hyp, sufficient16;
    &(ISQRT n) < &n * &1 / &18 [sufficient14] by REWRITE_TAC [real_div; REAL_MUL_LID], sufficient15;
    &(ISQRT n) < &n * inv (&6) * inv (&2) * inv (&3 * inv (&2)) [sufficient13] by CONV_TAC REAL_RAT_REDUCE_CONV, hyp, sufficient14;
    &(ISQRT n) < (&n * inv (&6) * inv (&2)) / (&3 / &2) [sufficient12] by REWRITE_TAC [real_div; GSYM REAL_MUL_ASSOC], sufficient13;
    &(ISQRT n) * &3 / &2 < &n * inv (&6) * inv (&2) [sufficient11] by SIMP_TAC [GSYM REAL_LT_RDIV_EQ; REAL_LT_DIV; REAL_OF_NUM_LT; ARITH], hyp, sufficient12;
    &3 / &2 * &(ISQRT n) < &n * inv (&6) * inv (&2) [sufficient10] by GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM], hyp, sufficient11;
  qed by REWRITE_TAC [PSI_UBOUND_3_2], sufficient10;
  psi (ISQRT n) < &n * inv (&6) * inv (&2) [sufficient8] by MATCH_MP_TAC REAL_LET_TRANS, sufficient9;
  psi (ISQRT n) < &n / &6 / &2 [sufficient7] by REWRITE_TAC [real_div; GSYM REAL_MUL_ASSOC], sufficient8;
  psi (ISQRT n) * &2 < &n / &6 [sufficient6] by SIMP_TAC [GSYM REAL_LT_RDIV_EQ; REAL_OF_NUM_LT; ARITH], hyp, sufficient7;
  &2 * psi (ISQRT n) < &n / &6 [sufficient5] by ONCE_REWRITE_TAC [REAL_MUL_SYM], sufficient6;
  &0 <= psi (ISQRT (n DIV 2))
  ==> &n / &6 <= psi n - psi (n DIV 2)
  ==> theta (n DIV 2) + psi (ISQRT (n DIV 2)) <= psi (n DIV 2)
  ==> psi n <= theta n + &2 * psi (ISQRT n)
  ==> theta (n DIV 2) < theta n [sufficient4] by SUBGOAL_THEN `&2 * psi (ISQRT n) < &n / &6`
    (fun th -> then_ (MP_TAC th) REAL_ARITH_TAC), hyp, sufficient5;
  &n / &6 <= psi n - psi (n DIV 2)
  ==> theta (n DIV 2) + psi (ISQRT (n DIV 2)) <= psi (n DIV 2)
  ==> psi n <= theta n + &2 * psi (ISQRT n)
  ==> theta (n DIV 2) < theta n [sufficient3] by MP_TAC (SPEC `ISQRT(n DIV 2)` PSI_POS), hyp, sufficient4;
  theta (n DIV 2) + psi (ISQRT (n DIV 2)) <= psi (n DIV 2)
  ==> psi n <= theta n + &2 * psi (ISQRT n)
  ==> theta (n DIV 2) < theta n [sufficient2] by MATCH_MP_TAC, sufficient3, fact;
  psi n <= theta n + &2 * psi (ISQRT n) ==> theta (n DIV 2) < theta n [sufficient] by MP_TAC (CONJUNCT1 (SPEC `n DIV 2` PSI_THETA)), hyp, sufficient2;
qed by MP_TAC (CONJUNCT2 (SPEC `n:num` PSI_THETA)), hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence Bertrand for sufficiently large n.                                  *)
(* ------------------------------------------------------------------------- *)

let BIG_BERTRAND = Miz3_inline.prove
 (`!n. n >= 2400 ==> ?p. prime(p) /\ n <= p /\ p <= 2 * n`,
  ("@binding:100/bertrand.ml:2476:4:BIG_BERTRAND:0", {miz|forall n. n >= 2400 ==> (exists p. prime p /\ n <= p /\ p <= 2 * n)
proof
  let n be num;
  assume n >= 2400 [hyp];
  2 * n >= 1200 [first]
  proof
    n >= 2400 ==> 2 * n >= 1200 [sufficient2] by ARITH_TAC;
  qed by MATCH_MP_TAC, sufficient2, hyp;
  theta ((2 * n) DIV 2) < theta (2 * n)
  ==> (exists p. prime p /\ n <= p /\ p <= 2 * n) [second]
  proof
    (forall p. n <= p /\ p <= 2 * n ==> ~prime p)
    ==> ~(theta n < theta (2 * n)) [sufficient5]
    proof
      assume forall p. n <= p /\ p <= 2 * n ==> ~prime p [hyp2];
      sum (n + 1,n) (\p. if prime p then ln (&p) else &0) = &0 [first2]
      proof
        exists y.
            sum (n + 1,n) (\p. if prime p then ln (&p) else &0) = y /\ y = &0 [sufficient6]
        proof
          take sum (n + 1,n) (\r. &0);
          thus sum (n + 1,n) (\p. if prime p then ln (&p) else &0) =
          sum (n + 1,n) (\r. &0)
          proof
            forall r.
                n + 1 <= r /\ r < n + n + 1
                ==> (\p. if prime p then ln (&p) else &0) r = (\r. &0) r [sufficient7] by ASM_SIMP_TAC
              [ARITH_RULE
                 `n + 1 <= r /\ r < n + n + 1 ==> n <= r /\ r <= 2 * n`], hyp2;
          qed by MATCH_MP_TAC SUM_EQ, sufficient7;
          thus sum (n + 1,n) (\r. &0) = &0 by REWRITE_TAC [SUM_0];
        end;
      qed by MATCH_MP_TAC EQ_TRANS, sufficient6;
      sum (n + 1,n) (\p. if prime p then ln (&p) else &0) = &0
      ==> ~(theta n < theta (2 * n)) [second2]
      proof
        sum (1,n) (\p. if prime p then ln (&p) else &0) +
        sum (1 + n,n) (\p. if prime p then ln (&p) else &0) =
        sum (1,2 * n) (\p. if prime p then ln (&p) else &0) [sufficient10] by REWRITE_TAC [SUM_SPLIT; MULT_2];
        sum (1,n) (\p. if prime p then ln (&p) else &0) +
        sum (n + 1,n) (\p. if prime p then ln (&p) else &0) =
        sum (1,2 * n) (\p. if prime p then ln (&p) else &0) [sufficient9] by ONCE_REWRITE_TAC [ADD_SYM], sufficient10;
        theta n + sum (n + 1,n) (\p. if prime p then ln (&p) else &0) =
        theta (2 * n) [sufficient8] by REWRITE_TAC [theta], sufficient9;
      qed by MATCH_MP_TAC
        (REAL_ARITH `(b + a = c) ==> (a = &0) ==> ~(b < c)`), sufficient8;
    qed by SUBGOAL_THEN
      `sum(n + 1,n) (\p. if prime p then ln (&p) else &0) = &0`
      MP_TAC, hyp, hyp2, first2, second2;
    ~(exists p. prime p /\ n <= p /\ p <= 2 * n)
    ==> ~(theta n < theta (2 * n)) [sufficient4] by REWRITE_TAC
      [NOT_EXISTS_THM; TAUT `~(a /\ b /\ c) <=> b /\ c ==> ~a`], sufficient5;
    theta n < theta (2 * n) ==> (exists p. prime p /\ n <= p /\ p <= 2 * n) [sufficient3] by ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM], sufficient4;
  qed by SIMP_TAC [DIV_MULT; ARITH_EQ], hyp, sufficient3;
  (2 * n >= 1200 ==> theta ((2 * n) DIV 2) < theta (2 * n))
  ==> (exists p. prime p /\ n <= p /\ p <= 2 * n) [sufficient] by ANTS_TAC, hyp, first, second;
qed by MP_TAC (SPEC `2 * n` THETA_DOUBLE_LEMMA), hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Landau trick. Should be automatic but ARITH_RULE is a bit slow.           *)
(* (Direct use of ARITH_RULE takes about 3 minutes on my current laptop.)    *)
(* ------------------------------------------------------------------------- *)

let LANDAU_TRICK = Miz3_inline.prove
 (`!n. 0 < n /\ n < 2400
       ==> n <= 2 /\ 2 <= 2 * n \/
           n <= 3 /\ 3 <= 2 * n \/
           n <= 5 /\ 5 <= 2 * n \/
           n <= 7 /\ 7 <= 2 * n \/
           n <= 13 /\ 13 <= 2 * n \/
           n <= 23 /\ 23 <= 2 * n \/
           n <= 43 /\ 43 <= 2 * n \/
           n <= 83 /\ 83 <= 2 * n \/
           n <= 163 /\ 163 <= 2 * n \/
           n <= 317 /\ 317 <= 2 * n \/
           n <= 631 /\ 631 <= 2 * n \/
           n <= 1259 /\ 1259 <= 2 * n \/
           n <= 2503 /\ 2503 <= 2 * n`,
  ("@binding:100/bertrand.ml:2502:4:LANDAU_TRICK:0", {miz|!n. (0 < n /\ n < 2400
==> n <= 2 /\ 2 <= 2 * n \/
    n <= 3 /\ 3 <= 2 * n \/
    n <= 5 /\ 5 <= 2 * n \/
    n <= 7 /\ 7 <= 2 * n \/
    n <= 13 /\ 13 <= 2 * n \/
    n <= 23 /\ 23 <= 2 * n \/
    n <= 43 /\ 43 <= 2 * n \/
    n <= 83 /\ 83 <= 2 * n \/
    n <= 163 /\ 163 <= 2 * n \/
    n <= 317 /\ 317 <= 2 * n \/
    n <= 631 /\ 631 <= 2 * n \/
    n <= 1259 /\ 1259 <= 2 * n \/
    n <= 2503 /\ 2503 <= 2 * n)
proof
  let n be num;
  ~(n <= 2503) ==> ~(n < 2400) [sufficient3] by ARITH_TAC;
  0 < n
  ==> n <= 2 /\ 2 <= 2 * n \/
      n <= 3 /\ 3 <= 2 * n \/
      n <= 5 /\ 5 <= 2 * n \/
      n <= 7 /\ 7 <= 2 * n \/
      n <= 13 /\ 13 <= 2 * n \/
      n <= 23 /\ 23 <= 2 * n \/
      n <= 43 /\ 43 <= 2 * n \/
      n <= 83 /\ 83 <= 2 * n \/
      n <= 163 /\ 163 <= 2 * n \/
      n <= 317 /\ 317 <= 2 * n \/
      n <= 631 /\ 631 <= 2 * n \/
      n <= 1259 /\ 1259 <= 2 * n \/
      n <= 2503 /\ 2503 <= 2 * n \/
      ~(n < 2400) [sufficient2] by exec_tactic "let lemma =\n  TAUT\n    (parse_term\n       \"(p /\\\\ b1 ==> a1) /\\\\ (~b1 ==> a2) ==> p ==> b1 /\\\\ a1 \\\\/ a2\") in\nREPEAT (thenl_ (then_ (MATCH_MP_TAC lemma) CONJ_TAC) [ARITH_TAC; ALL_TAC])", sufficient3;
  0 < n
  ==> (n <= 2 /\ 2 <= 2 * n \/
       n <= 3 /\ 3 <= 2 * n \/
       n <= 5 /\ 5 <= 2 * n \/
       n <= 7 /\ 7 <= 2 * n \/
       n <= 13 /\ 13 <= 2 * n \/
       n <= 23 /\ 23 <= 2 * n \/
       n <= 43 /\ 43 <= 2 * n \/
       n <= 83 /\ 83 <= 2 * n \/
       n <= 163 /\ 163 <= 2 * n \/
       n <= 317 /\ 317 <= 2 * n \/
       n <= 631 /\ 631 <= 2 * n \/
       n <= 1259 /\ 1259 <= 2 * n \/
       n <= 2503 /\ 2503 <= 2 * n) \/
      ~(n < 2400) [sufficient] by REWRITE_TAC [GSYM DISJ_ASSOC], sufficient2;
qed by ONCE_REWRITE_TAC [TAUT `a /\ b ==> c <=> a ==> c \/ ~b`], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Bertrand for all nonzero n using "Landau trick".                          *)
(* ------------------------------------------------------------------------- *)

let BERTRAND = Miz3_inline.prove
 (`!n. ~(n = 0) ==> ?p. prime p /\ n <= p /\ p <= 2 * n`,
  ("@binding:100/bertrand.ml:2528:4:BERTRAND:0", {miz|forall n. ~(n = 0) ==> (exists p. prime p /\ n <= p /\ p <= 2 * n)
proof
  let n be num;
  assume ~(n = 0) [hyp];
  now [first]
    assume n >= 2400 [hyp2];
    thus exists p. prime p /\ n <= p /\ p <= 2 * n by ASM_SIMP_TAC [BIG_BERTRAND], hyp2;
  end;
  now [second]
    assume n < 2400 [hyp3];
    thus exists p. prime p /\ n <= p /\ p <= 2 * n
    proof
      now [branch]
        assume n <= 2 [hyp4];
        assume 2 <= 2 * n [hyp5];
        thus exists p. prime p /\ n <= p /\ p <= 2 * n by ASM_MESON_TAC
          (map
             ((o) ((o) PRIME_CONV (curry mk_comb `prime`))
                mk_small_numeral)
             [2; 3; 5; 7; 13; 23; 43; 83; 163; 317; 631; 1259; 2503]), hyp, hyp3, hyp4, hyp5;
      end;
      now [branch2]
        assume n <= 3 [hyp6];
        assume 3 <= 2 * n [hyp7];
        thus exists p. prime p /\ n <= p /\ p <= 2 * n by ASM_MESON_TAC
          (map
             ((o) ((o) PRIME_CONV (curry mk_comb `prime`))
                mk_small_numeral)
             [2; 3; 5; 7; 13; 23; 43; 83; 163; 317; 631; 1259; 2503]), hyp, hyp3, hyp6, hyp7;
      end;
      now [branch3]
        assume n <= 5 [hyp8];
        assume 5 <= 2 * n [hyp9];
        thus exists p. prime p /\ n <= p /\ p <= 2 * n by ASM_MESON_TAC
          (map
             ((o) ((o) PRIME_CONV (curry mk_comb `prime`))
                mk_small_numeral)
             [2; 3; 5; 7; 13; 23; 43; 83; 163; 317; 631; 1259; 2503]), hyp, hyp3, hyp8, hyp9;
      end;
      now [branch4]
        assume n <= 7 [hyp10];
        assume 7 <= 2 * n [hyp11];
        thus exists p. prime p /\ n <= p /\ p <= 2 * n by ASM_MESON_TAC
          (map
             ((o) ((o) PRIME_CONV (curry mk_comb `prime`))
                mk_small_numeral)
             [2; 3; 5; 7; 13; 23; 43; 83; 163; 317; 631; 1259; 2503]), hyp, hyp3, hyp10, hyp11;
      end;
      now [branch5]
        assume n <= 13 [hyp12];
        assume 13 <= 2 * n [hyp13];
        thus exists p. prime p /\ n <= p /\ p <= 2 * n by ASM_MESON_TAC
          (map
             ((o) ((o) PRIME_CONV (curry mk_comb `prime`))
                mk_small_numeral)
             [2; 3; 5; 7; 13; 23; 43; 83; 163; 317; 631; 1259; 2503]), hyp, hyp3, hyp12, hyp13;
      end;
      now [branch6]
        assume n <= 23 [hyp14];
        assume 23 <= 2 * n [hyp15];
        thus exists p. prime p /\ n <= p /\ p <= 2 * n by ASM_MESON_TAC
          (map
             ((o) ((o) PRIME_CONV (curry mk_comb `prime`))
                mk_small_numeral)
             [2; 3; 5; 7; 13; 23; 43; 83; 163; 317; 631; 1259; 2503]), hyp, hyp3, hyp14, hyp15;
      end;
      now [branch7]
        assume n <= 43 [hyp16];
        assume 43 <= 2 * n [hyp17];
        thus exists p. prime p /\ n <= p /\ p <= 2 * n by ASM_MESON_TAC
          (map
             ((o) ((o) PRIME_CONV (curry mk_comb `prime`))
                mk_small_numeral)
             [2; 3; 5; 7; 13; 23; 43; 83; 163; 317; 631; 1259; 2503]), hyp, hyp3, hyp16, hyp17;
      end;
      now [branch8]
        assume n <= 83 [hyp18];
        assume 83 <= 2 * n [hyp19];
        thus exists p. prime p /\ n <= p /\ p <= 2 * n by ASM_MESON_TAC
          (map
             ((o) ((o) PRIME_CONV (curry mk_comb `prime`))
                mk_small_numeral)
             [2; 3; 5; 7; 13; 23; 43; 83; 163; 317; 631; 1259; 2503]), hyp, hyp3, hyp18, hyp19;
      end;
      now [branch9]
        assume n <= 163 [hyp20];
        assume 163 <= 2 * n [hyp21];
        thus exists p. prime p /\ n <= p /\ p <= 2 * n by ASM_MESON_TAC
          (map
             ((o) ((o) PRIME_CONV (curry mk_comb `prime`))
                mk_small_numeral)
             [2; 3; 5; 7; 13; 23; 43; 83; 163; 317; 631; 1259; 2503]), hyp, hyp3, hyp20, hyp21;
      end;
      now [branch10]
        assume n <= 317 [hyp22];
        assume 317 <= 2 * n [hyp23];
        thus exists p. prime p /\ n <= p /\ p <= 2 * n by ASM_MESON_TAC
          (map
             ((o) ((o) PRIME_CONV (curry mk_comb `prime`))
                mk_small_numeral)
             [2; 3; 5; 7; 13; 23; 43; 83; 163; 317; 631; 1259; 2503]), hyp, hyp3, hyp22, hyp23;
      end;
      now [branch11]
        assume n <= 631 [hyp24];
        assume 631 <= 2 * n [hyp25];
        thus exists p. prime p /\ n <= p /\ p <= 2 * n by ASM_MESON_TAC
          (map
             ((o) ((o) PRIME_CONV (curry mk_comb `prime`))
                mk_small_numeral)
             [2; 3; 5; 7; 13; 23; 43; 83; 163; 317; 631; 1259; 2503]), hyp, hyp3, hyp24, hyp25;
      end;
      now [branch12]
        assume n <= 1259 [hyp26];
        assume 1259 <= 2 * n [hyp27];
        thus exists p. prime p /\ n <= p /\ p <= 2 * n by ASM_MESON_TAC
          (map
             ((o) ((o) PRIME_CONV (curry mk_comb `prime`))
                mk_small_numeral)
             [2; 3; 5; 7; 13; 23; 43; 83; 163; 317; 631; 1259; 2503]), hyp, hyp3, hyp26, hyp27;
      end;
      now [branch13]
        assume n <= 2503 [hyp28];
        assume 2503 <= 2 * n [hyp29];
        thus exists p. prime p /\ n <= p /\ p <= 2 * n by ASM_MESON_TAC
          (map
             ((o) ((o) PRIME_CONV (curry mk_comb `prime`))
                mk_small_numeral)
             [2; 3; 5; 7; 13; 23; 43; 83; 163; 317; 631; 1259; 2503]), hyp, hyp3, hyp28, hyp29;
      end;
      n <= 2 /\ 2 <= 2 * n \/
      n <= 3 /\ 3 <= 2 * n \/
      n <= 5 /\ 5 <= 2 * n \/
      n <= 7 /\ 7 <= 2 * n \/
      n <= 13 /\ 13 <= 2 * n \/
      n <= 23 /\ 23 <= 2 * n \/
      n <= 43 /\ 43 <= 2 * n \/
      n <= 83 /\ 83 <= 2 * n \/
      n <= 163 /\ 163 <= 2 * n \/
      n <= 317 /\ 317 <= 2 * n \/
      n <= 631 /\ 631 <= 2 * n \/
      n <= 1259 /\ 1259 <= 2 * n \/
      n <= 2503 /\ 2503 <= 2 * n
      ==> (exists p. prime p /\ n <= p /\ p <= 2 * n) [sufficient2] by STRIP_TAC, hyp, hyp3, branch, branch2, branch3, branch4, branch5, branch6, branch7, branch8, branch9, branch10, branch11, branch12, branch13;
      (0 < n /\ n < 2400
       ==> n <= 2 /\ 2 <= 2 * n \/
           n <= 3 /\ 3 <= 2 * n \/
           n <= 5 /\ 5 <= 2 * n \/
           n <= 7 /\ 7 <= 2 * n \/
           n <= 13 /\ 13 <= 2 * n \/
           n <= 23 /\ 23 <= 2 * n \/
           n <= 43 /\ 43 <= 2 * n \/
           n <= 83 /\ 83 <= 2 * n \/
           n <= 163 /\ 163 <= 2 * n \/
           n <= 317 /\ 317 <= 2 * n \/
           n <= 631 /\ 631 <= 2 * n \/
           n <= 1259 /\ 1259 <= 2 * n \/
           n <= 2503 /\ 2503 <= 2 * n)
      ==> (exists p. prime p /\ n <= p /\ p <= 2 * n) [sufficient] by ASM_REWRITE_TAC [ARITH_RULE `0 < n <=> ~(n = 0)`], hyp, hyp3, sufficient2;
    qed by MP_TAC (SPEC `n:num` LANDAU_TRICK), hyp, hyp3, sufficient;
  end;
qed by DISJ_CASES_TAC (ARITH_RULE `n >= 2400 \/ n < 2400`), hyp, first, second;
|miz}));;

(* ========================================================================= *)
(* Weak form of the Prime Number Theorem.                                    *)
(* ========================================================================= *)

let pii = new_definition
  `pii(n) = sum(1,n) (\p. if prime(p) then &1 else &0)`;;

(* ------------------------------------------------------------------------- *)
(* An optimized rule to give pii(n) for all n <= some N.                     *)
(* ------------------------------------------------------------------------- *)

let PII_LIST =
  let PII_0 = Miz3_inline.prove
   (`pii(0) = &0`,
    ("@binding:100/bertrand.ml:2550:14:__miz3_local_119318:0", {miz|pii 0 = &0 by REWRITE_TAC [pii; sum];
|miz}))
  and PII_SUC = Miz3_inline.prove
   (`pii(SUC n) = pii(n) + (if prime(SUC n) then &1 else &0)`,
    ("@binding:100/bertrand.ml:2553:16:__miz3_local_119386:0", {miz|parameter n be num;
pii (SUC n) = pii n + (if prime (SUC n) then &1 else &0) by REWRITE_TAC [pii; sum; ADD1; ADD_AC];
|miz}))
  and n_tm = `n:num`
  and SIMPER_CONV =
    NUM_REDUCE_CONV THENC
    ONCE_DEPTH_CONV PRIME_CONV THENC
    GEN_REWRITE_CONV TOP_DEPTH_CONV [COND_CLAUSES] THENC
    REAL_RAT_REDUCE_CONV in
  let rec PII_LIST n =
    if n = 0 then [PII_0] else
    let ths = PII_LIST (n - 1) in
    let th1 = INST [mk_small_numeral(n-1),n_tm] PII_SUC in
    let th2 = GEN_REWRITE_RULE (RAND_CONV o LAND_CONV) [hd ths] th1 in
    CONV_RULE SIMPER_CONV th2::ths in
  PII_LIST;;

(* ------------------------------------------------------------------------- *)
(* Prove the usual characterization.                                         *)
(* ------------------------------------------------------------------------- *)

let PRIMES_FINITE = Miz3_inline.prove
 (`!n. FINITE {p | p <= n /\ prime(p)}`,
  ("@binding:100/bertrand.ml:2574:4:PRIMES_FINITE:0", {miz|forall n. FINITE {p | p <= n /\ prime p}
proof
  let n be num;
  exists t. FINITE t /\ {p | p <= n /\ prime p} SUBSET t [sufficient]
  proof
    take {p | p < SUC n};
    {p | p <= n /\ prime p} SUBSET {p | p < SUC n} [sufficient2] by (REWRITE_TAC [SUBSET; IN_ELIM_THM] THEN ARITH_TAC);
  qed by REWRITE_TAC [FINITE_NUMSEG_LT], sufficient2;
qed by MATCH_MP_TAC FINITE_SUBSET, sufficient;
|miz}));;

let PII = Miz3_inline.prove
 (`!n. pii(n) = &(CARD {p | p <= n /\ prime(p)})`,
  ("@binding:100/bertrand.ml:2580:4:PII:0", {miz|!n. pii n = (real_of_num (CARD {p | p <= n /\ prime p})) [1]
proof
  !x. (x <= 0 /\ prime x) = (x IN {}) [2]
    by MESON_TAC [LE; PRIME_0; NOT_IN_EMPTY];
  {p | p <= 0 /\ prime p} = {} [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM]),2;
  pii 0 = (real_of_num (CARD {p | p <= 0 /\ prime p})) [4]
    by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term "{p | p <= 0 /\\ prime p} = {}")
  (fun th ->
     REWRITE_TAC
       (Stdlib.List.cons th (Stdlib.List.cons CARD_CLAUSES (PII_LIST 0))))),3;
  !n.
      pii n = (real_of_num (CARD {p | p <= n /\ prime p}))
      ==> pii (SUC n) =
          (real_of_num (CARD {p | p <= SUC n /\ prime p})) [5]
  proof
    let n be num;
    assume pii n = (real_of_num (CARD {p | p <= n /\ prime p})) [6];
    prime (SUC n)
    ==> {p | p <= SUC n /\ prime p} = SUC n INSERT {p | p <= n /\ prime p} [7]
    proof
      assume prime (SUC n) [8];
      !x. (x <= SUC n /\ prime x) = (x = SUC n \/ x <= n /\ prime x) [9]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [LE]),6,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [EXTENSION; IN_INSERT; IN_ELIM_THM]),6,8,9;
    ~prime (SUC n) ==> {p | p <= SUC n /\ prime p} = {p | p <= n /\ prime p} [10]
    proof
      assume ~prime (SUC n) [11];
      !x. (x <= SUC n /\ prime x) = (x <= n /\ prime x) [12]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [LE]),6,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [EXTENSION; IN_INSERT; IN_ELIM_THM]),6,11,12;
    {p | p <= SUC n /\ prime p} =
    (if prime (SUC n)
     then SUC n INSERT {p | p <= n /\ prime p}
     else {p | p <= n /\ prime p}) [13]
      by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),6,7,10;
    prime (SUC n)
    ==> real_add (pii n) (real_of_num 1) =
    (real_of_num (CARD
            (if T
             then SUC n INSERT {p | p <= n /\ prime p}
             else {p | p <= n /\ prime p}))) [14]
    proof
      assume prime (SUC n) [15];
      SUC n IN {p | p <= n /\ prime p}
      ==> real_add (real_of_num (CARD {p | p <= n /\ prime p}))
          (real_of_num 1) =
          (real_of_num (CARD {p | p <= n /\ prime p})) [16]
      proof
        assume SUC n IN {p | p <= n /\ prime p} [17];
        SUC n <= n /\ prime (SUC n)
        ==> real_add (real_of_num (CARD {p | p <= n /\ prime p}))
            (real_of_num 1) =
            (real_of_num (CARD {p | p <= n /\ prime p})) [18]
        proof
          assume SUC n <= n /\ prime (SUC n) [19];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [ARITH_RULE (parse_term "~(SUC n <= n)")]),6,15,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [IN_ELIM_THM])),6,15,17,18;
      ~(SUC n IN {p | p <= n /\ prime p})
      ==> real_add (real_of_num (CARD {p | p <= n /\ prime p}))
          (real_of_num 1) =
          (real_of_num (SUC (CARD {p | p <= n /\ prime p}))) [20]
      proof
        assume ~(SUC n IN {p | p <= n /\ prime p}) [21];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [REAL_OF_NUM_SUC]),6,15,21;
      real_add (real_of_num (CARD {p | p <= n /\ prime p}))
      (real_of_num 1) =
      (real_of_num (if SUC n IN {p | p <= n /\ prime p}
                    then CARD {p | p <= n /\ prime p}
                    else SUC (CARD {p | p <= n /\ prime p}))) [22]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),6,15,16,20;
      real_add (real_of_num (CARD {p | p <= n /\ prime p}))
      (real_of_num 1) =
      (real_of_num (CARD (SUC n INSERT {p | p <= n /\ prime p}))) [23]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [CARD_CLAUSES; PRIMES_FINITE]),6,15,22;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [REAL_ADD_RID]),6,15,23;
    ~prime (SUC n)
    ==> real_add (pii n) (real_of_num 0) =
    (real_of_num (CARD
            (if F
             then SUC n INSERT {p | p <= n /\ prime p}
             else {p | p <= n /\ prime p}))) [24]
    proof
      assume ~prime (SUC n) [25];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [REAL_ADD_RID]),6,25;
    real_add (pii n) (if prime (SUC n) then (real_of_num 1) else (real_of_num 0)) =
    (real_of_num (CARD
        (if prime (SUC n)
         then SUC n INSERT {p | p <= n /\ prime p}
         else {p | p <= n /\ prime p}))) [26]
      by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),6,14,24;
    real_add (pii n) (if prime (1 + n) then (real_of_num 1) else (real_of_num 0)) =
    (real_of_num (CARD
        (if prime (SUC n)
         then SUC n INSERT {p | p <= n /\ prime p}
         else {p | p <= n /\ prime p}))) [27]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "1 + n = SUC n")]),6,26;
    real_add
    (psum (1,n) (\p. if prime p then (real_of_num 1) else (real_of_num 0)))
    (if prime (1 + n) then (real_of_num 1) else (real_of_num 0)) =
    (real_of_num (CARD
        (if prime (SUC n)
         then SUC n INSERT {p | p <= n /\ prime p}
         else {p | p <= n /\ prime p}))) [28]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM pii]),6,27;
    pii (SUC n) =
    (real_of_num (CARD
        (if prime (SUC n)
         then SUC n INSERT {p | p <= n /\ prime p}
         else {p | p <= n /\ prime p}))) [29]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [pii; sum]),6,28;
  qed by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term
     "{p | p <= SUC n /\\ prime p} =\n                if prime(SUC n) then (SUC n) INSERT {p | p <= n /\\ prime p}\n                else {p | p <= n /\\ prime p}")
  SUBST1_TAC),6,13,29;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),4,5;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* One bound is a simple consequence of the one for theta.                   *)
(* ------------------------------------------------------------------------- *)

let PII_LBOUND = Miz3_inline.prove
 (`!n. 3 <= n ==> &1 / &2 * (&n / ln(&n)) <= pii(n)`,
  ("@binding:100/bertrand.ml:2607:4:PII_LBOUND:0", {miz|forall n. 3 <= n ==> &1 / &2 * &n / ln (&n) <= pii n
proof
  let n be num;
  assume 3 <= n [hyp];
  now [branch]
    assume n = 3 [hyp2];
    thus &1 / &2 * &n <= ln (&n) * pii n
    proof
      &1 / &2 * &3 <= ln (&3) * &2 [sufficient4] by (CONV_TAC (ONCE_DEPTH_CONV LN_N2_CONV) THEN CONV_TAC REALCALC_REL_CONV), hyp2;
    qed by ASM_REWRITE_TAC (PII_LIST 4), hyp2, sufficient4;
  end;
  now [branch2]
    assume n = 4 [hyp3];
    thus &1 / &2 * &n <= ln (&n) * pii n
    proof
      &1 / &2 * &4 <= ln (&4) * &2 [sufficient5] by (CONV_TAC (ONCE_DEPTH_CONV LN_N2_CONV) THEN CONV_TAC REALCALC_REL_CONV), hyp3;
    qed by ASM_REWRITE_TAC (PII_LIST 4), hyp3, sufficient5;
  end;
  now [branch3]
    assume 5 <= n [hyp4];
    thus &1 / &2 * &n <= ln (&n) * pii n
    proof
      &1 / &2 * &n <= theta n [fact] by MATCH_MP THETA_LBOUND_1_2, hyp4;
      forall r.
          1 <= r /\ r < n + 1
          ==> (\p. if prime p then ln (&p) else &0) r <=
              (\n'. ln (&n) * (if prime n' then &1 else &0)) r [sufficient9]
      proof
        let r be num;
        assume 1 <= r /\ r < n + 1 [hyp5];
        (if prime r then ln (&r) else &0) <=
        ln (&n) * (if prime r then &1 else &0) [sufficient10]
        proof
          cases;
          suppose prime r [case_hyp];
            r < n + 1 ==> 1 <= r ==> 0 < r /\ r <= n [sufficient15] by ARITH_TAC, hyp4, case_hyp;
            1 <= r ==> 0 < r /\ r <= n [sufficient14] by MATCH_MP_TAC, sufficient15, hyp5;
            0 < r /\ r <= n [sufficient13] by MATCH_MP_TAC, sufficient14, hyp5;
            &0 < &r /\ &r <= &n [sufficient12] by REWRITE_TAC [REAL_OF_NUM_LT; REAL_OF_NUM_LE], sufficient13;
            ln (&r) <= ln (&n) [sufficient11] by SUBGOAL_THEN `&0 < &r /\ &r <= &n`
              (fun th -> MESON_TAC [th; LN_MONO_LE; REAL_LTE_TRANS]), hyp4, hyp5, case_hyp, sufficient12;
            ln (&r) <= ln (&n) * (if true then &1 else &0) [reduced] by REWRITE_TAC [REAL_MUL_RZERO; REAL_MUL_RID; REAL_LE_REFL], sufficient11;
          qed by REWRITE_TAC, case_hyp, reduced;
          suppose ~prime r [case_hyp2];
          qed by (ASM_REWRITE_TAC [] THEN REWRITE_TAC [REAL_MUL_RZERO; REAL_MUL_RID; REAL_LE_REFL]), hyp4, hyp5, case_hyp2;
        end;
      qed by REWRITE_TAC [], sufficient10;
      sum (1,n) (\p. if prime p then ln (&p) else &0) <=
      sum (1,n) (\n'. ln (&n) * (if prime n' then &1 else &0)) [sufficient8] by MATCH_MP_TAC SUM_LE, sufficient9;
      theta n <= ln (&n) * pii n [sufficient7] by REWRITE_TAC [theta; pii; GSYM SUM_CMUL], sufficient8;
      &1 / &2 * &n <= theta n ==> &1 / &2 * &n <= ln (&n) * pii n [sufficient6] by MATCH_MP_TAC (REAL_ARITH `x <= y ==> a <= x ==> a <= y`), sufficient7;
    qed by MATCH_MP_TAC, sufficient6, fact;
  end;
  &1 / &2 * &n <= ln (&n) * pii n [sufficient3] by FIRST_X_ASSUM
    ((o) (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC)
       (MATCH_MP
          (ARITH_RULE `3 <= n ==> (n = 3) \/ (n = 4) \/ 5 <= n`))), hyp, branch, branch2, branch3;
  &1 / &2 * &n <= pii n * ln (&n) [sufficient2] by GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM], hyp, sufficient3;
  ((&1 * inv (&2)) * &n) * inv (ln (&n)) <= pii n [sufficient] by ASM_SIMP_TAC
    [GSYM real_div;
    REAL_LE_LDIV_EQ;
    LN_POS_LT;
    REAL_OF_NUM_LT;
    ARITH_RULE `3 <= n ==> 1 < n`], hyp, sufficient2;
qed by REWRITE_TAC [real_div; REAL_MUL_ASSOC], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* First prove the upper bound for the first 50 numbers, to start with.      *)
(* ------------------------------------------------------------------------- *)

let PII_UBOUND_CASES_50 = Miz3_inline.prove
 (`!n. n < 50 ==> 3 <= n ==> ln(&n) * pii(n) <= &5 * &n`,
  ("@binding:100/bertrand.ml:2634:4:PII_UBOUND_CASES_50:0", {miz|forall n. n < 50 ==> 3 <= n ==> ln (&n) * pii n <= &5 * &n
proof
  ln (&49) <= &49 / &3 [sufficient] by exec_tactic "let tac = CONV_TAC (thenc_ (ONCE_DEPTH_CONV LN_N2_CONV) REALCALC_REL_CONV) in\ntac";
qed by exec_tactic "let tac = CONV_TAC (thenc_ (ONCE_DEPTH_CONV LN_N2_CONV) REALCALC_REL_CONV) in\nthen_\n  (then_\n     (then_\n        (then_\n           (then_\n              (then_ (CONV_TAC EXPAND_CASES_CONV) (CONV_TAC NUM_REDUCE_CONV))\n              (CONV_TAC REAL_RAT_REDUCE_CONV)) (REWRITE_TAC (PII_LIST 49)))\n        (SIMP_TAC [GSYM REAL_LE_RDIV_EQ; REAL_OF_NUM_LT; ARITH]))\n     (CONV_TAC REAL_RAT_REDUCE_CONV))\n  (REPEAT (thenl_ CONJ_TAC [then_ tac NO_TAC; ALL_TAC]))", sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* An extra trivial pair of lemmas.                                          *)
(* ------------------------------------------------------------------------- *)

let THETA_POS = Miz3_inline.prove
 (`!n. &0 <= theta n`,
  ("@binding:100/bertrand.ml:2648:4:THETA_POS:0", {miz|forall n. &0 <= theta n
proof
  let n be num;
  now [sufficient3]
    let p be num;
    thus 1 <= p ==> &0 <= (\p. if prime p then ln (&p) else &0) p
    proof
      assume 1 <= p [hyp];
      &0 <= (if prime p then ln (&p) else &0) [sufficient4]
      proof
        cases;
        suppose prime p [case_hyp];
        qed by ASM_SIMP_TAC [LE_REFL; LN_POS; REAL_OF_NUM_LE], hyp, case_hyp;
        suppose ~prime p [case_hyp2];
        qed by ASM_SIMP_TAC [LE_REFL; LN_POS; REAL_OF_NUM_LE], case_hyp2;
      end;
    qed by REWRITE_TAC [], sufficient4;
  end;
  forall n. 1 <= n ==> &0 <= (\p. if prime p then ln (&p) else &0) n [sufficient2] by X_GEN_TAC `p:num`, sufficient3;
  &0 <= sum (1,n) (\p. if prime p then ln (&p) else &0) [sufficient] by MATCH_MP_TAC SUM_POS_GEN, sufficient2;
qed by REWRITE_TAC [theta], sufficient;
|miz}));;

let PII_MONO = Miz3_inline.prove
 (`!m n. m <= n ==> pii(m) <= pii(n)`,
  ("@binding:100/bertrand.ml:2656:4:PII_MONO:0", {miz|forall m n. m <= n ==> pii m <= pii n
proof
  forall m n d.
      n = m + d
      ==> sum (1,m) (\p. if prime p then &1 else &0) <=
          sum (1,m) (\p. if prime p then &1 else &0) +
          sum (1 + m,d) (\p. if prime p then &1 else &0) [sufficient2]
  proof
    let m n d be num;
    assume n = m + d [hyp];
    now [sufficient5]
      let n' be num;
      thus 1 + m <= n' ==> &0 <= (\p. if prime p then &1 else &0) n'
      proof
        1 + m <= n' ==> &0 <= (if prime n' then &1 else &0) [sufficient6]
        proof
          cases;
          suppose prime n' [case_hyp];
            1 + m <= n' ==> &0 <= &1 [reduced] by CONV_TAC REAL_RAT_REDUCE_CONV, hyp, case_hyp;
          qed by REWRITE_TAC, case_hyp, reduced;
          suppose ~prime n' [case_hyp2];
            1 + m <= n' ==> &0 <= &0 [reduced2] by CONV_TAC REAL_RAT_REDUCE_CONV, hyp, case_hyp2;
          qed by REWRITE_TAC, case_hyp2, reduced2;
        end;
      qed by REWRITE_TAC [], sufficient6;
    end;
    forall n. 1 + m <= n ==> &0 <= (\p. if prime p then &1 else &0) n [sufficient4] by GEN_TAC, hyp, sufficient5;
    &0 <= sum (1 + m,d) (\p. if prime p then &1 else &0) [sufficient3] by MATCH_MP_TAC SUM_POS_GEN, sufficient4;
  qed by REWRITE_TAC [REAL_LE_ADDR], sufficient3;
  forall m n d.
      n = m + d
      ==> sum (1,m) (\p. if prime p then &1 else &0) <=
          sum (1,m + d) (\p. if prime p then &1 else &0) [sufficient] by REWRITE_TAC [GSYM SUM_SPLIT], sufficient2;
qed by SIMP_TAC [LE_EXISTS; LEFT_IMP_EXISTS_THM; pii], sufficient;
|miz}));;

let PII_POS = Miz3_inline.prove
 (`!n. &0 <= pii(n)`,
  ("@binding:100/bertrand.ml:2665:4:PII_POS:0", {miz|forall n. &0 <= pii n
proof
  pii 0 = &0 [sufficient] by REWRITE_TAC (Stdlib.List.cons LN_1 (PII_LIST 0));
qed by SUBGOAL_THEN `pii(0) = &0`
  (fun th -> MESON_TAC [th; PII_MONO; LE_0]), sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The induction principle we can use.                                       *)
(* ------------------------------------------------------------------------- *)

let PII_CHANGE = Miz3_inline.prove
 (`!m n. ~(m = 0) ==> ln(&m) * (pii n - pii m) <= &3 / &2 * &n`,
  ("@binding:100/bertrand.ml:2674:4:PII_CHANGE:0", {miz|forall m n. ~(m = 0) ==> ln (&m) * (pii n - pii m) <= &3 / &2 * &n
proof
  let m n be num;
  assume ~(m = 0) [hyp];
  cases;
  suppose m <= n [case_hyp];
    exists y. ln (&m) * (pii n - pii m) <= y /\ y <= &3 / &2 * &n [sufficient]
    proof
      take theta n;
      now [sufficient6]
        let d be num;
        thus ln (&m) * (pii (m + d) - pii m) <= theta (m + d) - theta m
        proof
          forall r.
              1 + m <= r /\ r < d + 1 + m
              ==> (\n. ln (&m) * (if prime n then &1 else &0)) r <=
                  (\p. if prime p then ln (&p) else &0) r [sufficient9]
          proof
            let r be num;
            assume 1 + m <= r /\ r < d + 1 + m [hyp2];
            ln (&m) * (if prime r then &1 else &0) <=
            (if prime r then ln (&r) else &0) [sufficient10]
            proof
              cases;
              suppose prime r [case_hyp2];
                ~(m = 0) ==> 1 + m <= r ==> 0 < m /\ m <= r [sufficient15] by ARITH_TAC, hyp2, case_hyp2;
                1 + m <= r ==> 0 < m /\ m <= r [sufficient14] by MATCH_MP_TAC, sufficient15, hyp;
                0 < m /\ m <= r [sufficient13] by MATCH_MP_TAC, sufficient14, hyp2;
                &0 < &m /\ &m <= &r [sufficient12] by REWRITE_TAC [REAL_OF_NUM_LT; REAL_OF_NUM_LE], sufficient13;
                ln (&m) <= ln (&r) [sufficient11] by SUBGOAL_THEN `&0 < &m /\ &m <= &r`
                  (fun th -> MESON_TAC [th; LN_MONO_LE; REAL_LTE_TRANS]), hyp, hyp2, case_hyp2, sufficient12;
                ln (&m) * &1 <= (if true then ln (&r) else &0) [reduced] by REWRITE_TAC [REAL_MUL_RZERO; REAL_LE_REFL; REAL_MUL_RID], sufficient11;
              qed by REWRITE_TAC, case_hyp2, reduced;
              suppose ~prime r [case_hyp3];
              qed by (ASM_REWRITE_TAC [] THEN REWRITE_TAC [REAL_MUL_RZERO; REAL_LE_REFL; REAL_MUL_RID]), hyp, hyp2, case_hyp3;
            end;
          qed by REWRITE_TAC [], sufficient10;
          sum (1 + m,d) (\n. ln (&m) * (if prime n then &1 else &0)) <=
          sum (1 + m,d) (\p. if prime p then ln (&p) else &0) [sufficient8] by MATCH_MP_TAC SUM_LE, sufficient9;
          ln (&m) * sum (1 + m,d) (\p. if prime p then &1 else &0) <=
          sum (1 + m,d) (\p. if prime p then ln (&p) else &0) [sufficient7] by REWRITE_TAC [GSYM SUM_CMUL], sufficient8;
        qed by REWRITE_TAC [pii; theta; GSYM SUM_SPLIT; REAL_ADD_SUB], sufficient7;
      end;
      (exists d. n = m + d)
      ==> ln (&m) * (pii n - pii m) <= theta n - theta m [sufficient5] by DISCH_THEN (X_CHOOSE_THEN `d:num` SUBST1_TAC), hyp, sufficient6;
      ln (&m) * (pii n - pii m) <= theta n - theta m [sufficient4] by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [LE_EXISTS])), hyp, case_hyp, sufficient5;
      &0 <= theta m ==> ln (&m) * (pii n - pii m) <= theta n [sufficient3] by MATCH_MP_TAC (REAL_ARITH `a <= n - m ==> &0 <= m ==> a <= n`), sufficient4;
      ln (&m) * (pii n - pii m) <= theta n [sufficient2] by MP_TAC (SPEC `m:num` THETA_POS), hyp, case_hyp, sufficient3;
    qed by REWRITE_TAC [THETA_UBOUND_3_2], sufficient2;
  qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient;
  suppose ~(m <= n) [case_hyp4];
    exists y. ln (&m) * (pii n - pii m) <= y /\ y <= &3 / &2 * &n [sufficient16]
    proof
      take &0;
      thus ln (&m) * (pii n - pii m) <= &0
      proof
        ~(m <= n) ==> n <= m [sufficient23] by ARITH_TAC, hyp;
        n <= m [sufficient22] by MATCH_MP_TAC, sufficient23, case_hyp4;
        pii n <= pii m [sufficient21] by MATCH_MP_TAC PII_MONO, sufficient22;
        &0 <= pii m - pii n [sufficient20] by REWRITE_TAC [REAL_SUB_LE], sufficient21;
        &0 <= ln (&m) /\ &0 <= pii m - pii n [sufficient19] by ASM_SIMP_TAC
          [LN_POS; REAL_OF_NUM_LE; ARITH_RULE `1 <= n <=> ~(n = 0)`], hyp, case_hyp4, sufficient20;
        &0 <= ln (&m) * (pii m - pii n) [sufficient18] by MATCH_MP_TAC REAL_LE_MUL, sufficient19;
      qed by MATCH_MP_TAC
        (REAL_ARITH `&0 <= a * (c - b) ==> a * (b - c) <= &0`), sufficient18;
      thus &0 <= &3 / &2 * &n
      proof
        &0 <= &3 / &2 /\ &0 <= &n [sufficient17] by (REWRITE_TAC [REAL_POS] THEN CONV_TAC REAL_RAT_REDUCE_CONV), hyp, case_hyp4;
      qed by MATCH_MP_TAC REAL_LE_MUL, sufficient17;
    end;
  qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient16;
end;
|miz}));;

let PII_ISQRT_INDUCT = Miz3_inline.prove
 (`!n. 50 <= n
       ==> ln(&n) * pii(n)
           <= &9 / &4 * (&3 / &2 * &n + ln(&(ISQRT(n))) * pii(ISQRT(n)))`,
  ("@binding:100/bertrand.ml:2703:4:PII_ISQRT_INDUCT:0", {miz|!n. (50 <= n
==> ln (&n) * pii n <=
    &9 / &4 * (&3 / &2 * &n + ln (&(ISQRT n)) * pii (ISQRT n)))
proof
  let n be num;
  assume 50 <= n [hyp];
  ~(ISQRT n = 0) [fact]
  proof
    ISQRT n = 0 ==> ~(0 <= n /\ n < 1) [sufficient50]
    proof
      assume ISQRT n = 0 [hyp3];
      50 <= n ==> ~(0 <= n /\ n < 1) [sufficient51] by ARITH_TAC, hyp3;
    qed by MATCH_MP_TAC, sufficient51, hyp;
    ~ ~(ISQRT n = 0) ==> ~(ISQRT n EXP 2 <= n /\ n < (ISQRT n + 1) EXP 2) [sufficient49] by SIMP_TAC [ARITH], hyp, sufficient50;
    ISQRT n EXP 2 <= n /\ n < (ISQRT n + 1) EXP 2 ==> ~(ISQRT n = 0) [sufficient48] by ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM], sufficient49;
  qed by MP_TAC (SPEC `n:num` ISQRT_WORKS), hyp, sufficient48;
  exists y. ln (&n) <= y /\ y <= ln (&(ISQRT n)) / (&4 / &9) [sufficient14]
  proof
    take ln ((&(ISQRT n) + &1) pow 2);
    thus ln (&n) <= ln ((&(ISQRT n) + &1) pow 2)
    proof
      50 <= n ==> 0 < n [sufficient47] by ARITH_TAC, fact;
      0 < n [sufficient46] by MATCH_MP_TAC, sufficient47, hyp;
      0 < n /\ n <= (ISQRT n + 1) EXP 2 [sufficient45] by SIMP_TAC [ISQRT_WORKS; LT_IMP_LE], hyp, fact, sufficient46;
      &0 < &n /\ &n <= (&(ISQRT n) + &1) pow 2 [sufficient44] by REWRITE_TAC
        [REAL_OF_NUM_ADD; REAL_OF_NUM_POW; REAL_OF_NUM_LE; REAL_OF_NUM_LT], sufficient45;
    qed by SUBGOAL_THEN `&0 < &n /\ &n <= (&(ISQRT n) + &1) pow 2`
      (fun th -> MESON_TAC [th; REAL_LTE_TRANS; LN_MONO_LE]), hyp, fact, sufficient44;
    thus ln ((&(ISQRT n) + &1) pow 2) <= ln (&(ISQRT n)) / (&4 / &9)
    proof
      exists y.
          ln (&1 + inv (&(ISQRT n))) <= y /\
          y <= ln (&(ISQRT n)) * (&9 * inv (&8) - &1) [sufficient24]
      proof
        take inv (&(ISQRT n));
        &7 <= &(ISQRT n) [first]
        proof
          7 EXP 2 < (ISQRT n + 1) EXP 2 [first2]
          proof
            exists n'. 7 EXP 2 <= n' /\ n' < (ISQRT n + 1) EXP 2 [sufficient33]
            proof
              take n;
              50 <= n ==> 49 <= n [sufficient36] by ARITH_TAC, fact;
              49 <= n [sufficient35] by MATCH_MP_TAC, sufficient36, hyp;
              7 EXP 2 <= n [sufficient34] by CONV_TAC NUM_REDUCE_CONV, hyp, fact, sufficient35;
            qed by REWRITE_TAC [ISQRT_WORKS], sufficient34;
          qed by MATCH_MP_TAC LET_TRANS, sufficient33;
          7 EXP 2 < (ISQRT n + 1) EXP 2 ==> 7 <= ISQRT n [second] by (REWRITE_TAC [num_CONV `2`; EXP_MONO_LT; NOT_SUC] THEN ARITH_TAC), hyp, fact;
          7 <= ISQRT n [sufficient32] by SUBGOAL_THEN `7 EXP 2 < (ISQRT n + 1) EXP 2` MP_TAC, hyp, fact, first2, second;
        qed by REWRITE_TAC [REAL_OF_NUM_LE], sufficient32;
        &7 <= &(ISQRT n) ==> &8 <= ln (&(ISQRT n)) * &(ISQRT n) [second2]
        proof
          now [sufficient42]
            assume forall x. &0 < x ==> ((\x. ln x * x - &8) diffl (&1 + ln x) - &0) x [hyp2];
            thus &8 <= ln (&7) * &7 /\
            (forall x.
                 &7 <= x ==> ((\x. ln x * x - &8) diffl (\x. (&1 + ln x) - &0) x) x) /\
            (forall x. &7 <= x ==> &0 <= (\x. (&1 + ln x) - &0) x)
            proof
              thus &8 <= ln (&7) * &7 by (CONV_TAC (ONCE_DEPTH_CONV LN_N2_CONV) THEN CONV_TAC REALCALC_REL_CONV), hyp, fact, hyp2;
              thus (forall x.
                   &7 <= x ==> ((\x. ln x * x - &8) diffl (\x. (&1 + ln x) - &0) x) x) /\
              (forall x. &7 <= x ==> &0 <= (\x. (&1 + ln x) - &0) x)
              proof
                (forall x. &7 <= x ==> ((\x. ln x * x - &8) diffl (&1 + ln x) - &0) x) /\
                (forall x. &7 <= x ==> &0 <= (&1 + ln x) - &0) [sufficient43]
                proof
                  thus forall x. &7 <= x ==> ((\x. ln x * x - &8) diffl (&1 + ln x) - &0) x
                  proof
                    let x be real;
                  qed by (DISCH_THEN (fun th -> then_ (FIRST_ASSUM MATCH_MP_TAC) (MP_TAC th)) THEN REAL_ARITH_TAC), hyp, fact, hyp2;
                  thus forall x. &7 <= x ==> &0 <= (&1 + ln x) - &0
                  proof
                    let x be real;
                  qed by (REWRITE_TAC [REAL_SUB_RZERO] THEN SIMP_TAC
                    [LN_POS;
                    REAL_LE_ADD;
                    REAL_POS;
                    REAL_ARITH `&7 <= x ==> &1 <= x`]), hyp, fact, hyp2;
                end;
              qed by REWRITE_TAC [], sufficient43;
            end;
          end;
          (forall x. &0 < x ==> ((\x. ln x * x - &8) diffl (&1 + ln x) - &0) x)
          ==> (exists d.
                   &8 <= ln (&7) * &7 /\
                   (forall x. &7 <= x ==> ((\x. ln x * x - &8) diffl d x) x) /\
                   (forall x. &7 <= x ==> &0 <= d x)) [sufficient41] by exec_tactic "W\n  (fun (asl, w) ->\n     let tm =\n       mk_abs\n         ((parse_term \"x:real\"),\n           (rand (rator (rand (body (rand (lhand w))))))) in\n     then_ DISCH_TAC (EXISTS_TAC tm))", hyp, fact, sufficient42;
          (forall x.
               &0 < x ==> ((\x. ln x * x - &8) diffl (inv x * x + ln x) - &0) x)
          ==> (exists d.
                   &8 <= ln (&7) * &7 /\
                   (forall x. &7 <= x ==> ((\x. ln x * x - &8) diffl d x) x) /\
                   (forall x. &7 <= x ==> &0 <= d x)) [sufficient40] by SIMP_TAC [REAL_MUL_LINV; REAL_LT_IMP_NZ], hyp, fact, sufficient41;
          (forall x.
               &0 < x
               ==> ((\x. ln x * x - &8) diffl
                    ((inv x * &1) * x + &1 * ln x) - &0)
                   x)
          ==> (exists d.
                   &8 <= ln (&7) * &7 /\
                   (forall x. &7 <= x ==> ((\x. ln x * x - &8) diffl d x) x) /\
                   (forall x. &7 <= x ==> &0 <= d x)) [sufficient39] by GEN_REWRITE_TAC ((o) LAND_CONV TOP_DEPTH_CONV)
            [REAL_MUL_LZERO; REAL_ADD_LID; REAL_ADD_RID; REAL_MUL_RID; REAL_MUL_LID], hyp, fact, sufficient40;
          exists d.
              &8 <= ln (&7) * &7 /\
              (forall x. &7 <= x ==> ((\x. ln x * x - &8) diffl d x) x) /\
              (forall x. &7 <= x ==> &0 <= d x) [sufficient38] by exec_tactic "W\n  (fun (asl, w) ->\n     let th =\n       DIFF_CONV\n         (lhand (rator (rand (body (rand (lhand (rand (body (rand w))))))))) in\n     MP_TAC th)", hyp, fact, sufficient39;
          forall x. &7 <= x ==> &8 <= ln x * x [sufficient37] by MATCH_MP_TAC OVERPOWER_LEMMA, sufficient38;
        qed by SPEC_TAC (`&(ISQRT n)`, `x:real`), hyp, fact, sufficient37;
        &8 <= ln (&(ISQRT n)) * &(ISQRT n) [sufficient31] by SUBGOAL_THEN `&7 <= &(ISQRT n)` MP_TAC, hyp, fact, first, second2;
        &8 * inv (&(ISQRT n)) <= ln (&(ISQRT n)) [sufficient30] by ASM_SIMP_TAC
          [GSYM real_div;
          REAL_LE_LDIV_EQ;
          REAL_OF_NUM_LT;
          ARITH_RULE `0 < n <=> ~(n = 0)`], hyp, fact, sufficient31;
        inv (&(ISQRT n)) * &8 <= ln (&(ISQRT n)) [sufficient29] by ONCE_REWRITE_TAC [REAL_MUL_SYM], sufficient30;
        inv (&(ISQRT n)) <= ln (&(ISQRT n)) / &8 [sufficient28] by SIMP_TAC [REAL_LE_RDIV_EQ; REAL_OF_NUM_LT; ARITH], hyp, fact, sufficient29;
        inv (&(ISQRT n)) <= ln (&(ISQRT n)) * inv (&8) [sufficient27] by REWRITE_TAC [GSYM real_div], sufficient28;
        &1 / &(ISQRT n) <= ln (&(ISQRT n)) * &1 / &8 [sufficient26] by REWRITE_TAC [real_div; REAL_MUL_LID], sufficient27;
        inv (&(ISQRT n)) <= ln (&(ISQRT n)) * (&9 * inv (&8) - &1) [sufficient25] by CONV_TAC REAL_RAT_REDUCE_CONV, hyp, fact, sufficient26;
      qed by ASM_SIMP_TAC [LN_LE; REAL_POS; REAL_LE_INV_EQ], hyp, fact, sufficient25;
      ln (&1 + inv (&(ISQRT n))) <= ln (&(ISQRT n)) * (&9 * inv (&8) - &1) [sufficient23] by MATCH_MP_TAC REAL_LE_TRANS, sufficient24;
      ln (&(ISQRT n) * inv (&(ISQRT n)) + &1 * inv (&(ISQRT n))) <=
      ln (&(ISQRT n)) * (&9 * inv (&8) - &1) [sufficient22] by ASM_SIMP_TAC [REAL_MUL_RINV; REAL_OF_NUM_EQ; ARITH; REAL_MUL_LID], hyp, fact, sufficient23;
      ln ((&(ISQRT n) + &1) / &(ISQRT n)) <= ln (&(ISQRT n)) * (&9 / &8 - &1) [sufficient21] by REWRITE_TAC [real_div; REAL_ADD_RDISTRIB], sufficient22;
      ln (&(ISQRT n) + &1) - ln (&(ISQRT n)) <=
      ln (&(ISQRT n)) * (&9 / &8 - &1) [sufficient20] by ASM_SIMP_TAC
        [GSYM LN_DIV;
        REAL_ARITH `&0 < x ==> &0 < x + &1`;
        REAL_OF_NUM_LT;
        ARITH_RULE `0 < n <=> ~(n = 0)`], hyp, fact, sufficient21;
      ln (&(ISQRT n) + &1) <= ln (&(ISQRT n)) * &9 / &8 [sufficient19] by MATCH_MP_TAC (REAL_ARITH `a - b <= b * (d - &1) ==> a <= b * d`), sufficient20;
      ln (&(ISQRT n) + &1) <=
      ln (&(ISQRT n)) * inv (&4 * inv (&9)) * inv (&2) [sufficient18] by CONV_TAC REAL_RAT_REDUCE_CONV, hyp, fact, sufficient19;
      ln (&(ISQRT n) + &1) <= ln (&(ISQRT n)) / (&4 / &9) / &2 [sufficient17] by REWRITE_TAC [real_div; GSYM REAL_MUL_ASSOC], sufficient18;
      ln (&(ISQRT n) + &1) * &2 <= ln (&(ISQRT n)) / (&4 / &9) [sufficient16] by SIMP_TAC [GSYM REAL_LE_RDIV_EQ; REAL_OF_NUM_LT; ARITH], hyp, fact, sufficient17;
      &2 * ln (&(ISQRT n) + &1) <= ln (&(ISQRT n)) / (&4 / &9) [sufficient15] by GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM], hyp, fact, sufficient16;
    qed by SIMP_TAC
      [LN_POW; REAL_POS; REAL_ARITH `&0 <= x ==> &0 < x + &1`], hyp, fact, sufficient15;
  end;
  ln (&n) <= ln (&(ISQRT n)) / (&4 / &9) [sufficient13] by MATCH_MP_TAC REAL_LE_TRANS, sufficient14;
  ln (&n) * &4 / &9 <= ln (&(ISQRT n)) [sufficient12] by SIMP_TAC [GSYM REAL_LE_RDIV_EQ; REAL_LT_DIV; REAL_OF_NUM_LT; ARITH], hyp, fact, sufficient13;
  &4 / &9 * ln (&n) <= ln (&(ISQRT n)) [sufficient11] by ONCE_REWRITE_TAC [REAL_MUL_SYM], sufficient12;
  inv (&9 / &4) * ln (&n) <= ln (&(ISQRT n)) [sufficient10] by CONV_TAC REAL_RAT_REDUCE_CONV, hyp, fact, sufficient11;
  inv (&9 / &4) * ln (&n) <= ln (&(ISQRT n)) /\ &0 <= pii n [sufficient9] by REWRITE_TAC [PII_POS], sufficient10;
  (inv (&9 / &4) * ln (&n)) * pii n <= ln (&(ISQRT n)) * pii n [sufficient8] by MATCH_MP_TAC REAL_LE_RMUL, sufficient9;
  ln (&(ISQRT n)) * (pii n - pii (ISQRT n)) <= &3 / &2 * &n
  ==> (inv (&9 / &4) * ln (&n)) * pii n <=
      &3 / &2 * &n + ln (&(ISQRT n)) * pii (ISQRT n) [sufficient7] by MATCH_MP_TAC
    (REAL_ARITH
       `a * p <= ls * p ==> ls * (p - ps) <= an ==> a * p <= an + ls * ps`), sufficient8;
  (~(ISQRT n = 0)
   ==> ln (&(ISQRT n)) * (pii n - pii (ISQRT n)) <= &3 / &2 * &n)
  ==> (inv (&9 / &4) * ln (&n)) * pii n <=
      &3 / &2 * &n + ln (&(ISQRT n)) * pii (ISQRT n) [sufficient6] by ASM_REWRITE_TAC [], hyp, fact, sufficient7;
  (inv (&9 / &4) * ln (&n)) * pii n <=
  &3 / &2 * &n + ln (&(ISQRT n)) * pii (ISQRT n) [sufficient5] by MP_TAC (SPECL [`ISQRT n`; `n:num`] PII_CHANGE), hyp, sufficient6;
  inv (&9 / &4) * ln (&n) * pii n <=
  &3 / &2 * &n + ln (&(ISQRT n)) * pii (ISQRT n) [sufficient4] by REWRITE_TAC [REAL_MUL_ASSOC], sufficient5;
  (ln (&n) * pii n) * inv (&9 / &4) <=
  &3 / &2 * &n + ln (&(ISQRT n)) * pii (ISQRT n) [sufficient3] by GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM], hyp, sufficient4;
  (ln (&n) * pii n) / (&9 / &4) <=
  &3 / &2 * &n + ln (&(ISQRT n)) * pii (ISQRT n) [sufficient2] by GEN_REWRITE_TAC LAND_CONV [real_div], hyp, sufficient3;
  ln (&n) * pii n <=
  (&3 / &2 * &n + ln (&(ISQRT n)) * pii (ISQRT n)) * &9 / &4 [sufficient] by SIMP_TAC [GSYM REAL_LE_LDIV_EQ; REAL_LT_DIV; REAL_OF_NUM_LT; ARITH], hyp, sufficient2;
qed by GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM], hyp, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence a bound by wellfounded induction.                                   *)
(* ------------------------------------------------------------------------- *)

let PII_UBOUND_5 = Miz3_inline.prove
 (`!n. 3 <= n ==> pii(n) <= &5 * (&n / ln(&n))`,
  ("@binding:100/bertrand.ml:2790:4:PII_UBOUND_5:0", {miz|forall n. 3 <= n ==> pii n <= &5 * &n / ln (&n)
proof
  forall n.
      (forall m. m < n ==> 3 <= m ==> ln (&m) * pii m <= &5 * &m)
      ==> 3 <= n
      ==> ln (&n) * pii n <= &5 * &n [sufficient4]
  proof
    let n be num;
    cases;
    suppose n < 50 [case_hyp];
    qed by ASM_SIMP_TAC [PII_UBOUND_CASES_50], case_hyp;
    suppose ~(n < 50) [case_hyp2];
      now [sufficient6]
        assume 50 <= n [hyp];
        thus (ISQRT n < n
         ==> 3 <= ISQRT n
         ==> ln (&(ISQRT n)) * pii (ISQRT n) <= &5 * &(ISQRT n))
        ==> 3 <= n
        ==> ln (&n) * pii n <= &5 * &n
        proof
          7 <= ISQRT n [fact]
          proof
            7 EXP 2 < (ISQRT n + 1) EXP 2 [first3]
            proof
              exists n'. 7 EXP 2 <= n' /\ n' < (ISQRT n + 1) EXP 2 [sufficient27]
              proof
                take n;
                50 <= n ==> 49 <= n [sufficient30] by ARITH_TAC;
                49 <= n [sufficient29] by MATCH_MP_TAC, sufficient30, hyp;
                7 EXP 2 <= n [sufficient28] by CONV_TAC NUM_REDUCE_CONV, hyp, sufficient29;
              qed by REWRITE_TAC [ISQRT_WORKS], sufficient28;
            qed by MATCH_MP_TAC LET_TRANS, sufficient27;
            7 EXP 2 < (ISQRT n + 1) EXP 2 ==> 7 <= ISQRT n [second3] by (REWRITE_TAC [num_CONV `2`; EXP_MONO_LT; NOT_SUC] THEN ARITH_TAC), hyp;
          qed by SUBGOAL_THEN `7 EXP 2 < (ISQRT n + 1) EXP 2` MP_TAC, hyp, first3, second3;
          ISQRT n < n [first]
          proof
            ISQRT n EXP 2 < n EXP 2 [first2]
            proof
              exists n'. ISQRT n EXP 2 <= n' /\ n' < n EXP 2 [sufficient8]
              proof
                take n;
                50 <= n ==> 1 < n /\ ~(n = 0) [sufficient13] by ARITH_TAC, fact;
                1 < n /\ ~(n = 0) [sufficient12] by MATCH_MP_TAC, sufficient13, hyp;
                1 * n < n * n [sufficient11] by REWRITE_TAC [LT_MULT_RCANCEL], sufficient12;
                n < n * n [sufficient10] by MATCH_MP_TAC (ARITH_RULE `1 * n < m ==> n < m`), sufficient11;
                n < n EXP 2 [sufficient9] by REWRITE_TAC [EXP_2], sufficient10;
              qed by REWRITE_TAC [ISQRT_WORKS], sufficient9;
            qed by MATCH_MP_TAC LET_TRANS, sufficient8;
            ISQRT n EXP 2 < n EXP 2 ==> ISQRT n < n [second] by REWRITE_TAC [num_CONV `2`; EXP_MONO_LT; NOT_SUC];
          qed by SUBGOAL_THEN `(ISQRT n) EXP 2 < n EXP 2` MP_TAC, hyp, fact, first2, second;
          ln (&(ISQRT n)) * pii (ISQRT n) <= &5 * &(ISQRT n)
          ==> ln (&n) * pii n <= &5 * &n [second2]
          proof
            assume ln (&(ISQRT n)) * pii (ISQRT n) <= &5 * &(ISQRT n) [hyp2];
            ln (&n) * pii n <=
            &9 / &4 * (&3 / &2 * &n + ln (&(ISQRT n)) * pii (ISQRT n)) [fact2] by MATCH_MP PII_ISQRT_INDUCT, hyp;
            exists y.
                &9 / &4 * (&3 / &2 * &n + ln (&(ISQRT n)) * pii (ISQRT n)) <= y /\
                y <= &5 * &n [sufficient16]
            proof
              take &9 / &4 * (&3 / &2 * &n + &5 * &(ISQRT n));
              thus &9 / &4 * (&3 / &2 * &n + ln (&(ISQRT n)) * pii (ISQRT n)) <=
              &9 / &4 * (&3 / &2 * &n + &5 * &(ISQRT n))
              proof
                &0 <= &9 / &4 /\
                &3 / &2 * &n + ln (&(ISQRT n)) * pii (ISQRT n) <=
                &3 / &2 * &n + &5 * &(ISQRT n) [sufficient26] by (CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REWRITE_TAC [REAL_LE_LADD]), hyp, fact, hyp2;
              qed by MATCH_MP_TAC REAL_LE_LMUL, sufficient26;
              thus &9 / &4 * (&3 / &2 * &n + &5 * &(ISQRT n)) <= &5 * &n
              proof
                exists y. &(ISQRT n) * &90 / &13 <= y /\ y <= &n [sufficient22]
                proof
                  take &(ISQRT n) * &7;
                  thus &(ISQRT n) * &90 / &13 <= &(ISQRT n) * &7
                  proof
                    &0 <= &(ISQRT n) /\ &90 / &13 <= &7 [sufficient25] by (REWRITE_TAC [REAL_POS] THEN CONV_TAC REAL_RAT_REDUCE_CONV), hyp, fact, hyp2;
                  qed by MATCH_MP_TAC REAL_LE_LMUL, sufficient25;
                  thus &(ISQRT n) * &7 <= &n
                  proof
                    exists n'. ISQRT n * 7 <= n' /\ n' <= n [sufficient24]
                    proof
                      take ISQRT n * ISQRT n;
                      thus ISQRT n * 7 <= ISQRT n * ISQRT n by ASM_REWRITE_TAC [LE_MULT_LCANCEL], fact;
                      thus ISQRT n * ISQRT n <= n by REWRITE_TAC [GSYM EXP_2; ISQRT_WORKS];
                    end;
                    ISQRT n * 7 <= n [sufficient23] by MATCH_MP_TAC LE_TRANS, sufficient24;
                  qed by REWRITE_TAC [REAL_OF_NUM_MUL; REAL_OF_NUM_LE], sufficient23;
                end;
                &(ISQRT n) * &90 / &13 <= &n [sufficient21] by MATCH_MP_TAC REAL_LE_TRANS, sufficient22;
                &(ISQRT n) * &45 * inv (&4) * inv (&13 * inv (&8)) <= &n [sufficient20] by CONV_TAC REAL_RAT_REDUCE_CONV, hyp, fact, hyp2, sufficient21;
                (&(ISQRT n) * &45 / &4) / (&13 / &8) <= &n [sufficient19] by REWRITE_TAC [real_div; GSYM REAL_MUL_ASSOC], sufficient20;
                &(ISQRT n) * &45 / &4 <= &n * &13 / &8 [sufficient18] by SIMP_TAC [GSYM REAL_LE_LDIV_EQ; REAL_LT_DIV; REAL_OF_NUM_LT; ARITH], hyp, fact, hyp2, sufficient19;
                &(ISQRT n) * &9 / &4 * &5 <= &n * (&5 - &9 / &4 * &3 / &2) [sufficient17] by CONV_TAC REAL_RAT_REDUCE_CONV, hyp, fact, hyp2, sufficient18;
              qed by MATCH_MP_TAC
                (REAL_ARITH
                   `i * (a * c) <= n * (d - a * b) ==> a * (b * n + c * i) <= d * n`), sufficient17;
            end;
            &9 / &4 * (&3 / &2 * &n + ln (&(ISQRT n)) * pii (ISQRT n)) <= &5 * &n [sufficient15] by MATCH_MP_TAC REAL_LE_TRANS, sufficient16;
            ln (&n) * pii n <=
            &9 / &4 * (&3 / &2 * &n + ln (&(ISQRT n)) * pii (ISQRT n))
            ==> ln (&n) * pii n <= &5 * &n [sufficient14] by MATCH_MP_TAC (REAL_ARITH `a <= b ==> x <= a ==> x <= b`), sufficient15;
          qed by MATCH_MP_TAC, sufficient14, fact2;
          (ISQRT n < n ==> ln (&(ISQRT n)) * pii (ISQRT n) <= &5 * &(ISQRT n))
          ==> ln (&n) * pii n <= &5 * &n [sufficient7] by ANTS_TAC, hyp, fact, first, second2;
        qed by ASM_SIMP_TAC
          [ARITH_RULE `7 <= n ==> 3 <= n`;
          ARITH_RULE `50 <= n ==> 3 <= n`], hyp, fact, sufficient7;
      end;
      (ISQRT n < n
       ==> 3 <= ISQRT n
       ==> ln (&(ISQRT n)) * pii (ISQRT n) <= &5 * &(ISQRT n))
      ==> 3 <= n
      ==> ln (&n) * pii n <= &5 * &n [sufficient5] by RULE_ASSUM_TAC (REWRITE_RULE [NOT_LT]), case_hyp2, sufficient6;
    qed by DISCH_THEN ((o) MP_TAC (SPEC `ISQRT n`)), case_hyp2, sufficient5;
  end;
  forall n. 3 <= n ==> ln (&n) * pii n <= &5 * &n [sufficient3] by MATCH_MP_TAC num_WF, sufficient4;
  forall n. 3 <= n ==> pii n * ln (&n) <= &5 * &n [sufficient2] by GEN_REWRITE_TAC ((o) ((o) BINDER_CONV RAND_CONV) LAND_CONV) [REAL_MUL_SYM], sufficient3;
  forall n. 3 <= n ==> pii n <= (&5 * &n) * inv (ln (&n)) [sufficient] by SIMP_TAC
    [GSYM real_div;
    REAL_LE_RDIV_EQ;
    LN_POS_LT;
    REAL_OF_NUM_LT;
    ARITH_RULE `3 <= n ==> 1 < n`], sufficient2;
qed by REWRITE_TAC [real_div; REAL_MUL_ASSOC], sufficient;
|miz}));;

(* ========================================================================= *)
(* HOL Light implementation of Wilf-Zeilberger and related methods.          *)
(*                                                                           *)
(* See J. Harrison, "Formal Proofs of Hypergeometric Sums", Journal of       *)
(* Automated Reasoning 55 (2015), DOI 10.1007/s10817-015-9338-0.             *)
(* ========================================================================= *)

needs "Multivariate/gamma.ml";;

(* ------------------------------------------------------------------------- *)
(* An ad-hoc real power function with properties we want.                    *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("spow",(24,"left"));;

let spow = new_definition
 `x spow y = if x = &0 then &0
             else if x < &0 then cos(y * pi) * (--x) rpow y else x rpow y`;;

let SPOW_STEP_UP = Miz3_inline.prove
 (`!x y. x spow (y + &1) = x spow y * x`,
  ("@binding:WZ/wz.ml:20:4:SPOW_STEP_UP:0", {miz|!x y. x spow real_add y (real_of_num 1) = real_mul (x spow y) x [1]
proof
  !y x. x spow real_add y (real_of_num 1) = real_mul (x spow y) x [2]
  proof
    let y x be real;
    x = (real_of_num 0)
    ==> x spow real_add y (real_of_num 1) = real_mul (x spow y) x [3]
    proof
      assume x = (real_of_num 0) [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [spow; REAL_LT_REFL; RPOW_ZERO; REAL_MUL_RZERO]),4;
    ~(x = (real_of_num 0))
    ==> x spow real_add y (real_of_num 1) = real_mul (x spow y) x [5]
    proof
      assume ~(x = (real_of_num 0)) [6];
      real_lt x (real_of_num 0)
      ==> real_mul (cos (real_mul (real_add y (real_of_num 1)) pi))
          (real_neg x rpow real_add y (real_of_num 1)) =
          real_mul
          (if T
           then real_mul (cos (real_mul y pi)) (real_neg x rpow y)
           else x rpow y)
          x [7]
      proof
        assume real_lt x (real_of_num 0) [8];
        real_mul
        (real_sub
         (real_mul (cos (real_mul y pi)) (real_neg (real_of_num 1)))
        (real_mul (sin (real_mul y pi)) (real_of_num 0)))
        (real_mul (real_neg x rpow y) (real_neg x)) =
        real_mul (real_mul (cos (real_mul y pi)) (real_neg x rpow y)) x [9]
          by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),6,8;
        real_mul (cos (real_add (real_mul y pi) pi))
        (real_mul (real_neg x rpow y) (real_neg x)) =
        real_mul (real_mul (cos (real_mul y pi)) (real_neg x rpow y)) x [10]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [COS_ADD; SIN_PI; COS_PI]),6,8,9;
        real_mul (cos (real_mul (real_add y (real_of_num 1)) pi))
        (real_mul (real_neg x rpow y) (real_neg x)) =
        real_mul (real_mul (cos (real_mul y pi)) (real_neg x rpow y)) x [11]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "(y + &1) * pi = y * pi + pi")]),6,8,10;
        real_mul (cos (real_mul (real_add y (real_of_num 1)) pi))
        (real_neg x rpow real_add y (real_of_num 1)) =
        real_mul (real_mul (cos (real_mul y pi)) (real_neg x rpow y)) x [12]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [RPOW_ADD; REAL_NEG_GT0; RPOW_POW; REAL_POW_1]),6,8,11;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),6,8,12;
      ~real_lt x (real_of_num 0)
      ==> x rpow real_add y (real_of_num 1) =
          real_mul
          (if F
           then real_mul (cos (real_mul y pi)) (real_neg x rpow y)
           else x rpow y)
          x [13]
      proof
        assume ~real_lt x (real_of_num 0) [14];
        real_mul (x rpow y) (x rpow (real_of_num 1)) =
        real_mul (x rpow y) x [15]
          by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [RPOW_POW; REAL_POW_1]),6,14;
        x rpow real_add y (real_of_num 1) = real_mul (x rpow y) x [16]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC
  [RPOW_ADD; REAL_ARITH (parse_term "~(x = &0) /\\ ~(x < &0) ==> &0 < x")]),6,14,15;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),6,14,16;
      (if real_lt x (real_of_num 0)
       then real_mul (cos (real_mul (real_add y (real_of_num 1)) pi))
            (real_neg x rpow real_add y (real_of_num 1))
       else x rpow real_add y (real_of_num 1)) =
      real_mul
      (if real_lt x (real_of_num 0)
       then real_mul (cos (real_mul y pi)) (real_neg x rpow y)
       else x rpow y)
      x [17] by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),6,7,13;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [spow; REAL_LT_REFL; RPOW_ZERO; REAL_MUL_RZERO]),6,17;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "x = &0")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let SPOW_STEP_DOWN = Miz3_inline.prove
 (`!x y. x spow (y - &1) = x spow y / x`,
  ("@binding:WZ/wz.ml:31:4:SPOW_STEP_DOWN:0", {miz|!x y. x spow real_sub y (real_of_num 1) = real_div (x spow y) x [1]
proof
  !y x. x spow real_sub y (real_of_num 1) = real_div (x spow y) x [2]
  proof
    let y x be real;
    x = (real_of_num 0)
    ==> x spow real_sub y (real_of_num 1) = real_div (x spow y) x [3]
    proof
      assume x = (real_of_num 0) [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC
  [spow; REAL_LT_REFL; RPOW_ZERO; REAL_ARITH (parse_term "x / &0 = &0")]),4;
    ~(x = (real_of_num 0))
    ==> x spow real_sub y (real_of_num 1) = real_div (x spow y) x [5]
    proof
      assume ~(x = (real_of_num 0)) [6];
      real_lt x (real_of_num 0)
      ==> real_mul (cos (real_mul (real_sub y (real_of_num 1)) pi))
          (real_neg x rpow real_sub y (real_of_num 1)) =
          real_div
          (if T
           then real_mul (cos (real_mul y pi)) (real_neg x rpow y)
           else x rpow y)
          x [7]
      proof
        assume real_lt x (real_of_num 0) [8];
        ~(x = (real_of_num 0))
        ==> real_lt x (real_of_num 0)
        ==> real_mul
            (real_add
             (real_mul (cos (real_mul y pi))
             (real_neg (real_of_num 1)))
            (real_mul (sin (real_mul y pi)) (real_of_num 0)))
            (real_div (real_neg x rpow y) (real_neg x)) =
            real_div
            (real_mul (cos (real_mul y pi)) (real_neg x rpow y))
            x [9] from CONV_TAC REAL_FIELD;
        real_mul
        (real_add
         (real_mul (cos (real_mul y pi)) (real_neg (real_of_num 1)))
        (real_mul (sin (real_mul y pi)) (real_of_num 0)))
        (real_div (real_neg x rpow y) (real_neg x)) =
        real_div (real_mul (cos (real_mul y pi)) (real_neg x rpow y)) x [10]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),6,8,9;
        real_mul (cos (real_sub (real_mul y pi) pi))
        (real_div (real_neg x rpow y) (real_neg x)) =
        real_div (real_mul (cos (real_mul y pi)) (real_neg x rpow y)) x [11]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [COS_SUB; SIN_PI; COS_PI]),6,8,10;
        real_mul (cos (real_mul (real_sub y (real_of_num 1)) pi))
        (real_div (real_neg x rpow y) (real_neg x)) =
        real_div (real_mul (cos (real_mul y pi)) (real_neg x rpow y)) x [12]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "(y - &1) * pi = y * pi - pi")]),6,8,11;
        real_mul (cos (real_mul (real_sub y (real_of_num 1)) pi))
        (real_neg x rpow real_sub y (real_of_num 1)) =
        real_div (real_mul (cos (real_mul y pi)) (real_neg x rpow y)) x [13]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [RPOW_SUB; REAL_NEG_GT0; RPOW_POW; REAL_POW_1]),6,8,12;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),6,8,13;
      ~real_lt x (real_of_num 0)
      ==> x rpow real_sub y (real_of_num 1) =
          real_div
          (if F
           then real_mul (cos (real_mul y pi)) (real_neg x rpow y)
           else x rpow y)
          x [14]
      proof
        assume ~real_lt x (real_of_num 0) [15];
        real_div (x rpow y) (x rpow (real_of_num 1)) =
        real_div (x rpow y) x [16]
          by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [RPOW_POW; REAL_POW_1]),6,15;
        x rpow real_sub y (real_of_num 1) = real_div (x rpow y) x [17]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC
  [RPOW_SUB; REAL_ARITH (parse_term "~(x = &0) /\\ ~(x < &0) ==> &0 < x")]),6,15,16;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),6,15,17;
      (if real_lt x (real_of_num 0)
       then real_mul (cos (real_mul (real_sub y (real_of_num 1)) pi))
            (real_neg x rpow real_sub y (real_of_num 1))
       else x rpow real_sub y (real_of_num 1)) =
      real_div
      (if real_lt x (real_of_num 0)
       then real_mul (cos (real_mul y pi)) (real_neg x rpow y)
       else x rpow y)
      x [18] by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),6,7,14;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC
  [spow; REAL_LT_REFL; RPOW_ZERO; REAL_ARITH (parse_term "x / &0 = &0")]),6,18;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "x = &0")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let SPOW_EQ_0 = Miz3_inline.prove
 (`!x y. x spow y = &0 <=> x = &0 \/ x < &0 /\ cos(y * pi) = &0`,
  ("@binding:WZ/wz.ml:43:4:SPOW_EQ_0:0", {miz|!x y.
    (x spow y = (real_of_num 0)) =
    (x = (real_of_num 0) \/
     real_lt x (real_of_num 0) /\ cos (real_mul y pi) = (real_of_num 0)) [1]
proof
  let x y be real;
  x = (real_of_num 0)
  ==> ((if x = (real_of_num 0)
        then (real_of_num 0)
        else if real_lt x (real_of_num 0)
             then real_mul (cos (real_mul y pi)) (real_neg x rpow y)
             else x rpow y) =
       (real_of_num 0)) =
      (x = (real_of_num 0) \/
       real_lt x (real_of_num 0) /\
       cos (real_mul y pi) = (real_of_num 0)) [2]
  proof
    assume x = (real_of_num 0) [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
  ~(x = (real_of_num 0))
  ==> ((if x = (real_of_num 0)
        then (real_of_num 0)
        else if real_lt x (real_of_num 0)
             then real_mul (cos (real_mul y pi)) (real_neg x rpow y)
             else x rpow y) =
       (real_of_num 0)) =
      (x = (real_of_num 0) \/
       real_lt x (real_of_num 0) /\
       cos (real_mul y pi) = (real_of_num 0)) [4]
  proof
    assume ~(x = (real_of_num 0)) [5];
    real_lt x (real_of_num 0)
    ==> (real_mul (cos (real_mul y pi)) (real_neg x rpow y) = (real_of_num 0)) =
    (T /\ cos (real_mul y pi) = (real_of_num 0)) [6]
    proof
      assume real_lt x (real_of_num 0) [7];
      (cos (real_mul y pi) = (real_of_num 0) \/
       real_neg x = (real_of_num 0) /\ ~(y = (real_of_num 0))) =
      cos (real_mul y pi) =
      (real_of_num 0) [8]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REAL_ARITH_TAC),5,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [RPOW_EQ_0; REAL_ENTIRE]),5,7,8;
    ~real_lt x (real_of_num 0)
    ==> (x rpow y = (real_of_num 0)) =
    (F /\ cos (real_mul y pi) = (real_of_num 0)) [9]
    proof
      assume ~real_lt x (real_of_num 0) [10];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [RPOW_EQ_0; REAL_ENTIRE]),5,10;
    ((if real_lt x (real_of_num 0)
     then real_mul (cos (real_mul y pi)) (real_neg x rpow y)
     else x rpow y) =
    (real_of_num 0)) =
    (real_lt x (real_of_num 0) /\ cos (real_mul y pi) = (real_of_num 0)) [11]
      by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),5,6,9;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),5,11;
  ((if x = (real_of_num 0)
    then (real_of_num 0)
    else if real_lt x (real_of_num 0)
         then real_mul (cos (real_mul y pi)) (real_neg x rpow y)
         else x rpow y) =
   (real_of_num 0)) =
  (x = (real_of_num 0) \/
   real_lt x (real_of_num 0) /\ cos (real_mul y pi) = (real_of_num 0)) [12]
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "x = &0")),2,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [spow]),12;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Version of REAL_FIELD where we conveniently have an implication with      *)
(* nonzeroness of any inverted terms.                                        *)
(* ------------------------------------------------------------------------- *)

let SPECIAL_REAL_FIELD_TAC =
  let is_inv =
    let inv_tm = `inv:real->real`
    and is_div = is_binop `(/):real->real->real` in
    fun tm -> (is_div tm || (is_comb tm && rator tm = inv_tm)) &&
              not(is_ratconst(rand tm)) in
  fun (asl,tm) ->
    let ant,con = dest_imp tm in
    let is_freeinv t = is_inv t && free_in t tm in
    let ivtms = setify(find_terms is_freeinv con) in
    let itms = setify(map rand (find_terms is_freeinv con)) in
    let hyps = map (fun t -> SPEC t REAL_MUL_RINV) itms in
    let aths = CONJUNCTS (ASSUME ant) in
    let pths = map (fun th -> tryfind (MP th) aths) hyps in
    let gvs = map (genvar o type_of) itms in
    (DISCH_TAC THEN MAP_EVERY MP_TAC pths THEN
     MAP_EVERY SPEC_TAC (zip ivtms gvs) THEN
     CONV_TAC REAL_RING) (asl,tm);;

(* ------------------------------------------------------------------------- *)
(* Generalizations of factorial and binomial coefficients to R.              *)
(* ------------------------------------------------------------------------- *)

let rfact = new_definition
 `rfact x = gamma(x + &1)`;;

let rbinom = new_definition
 `rbinom(n,k) = rfact n / (rfact k * rfact (n - k))`;;

let RFACT_STEP_UP = Miz3_inline.prove
 (`!n. rfact(n + &1) = if n = --(&1) then &1 else (n + &1) * rfact n`,
  ("@binding:WZ/wz.ml:84:4:RFACT_STEP_UP:0", {miz|!n. (rfact (n + &1) = (if n = -- &1 then &1 else (n + &1) * rfact n))
proof
  let n be real;
  gamma ((n + &1) + &1) =
  (if n = -- &1 then &1 else (n + &1) * gamma (n + &1)) [sufficient] by (GEN_REWRITE_TAC LAND_CONV [GAMMA_RECURRENCE] THEN REWRITE_TAC [REAL_ARITH `x:real = -- &1 <=> x + &1 = &0`]);
qed by REWRITE_TAC [rfact], sufficient;
|miz}));;

let RFACT_STEP_DOWN = Miz3_inline.prove
 (`!n. rfact(n - &1) = rfact n / n`,
  ("@binding:WZ/wz.ml:90:4:RFACT_STEP_DOWN:0", {miz|forall n. rfact (n - &1) = rfact n / n
proof
  let n be real;
  gamma ((n - &1 + &1) + &1) = gamma (n + &1) [first] by (TRY AP_TERM_TAC THEN REAL_ARITH_TAC);
  n - &1 + &1 = n [second] by REAL_ARITH_TAC;
  gamma ((n - &1 + &1) + &1) / (n - &1 + &1) = gamma (n + &1) / n [sufficient2] by BINOP_TAC, first, second;
  gamma (n - &1 + &1) = gamma (n + &1) / n [sufficient] by GEN_REWRITE_TAC LAND_CONV [GAMMA_RECURRENCE_ALT], sufficient2;
qed by REWRITE_TAC [rfact], sufficient;
|miz}));;

let RBINOM_TOP_STEP = Miz3_inline.prove
 (`!k n. ~(n + &1 = &0) /\ ~(n + &1 = k)
         ==> rbinom(n + &1,k) = (n + &1) / (n - k + &1) * rbinom (n,k)`,
  ("@binding:WZ/wz.ml:96:4:RBINOM_TOP_STEP:0", {miz|!k n.
    ~(real_add n (real_of_num 1) = (real_of_num 0)) /\
    ~(real_add n (real_of_num 1) = k)
    ==> rbinom (real_add n (real_of_num 1),k) =
        real_mul
        (real_div (real_add n (real_of_num 1))
        (real_add (real_sub n k) (real_of_num 1)))
        (rbinom (n,k)) [1]
proof
  !n k.
      ~(real_add n (real_of_num 1) = k)
      ==> ~(real_add n (real_of_num 1) = (real_of_num 0))
      ==> rbinom (real_add n (real_of_num 1),k) =
          real_mul
          (real_div (real_add n (real_of_num 1))
          (real_add (real_sub n k) (real_of_num 1)))
          (rbinom (n,k)) [2]
  proof
    let n k be real;
    assume ~(real_add n (real_of_num 1) = k) [3];
    assume ~(real_add n (real_of_num 1) = (real_of_num 0)) [4];
    ~(real_sub n k = real_neg (real_of_num 1))
    ==> ~(n = real_neg (real_of_num 1))
    ==> real_div (real_mul (real_add n (real_of_num 1)) (rfact n))
    (real_mul (rfact k)
    (real_mul (real_add (real_sub n k) (real_of_num 1))
    (rfact (real_sub n k)))) =
    real_mul
    (real_div (real_add n (real_of_num 1))
    (real_add (real_sub n k) (real_of_num 1)))
    (real_div (rfact n) (real_mul (rfact k) (rfact (real_sub n k)))) [5]
    proof
      assume ~(real_sub n k = real_neg (real_of_num 1)) [6];
      assume ~(n = real_neg (real_of_num 1)) [7];
      ~(real_add n (real_of_num 1) = (real_of_num 0))
      ==> ~(real_add n (real_of_num 1) = k)
      ==> ~(n = real_neg (real_of_num 1))
      ==> ~(real_sub n k = real_neg (real_of_num 1))
      ==> real_div (real_mul (real_add n (real_of_num 1)) (rfact n))
          (real_mul (rfact k)
          (real_mul (real_add (real_sub n k) (real_of_num 1))
          (rfact (real_sub n k)))) =
          real_mul
          (real_div (real_add n (real_of_num 1))
          (real_add (real_sub n k) (real_of_num 1)))
          (real_div (rfact n)
          (real_mul (rfact k) (rfact (real_sub n k)))) [8]
        from CONV_TAC REAL_FIELD;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),4,3,7,6,8;
    real_div
    (if n = real_neg (real_of_num 1)
     then (real_of_num 1)
     else real_mul (real_add n (real_of_num 1)) (rfact n))
    (real_mul (rfact k)
    (if real_sub n k = real_neg (real_of_num 1)
     then (real_of_num 1)
     else real_mul (real_add (real_sub n k) (real_of_num 1))
    (rfact (real_sub n k)))) =
    real_mul
    (real_div (real_add n (real_of_num 1))
    (real_add (real_sub n k) (real_of_num 1)))
    (real_div (rfact n) (real_mul (rfact k) (rfact (real_sub n k)))) [9]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (thenl_ COND_CASES_TAC [ASM_REAL_ARITH_TAC; ALL_TAC])),4,3,5;
    real_div (rfact (real_add n (real_of_num 1)))
    (real_mul (rfact k) (rfact (real_add (real_sub n k) (real_of_num 1)))) =
    real_mul
    (real_div (real_add n (real_of_num 1))
    (real_add (real_sub n k) (real_of_num 1)))
    (real_div (rfact n) (real_mul (rfact k) (rfact (real_sub n k)))) [10]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [RFACT_STEP_UP]),4,3,9;
    real_div (rfact (real_add n (real_of_num 1)))
    (real_mul (rfact k) (rfact (real_sub (real_add n (real_of_num 1)) k))) =
    real_mul
    (real_div (real_add n (real_of_num 1))
    (real_add (real_sub n k) (real_of_num 1)))
    (real_div (rfact n) (real_mul (rfact k) (rfact (real_sub n k)))) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "(n + &1) - k = (n - k) + &1")]),4,3,10;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [rbinom]),4,3,11;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let RBINOM_BOTTOM_STEP = Miz3_inline.prove
 (`!k n. ~(k + &1 = &0)
         ==> rbinom(n,k + &1) = (n - k) / (k + &1) * rbinom(n,k)`,
  ("@binding:WZ/wz.ml:105:4:RBINOM_BOTTOM_STEP:0", {miz|!k n.
    ~(real_add k (real_of_num 1) = (real_of_num 0))
    ==> rbinom (n,real_add k (real_of_num 1)) =
        real_mul (real_div (real_sub n k) (real_add k (real_of_num 1)))
        (rbinom (n,k)) [1]
proof
  !n k.
      ~(real_add k (real_of_num 1) = (real_of_num 0))
      ==> rbinom (n,real_add k (real_of_num 1)) =
          real_mul
          (real_div (real_sub n k) (real_add k (real_of_num 1)))
          (rbinom (n,k)) [2]
  proof
    let n k be real;
    assume ~(real_add k (real_of_num 1) = (real_of_num 0)) [3];
    k = real_neg (real_of_num 1)
    ==> real_div (rfact n)
    (real_mul (real_of_num 1)
    (real_div (rfact (real_sub n k)) (real_sub n k))) =
    real_mul (real_div (real_sub n k) (real_add k (real_of_num 1)))
    (real_div (rfact n) (real_mul (rfact k) (rfact (real_sub n k)))) [4]
    proof
      assume k = real_neg (real_of_num 1) [5];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REAL_ARITH_TAC),3,5;
    ~(k = real_neg (real_of_num 1))
    ==> real_div (rfact n)
    (real_mul (real_mul (real_add k (real_of_num 1)) (rfact k))
    (real_div (rfact (real_sub n k)) (real_sub n k))) =
    real_mul (real_div (real_sub n k) (real_add k (real_of_num 1)))
    (real_div (rfact n) (real_mul (rfact k) (rfact (real_sub n k)))) [6]
    proof
      assume ~(k = real_neg (real_of_num 1)) [7];
      ~(real_add k (real_of_num 1) = (real_of_num 0))
      ==> ~(k = real_neg (real_of_num 1))
      ==> real_div (rfact n)
          (real_mul (real_mul (real_add k (real_of_num 1)) (rfact k))
          (real_div (rfact (real_sub n k)) (real_sub n k))) =
          real_mul
          (real_div (real_sub n k) (real_add k (real_of_num 1)))
          (real_div (rfact n)
          (real_mul (rfact k) (rfact (real_sub n k)))) [8]
        from CONV_TAC REAL_FIELD;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),3,7,8;
    real_div (rfact n)
    (real_mul
    (if k = real_neg (real_of_num 1)
     then (real_of_num 1)
     else real_mul (real_add k (real_of_num 1)) (rfact k))
    (real_div (rfact (real_sub n k)) (real_sub n k))) =
    real_mul (real_div (real_sub n k) (real_add k (real_of_num 1)))
    (real_div (rfact n) (real_mul (rfact k) (rfact (real_sub n k)))) [9]
      by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),3,4,6;
    real_div (rfact n)
    (real_mul (rfact (real_add k (real_of_num 1)))
    (rfact (real_sub (real_sub n k) (real_of_num 1)))) =
    real_mul (real_div (real_sub n k) (real_add k (real_of_num 1)))
    (real_div (rfact n) (real_mul (rfact k) (rfact (real_sub n k)))) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [RFACT_STEP_UP; RFACT_STEP_DOWN]),3,9;
    real_div (rfact n)
    (real_mul (rfact (real_add k (real_of_num 1)))
    (rfact (real_sub n (real_add k (real_of_num 1))))) =
    real_mul (real_div (real_sub n k) (real_add k (real_of_num 1)))
    (real_div (rfact n) (real_mul (rfact k) (rfact (real_sub n k)))) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "n - (k + &1) = (n - k) - &1")]),3,10;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [rbinom]),3,11;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let RBINOM_TOP_STEP_DOWN = Miz3_inline.prove
 (`!k n. rbinom(n - &1,k) = (n - k) / n * rbinom(n,k)`,
  ("@binding:WZ/wz.ml:114:4:RBINOM_TOP_STEP_DOWN:0", {miz|forall k n. rbinom (n - &1,k) = (n - k) / n * rbinom (n,k)
proof
  let k n be real;
  rfact n / n / (rfact k * rfact (n - k) / (n - k)) =
  (n - k) / n * rfact n / (rfact k * rfact (n - k)) [sufficient2] by (REWRITE_TAC [real_div; REAL_INV_MUL; REAL_INV_INV] THEN REAL_ARITH_TAC);
  rfact (n - &1) / (rfact k * rfact (n - &1 - k)) =
  (n - k) / n * rfact n / (rfact k * rfact (n - k)) [sufficient] by REWRITE_TAC
    [RFACT_STEP_DOWN; REAL_ARITH `n - &1 - k = n - k - &1`], sufficient2;
qed by REWRITE_TAC [rbinom], sufficient;
|miz}));;

let RBINOM_BOTTOM_STEP_DOWN = Miz3_inline.prove
 (`!k n. ~(n + &1 = k) ==> rbinom(n,k - &1) = k / (n - k + &1) * rbinom(n,k)`,
  ("@binding:WZ/wz.ml:120:4:RBINOM_BOTTOM_STEP_DOWN:0", {miz|forall k n.
    ~(n + &1 = k)
    ==> rbinom (n,k - &1) = k / (n - k + &1) * rbinom (n,k)
proof
  let k n be real;
  assume ~(n + &1 = k) [hyp];
  rfact n / (rfact k / k * (n - k + &1) * rfact (n - k)) =
  k / (n - k + &1) * rfact n / (rfact k * rfact (n - k)) [sufficient3] by (REWRITE_TAC [real_div; REAL_INV_MUL; REAL_INV_INV] THEN REAL_ARITH_TAC), hyp;
  rfact n /
  (rfact k / k *
   (if n - k = -- &1 then &1 else (n - k + &1) * rfact (n - k))) =
  k / (n - k + &1) * rfact n / (rfact k * rfact (n - k)) [sufficient2] by ASM_SIMP_TAC [REAL_ARITH `n - k = -- &1 <=> n + &1 = k`], hyp, sufficient3;
  rfact n / (rfact k / k * rfact (n - (k - &1))) =
  k / (n - k + &1) * rfact n / (rfact k * rfact (n - k)) [sufficient] by ASM_SIMP_TAC
    [REAL_ARITH `n - (k - &1) = (n - k) + &1`; RFACT_STEP_UP], hyp, sufficient2;
qed by REWRITE_TAC [rbinom; RFACT_STEP_DOWN], sufficient;
|miz}));;

let RBINOM_STEP_BOTH_UP = Miz3_inline.prove
 (`!k n. ~(k + &1 = &0) /\ ~(n + &1 = &0)
         ==> rbinom(n + &1,k + &1) = (n + &1) / (k + &1) * rbinom(n,k)`,
  ("@binding:WZ/wz.ml:127:4:RBINOM_STEP_BOTH_UP:0", {miz|forall k n.
    ~(k + &1 = &0) /\ ~(n + &1 = &0)
    ==> rbinom (n + &1,k + &1) = (n + &1) / (k + &1) * rbinom (n,k)
proof
  forall k n.
      ~(k + &1 = &0) /\ ~(n + &1 = &0)
      ==> ((n + &1) * rfact n) / (((k + &1) * rfact k) * rfact (n - k)) =
          (n + &1) / (k + &1) * rfact n / (rfact k * rfact (n - k)) [sufficient2] by (REWRITE_TAC [real_div; REAL_INV_MUL; REAL_INV_INV] THEN REAL_ARITH_TAC);
  forall k n.
      ~(k + &1 = &0) /\ ~(n + &1 = &0)
      ==> rfact (n + &1) / (rfact (k + &1) * rfact (n - k)) =
          (n + &1) / (k + &1) * rfact n / (rfact k * rfact (n - k)) [sufficient] by SIMP_TAC [RFACT_STEP_UP; REAL_ARITH `n = --x <=> n + x = &0`], sufficient2;
qed by REWRITE_TAC [rbinom; REAL_ARITH `(n + &1) - (k + &1) = n - k`], sufficient;
|miz}));;

let RBINOM_STEP_BOTH_DOWN = Miz3_inline.prove
 (`!k n. rbinom(n - &1,k - &1) = k / n * rbinom(n,k)`,
  ("@binding:WZ/wz.ml:134:4:RBINOM_STEP_BOTH_DOWN:0", {miz|forall k n. rbinom (n - &1,k - &1) = k / n * rbinom (n,k)
proof
  forall k n.
      rfact n / n / (rfact k / k * rfact (n - k)) =
      k / n * rfact n / (rfact k * rfact (n - k)) [sufficient2] by (REWRITE_TAC [real_div; REAL_INV_MUL; REAL_INV_INV] THEN REAL_ARITH_TAC);
  forall k n.
      rfact (n - &1) / (rfact (k - &1) * rfact (n - k)) =
      k / n * rfact n / (rfact k * rfact (n - k)) [sufficient] by REWRITE_TAC [RFACT_STEP_DOWN], sufficient2;
qed by REWRITE_TAC [rbinom; REAL_ARITH `(n - &1) - (k - &1) = n - k`], sufficient;
|miz}));;

let LIM_RFACT = Miz3_inline.prove
 (`!net:(A)net nn n.
        (nn ---> &n) net ==> ((\a. rfact(nn a)) ---> &(FACT n)) net`,
  ("@binding:WZ/wz.ml:140:4:LIM_RFACT:0", {miz|!(net:(A)net) nn n. ((nn ---> &n) net ==> ((\a. rfact (nn a)) ---> &(FACT n)) net)
proof
  let net be (A)net;
  let nn be A->real;
  let n be num;
  assume (nn ---> &n) net [hyp];
  forall n'. ~((&n + &1) + &n' = &0) [sufficient4] by REAL_ARITH_TAC, hyp;
  gamma real_continuous atreal (&n + &1) [sufficient3] by MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_GAMMA, sufficient4;
  gamma real_continuous atreal (&(n + 1)) /\
  ((\a. nn a + &1) ---> &(n + 1)) net [sufficient2] by ASM_SIMP_TAC [GSYM REAL_OF_NUM_ADD; REALLIM_ADD; REALLIM_CONST], hyp, sufficient3;
  ((\a. gamma (nn a + &1)) ---> gamma (&(n + 1))) net [sufficient] by MATCH_MP_TAC (SPEC `gamma` REALLIM_REAL_CONTINUOUS_FUNCTION), sufficient2;
qed by REWRITE_TAC [rfact; GSYM GAMMA_FACT], sufficient;
|miz}));;

let LIM_INV_RFACT = Miz3_inline.prove
 (`!net:(A)net nn x.
        integer x /\ x < &0 /\ (nn ---> x) net
        ==> ((\a. inv(rfact(nn a))) ---> &0) net`,
  ("@binding:WZ/wz.ml:148:4:LIM_INV_RFACT:0", {miz|!net (nn :A->real) x.
    integer x /\
    real_lt x (real_of_num 0) /\
    ((nn :A->real) ---> x) net
    ==> ((\a. real_inv (rfact ((nn :A->real) a))) ---> (real_of_num 0))
        net [1]
proof
  !x (nn :A->real) net.
      ((nn :A->real) ---> x) net
      ==> real_lt x (real_of_num 0)
      ==> integer x
      ==> ((\a. real_inv (rfact ((nn :A->real) a))) --->
           (real_of_num 0))
          net [2]
  proof
    let x be real;
    let nn be A->real;
    let net be (A)net;
    assume (nn ---> x) net [3];
    assume real_lt x (real_of_num 0) [4];
    assume integer x [5];
    !m.
    (nn ---> (real_of_num m)) net
    ==> real_lt (real_of_num m) (real_of_num 0)
    ==> (?n.
       real_add (real_add (real_of_num m) (real_of_num 1))
       (real_of_num n) =
       (real_of_num 0)) [6]
    proof
      let m be num;
      assume (nn ---> (real_of_num m)) net [7];
      assume real_lt (real_of_num m) (real_of_num 0) [8];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REAL_ARITH_TAC),8,7;
    !m.
    (nn ---> real_neg (real_of_num m)) net
    ==> real_lt (real_neg (real_of_num m)) (real_of_num 0)
    ==> (?n.
       real_add (real_add (real_neg (real_of_num m)) (real_of_num 1))
       (real_of_num n) =
       (real_of_num 0)) [9]
    proof
      let m be num;
      assume (nn ---> real_neg (real_of_num m)) net [10];
      assume real_lt (real_neg (real_of_num m)) (real_of_num 0) [11];
      real_lt (real_of_num 0) (real_of_num m)
      ==> (real_of_num (m - 1)) =
          real_sub (real_of_num m) (real_of_num 1) [12]
        by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [REAL_OF_NUM_LT; REAL_OF_NUM_SUB; LE_1]),10;
      (real_of_num (m - 1)) = real_sub (real_of_num m) (real_of_num 1) [13]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC (MATCH_MP (REAL_ARITH (parse_term "--x < &0 ==> &0 < x"))))),11,10,12;
      real_add (real_add (real_neg (real_of_num m)) (real_of_num 1))
      (real_of_num (m - 1)) =
      (real_of_num 0) [14]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "(--x + &1) + y = &0 <=> y = x - &1")]),11,10,13;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "m - 1")),11,10,14;
    (?n. x = (real_of_num n) \/ x = real_neg (real_of_num n))
    ==> (?n.
    real_add (real_add x (real_of_num 1)) (real_of_num n) =
    (real_of_num 0)) [15]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "m:num") (DISJ_CASES_THEN SUBST_ALL_TAC))),4,3,6,9;
    ?n. real_add (real_add x (real_of_num 1)) (real_of_num n) = (real_of_num 0) [16]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [is_int]))),5,4,3,15;
    real_inv (gamma (real_add x (real_of_num 1))) = (real_of_num 0) [17]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GAMMA_EQ_0; REAL_INV_EQ_0]),5,4,3,16;
    (real_of_num 0) = real_inv (gamma (real_add x (real_of_num 1))) [18]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC SYM_CONV),5,4,3,17;
    real_inv o gamma real_continuous atreal (real_add x (real_of_num 1)) /\
    ((\a. real_add (nn a) (real_of_num 1)) ---> real_add x (real_of_num 1)) net [19]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [REAL_CONTINUOUS_ATREAL_RECIP_GAMMA; REALLIM_ADD; REALLIM_CONST]),5,4,3;
    ((\a. real_inv (gamma (real_add (nn a) (real_of_num 1)))) --->
    real_inv (gamma (real_add x (real_of_num 1))))
    net [20]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (REWRITE_RULE [o_THM]
     (SPEC (parse_term "inv o gamma") REALLIM_REAL_CONTINUOUS_FUNCTION))),5,4,3,19;
    ((\a. real_inv (rfact (nn a))) --->
    real_inv (gamma (real_add x (real_of_num 1))))
    net [21]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [rfact]),5,4,3,20;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "&0 = inv(gamma(x + &1))") SUBST1_TAC),5,4,3,18,21;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let LIM_RBINOM = Miz3_inline.prove
 (`!net:(A)net nn kk n k.
        (nn ---> &n) net /\ (kk ---> &k) net
        ==> ((\a. rbinom(nn a,kk a)) ---> &(binom(n,k))) net`,
  ("@binding:WZ/wz.ml:166:4:LIM_RBINOM:0", {miz|!net (nn :A->real) kk n k.
    ((nn :A->real) ---> (real_of_num n)) net /\
    (kk ---> (real_of_num k)) net
    ==> ((\a. rbinom ((nn :A->real) a,kk a)) --->
         (real_of_num (binom (n,k))))
        net [1]
proof
  !nn (kk :A->real) n k net.
      ((kk :A->real) ---> (real_of_num k)) net
      ==> (nn ---> (real_of_num n)) net
      ==> ((\a. rbinom (nn a,(kk :A->real) a)) --->
           (real_of_num (binom (n,k))))
          net [2]
  proof
    let nn kk be A->real;
    let n k be num;
    let net be (A)net;
    assume (kk ---> (real_of_num k)) net [3];
    assume (nn ---> (real_of_num n)) net [4];
    k <= n
    ==> ((\a.
    real_div (rfact (nn a))
    (real_mul (rfact (kk a)) (rfact (real_sub (nn a) (kk a))))) --->
    real_div (real_of_num (FACT n))
    (real_mul (real_of_num (FACT (n - k))) (real_of_num (FACT k))))
    net [5]
    proof
      assume k <= n [6];
      ((\a. real_sub (nn a) (kk a)) ---> (real_of_num (n - k))) net [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [REALLIM_SUB; GSYM REAL_OF_NUM_SUB]),4,3,6;
      ((\a. rfact (real_sub (nn a) (kk a))) --->
       (real_of_num (FACT (n - k))))
      net [8]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC LIM_RFACT),4,3,6,7;
      ((\a. rfact (kk a)) ---> (real_of_num (FACT k))) net /\
      ((\a. rfact (real_sub (nn a) (kk a))) --->
       (real_of_num (FACT (n - k))))
      net [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [REAL_OF_NUM_EQ; FACT_NZ; LIM_RFACT]),4,3,6,8;
      ((\a. real_mul (rfact (kk a)) (rfact (real_sub (nn a) (kk a)))) --->
       real_mul (real_of_num (FACT k)) (real_of_num (FACT (n - k))))
      net [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REALLIM_MUL),4,3,6,9;
      ((\a. real_mul (rfact (kk a)) (rfact (real_sub (nn a) (kk a)))) --->
       real_mul (real_of_num (FACT (n - k))) (real_of_num (FACT k)))
      net [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM]),4,3,6,10;
      ((\a. rfact (nn a)) ---> (real_of_num (FACT n))) net /\
      ((\a. real_mul (rfact (kk a)) (rfact (real_sub (nn a) (kk a)))) --->
       real_mul (real_of_num (FACT (n - k))) (real_of_num (FACT k)))
      net /\
      ~(real_mul (real_of_num (FACT (n - k))) (real_of_num (FACT k)) =
        (real_of_num 0)) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [REAL_ENTIRE; REAL_OF_NUM_EQ; FACT_NZ; LIM_RFACT]),4,3,6,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REALLIM_DIV),4,3,6,12;
    ~(k <= n)
    ==> ((\a.
    real_div (rfact (nn a))
    (real_mul (rfact (kk a)) (rfact (real_sub (nn a) (kk a))))) --->
    (real_of_num 0))
    net [13]
    proof
      assume ~(k <= n) [14];
      ((\a. rfact (kk a)) ---> (real_of_num (FACT k))) net /\
      ~((real_of_num (FACT k)) = (real_of_num 0)) [15]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [LIM_RFACT; REAL_OF_NUM_EQ; FACT_NZ]),4,3,14;
      ((\a. real_inv (rfact (kk a))) --->
       real_inv (real_of_num (FACT k)))
      net [16]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REALLIM_INV),4,3,14,15;
      ((\a. rfact (nn a)) ---> (real_of_num (FACT n))) net /\
      ((\a. real_inv (rfact (kk a))) --->
       real_inv (real_of_num (FACT k)))
      net [17]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [LIM_RFACT]),4,3,14,16;
      ((\a. real_mul (rfact (nn a)) (real_inv (rfact (kk a)))) --->
       real_mul (real_of_num (FACT n))
       (real_inv (real_of_num (FACT k))))
      net [18]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REALLIM_MUL),4,3,14,17;
      ~real_le (real_of_num k) (real_of_num n)
      ==> real_lt (real_sub (real_of_num n) (real_of_num k))
          (real_of_num 0) [19]
      proof
        assume ~real_le (real_of_num k) (real_of_num n) [20];
      qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REAL_ARITH_TAC),4,3,20;
      real_lt (real_sub (real_of_num n) (real_of_num k))
      (real_of_num 0) [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [GSYM REAL_OF_NUM_LE])),4,3,14,19;
      integer (real_sub (real_of_num n) (real_of_num k)) /\
      real_lt (real_sub (real_of_num n) (real_of_num k))
      (real_of_num 0) /\
      ((\a. real_sub (nn a) (kk a)) --->
       real_sub (real_of_num n) (real_of_num k))
      net [22]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [INTEGER_CLOSED; REALLIM_SUB]),4,3,14,21;
      ?x.
          integer x /\
          real_lt x (real_of_num 0) /\
          ((\a. real_sub (nn a) (kk a)) ---> x) net [23]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "&n - &k:real")),4,3,14,22;
      ((\a. real_inv (rfact (real_sub (nn a) (kk a)))) --->
       (real_of_num 0))
      net [24]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC LIM_INV_RFACT),4,3,14,23;
      ((\a. real_mul (rfact (nn a)) (real_inv (rfact (kk a)))) --->
       real_mul (real_of_num (FACT n))
       (real_inv (real_of_num (FACT k))))
      net /\
      ((\a. real_inv (rfact (real_sub (nn a) (kk a)))) --->
       (real_of_num 0))
      net [25]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,3,14,18,24;
      ((\a.
            real_mul
            (real_mul (rfact (nn a)) (real_inv (rfact (kk a))))
            (real_inv (rfact (real_sub (nn a) (kk a))))) --->
       real_mul
       (real_mul (real_of_num (FACT n))
       (real_inv (real_of_num (FACT k))))
       (real_of_num 0))
      net [26]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REALLIM_MUL),4,3,14,25;
      ((\a.
            real_mul
            (real_mul (rfact (nn a)) (real_inv (rfact (kk a))))
            (real_inv (rfact (real_sub (nn a) (kk a))))) --->
       (real_of_num 0))
      net [27]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SUBST1_TAC (REAL_ARITH (parse_term "&0 = (&(FACT n) * inv(&(FACT k))) * &0"))),4,3,14,26;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [real_div; REAL_INV_MUL; REAL_MUL_ASSOC]),4,3,14,27;
    ((\a.
    real_div (rfact (nn a))
    (real_mul (rfact (kk a)) (rfact (real_sub (nn a) (kk a))))) --->
    (if k <= n
     then real_div (real_of_num (FACT n))
    (real_mul (real_of_num (FACT (n - k))) (real_of_num (FACT k)))
     else (real_of_num 0)))
    net [28] by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),4,3,5,13;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [rbinom; REAL_OF_NUM_BINOM]),4,3,28;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let REALLIM_SPOW = Miz3_inline.prove
 (`!net:A net f l.
        (f ---> l) net ==> ((\x. t spow f x) ---> t spow l) net`,
  ("@binding:WZ/wz.ml:190:4:REALLIM_SPOW:0", {miz|parameter t be real;
!net (f :A->real) l.
    ((f :A->real) ---> l) net
    ==> ((\x. t spow (f :A->real) x) ---> t spow l) net [1]
proof
  !(f :A->real) l net.
      ((f :A->real) ---> l) net
      ==> ((\x. t spow (f :A->real) x) ---> t spow l) net [2]
  proof
    let f be A->real;
    let l be real;
    let net be (A)net;
    t = (real_of_num 0)
    ==> (f ---> l) net
    ==> ((\x. t spow f x) ---> t spow l) net [3]
    proof
      assume t = (real_of_num 0) [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [spow; REALLIM_CONST]),4;
    ~(t = (real_of_num 0))
    ==> (f ---> l) net
    ==> ((\x. t spow f x) ---> t spow l) net [5]
    proof
      assume ~(t = (real_of_num 0)) [6];
      (f ---> l) net
      ==> ((\x.
                if real_lt t (real_of_num 0)
                then real_mul (cos (real_mul (f x) pi))
                     (real_neg t rpow f x)
                else t rpow f x) --->
           (if real_lt t (real_of_num 0)
            then real_mul (cos (real_mul l pi)) (real_neg t rpow l)
            else t rpow l))
          net [7]
      proof
        assume (f ---> l) net [8];
        real_lt t (real_of_num 0)
        ==> ((\x.
                  if real_lt t (real_of_num 0)
                  then real_mul (cos (real_mul (f x) pi))
                       (real_neg t rpow f x)
                  else t rpow f x) --->
             (if real_lt t (real_of_num 0)
              then real_mul (cos (real_mul l pi)) (real_neg t rpow l)
              else t rpow l))
            net [9]
        proof
          assume real_lt t (real_of_num 0) [10];
          (cos:real->real) real_continuous
          (atreal:real->(real)net)
          ((real_mul:real->real->real) (l:real) (pi:real)) /\
          ((\(_4317467:real).
                (real_mul:real->real->real) (_4317467:real) (pi:real)) --->
           (real_mul:real->real->real) (l:real) (pi:real))
          ((atreal:real->(real)net) (l:real)) [11]
            by MIZ3_HOL_CONTEXT [""; ""] (SIMP_TAC [REALLIM_RMUL; REALLIM_ATREAL_ID; REAL_CONTINUOUS_AT_COS]),6,10;
          ((\(_4317467:real).
                (cos:real->real)
                ((real_mul:real->real->real) (_4317467:real) (pi:real))) --->
           (cos:real->real)
           ((real_mul:real->real->real) (l:real) (pi:real)))
          ((atreal:real->(real)net) (l:real)) [12]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (ISPEC (parse_term "cos") REALLIM_REAL_CONTINUOUS_FUNCTION)),6,10,11;
          (eventually:(A->bool)->(A)net->bool)
          (\(w:A).
               (f:A->real) (w:A) = (l:real)
               ==> (cos:real->real)
                   ((real_mul:real->real->real) (l:real) (pi:real)) =
                   (cos:real->real)
                   ((real_mul:real->real->real) (l:real) (pi:real)))
          (net:(A)net) /\
          ((\(_4317467:real).
                (cos:real->real)
                ((real_mul:real->real->real) (_4317467:real) (pi:real))) --->
           (cos:real->real)
           ((real_mul:real->real->real) (l:real) (pi:real)))
          ((atreal:real->(real)net) (l:real)) [13]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EVENTUALLY_TRUE]),6,10,12;
          ((\x. cos (real_mul (f x) pi)) ---> cos (real_mul l pi)) net [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC
     (MATCH_MP
        (REWRITE_RULE [o_DEF]
           (ONCE_REWRITE_RULE [IMP_CONJ] REALLIM_COMPOSE_AT))))),6,8,10,13;
          ((\x. cos (real_mul (f x) pi)) ---> cos (real_mul l pi)) net /\
          ((\x. real_neg t rpow f x) ---> real_neg t rpow l) net [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC
  [REALLIM_RPOW_COMPOSE;
  REALLIM_CONST;
  REAL_NEG_GT0;
  REAL_ARITH (parse_term "~(t = &0) /\\ ~(t < &0) ==> &0 < t")]),6,8,10,14;
          ((\x.
                real_mul (cos (real_mul (f x) pi))
                (real_neg t rpow f x)) --->
           real_mul (cos (real_mul l pi)) (real_neg t rpow l))
          net [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT (MATCH_MP_TAC REALLIM_MUL)),6,8,10,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),6,8,10,16;
        ~real_lt t (real_of_num 0)
        ==> ((\x.
                  if real_lt t (real_of_num 0)
                  then real_mul (cos (real_mul (f x) pi))
                       (real_neg t rpow f x)
                  else t rpow f x) --->
             (if real_lt t (real_of_num 0)
              then real_mul (cos (real_mul l pi)) (real_neg t rpow l)
              else t rpow l))
            net [17]
        proof
          assume ~real_lt t (real_of_num 0) [18];
          ((\x. t rpow f x) ---> t rpow l) net [19] by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC
  [REALLIM_RPOW_COMPOSE;
  REALLIM_CONST;
  REAL_NEG_GT0;
  REAL_ARITH (parse_term "~(t = &0) /\\ ~(t < &0) ==> &0 < t")]),6,8,18;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),6,8,18,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "t < &0")),6,8,9,17;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [spow; REALLIM_CONST]),6,7;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "t = &0")),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let REALLIM_SPOW_COMPOSE = Miz3_inline.prove
 (`!net:A net f g l m.
        (f ---> l) net /\ (g ---> m) net /\ ~(l = &0)
        ==> ((\x. (f x) spow (g x)) ---> l spow m) net`,
  ("@binding:WZ/wz.ml:206:4:REALLIM_SPOW_COMPOSE:0", {miz|!(net:(A)net) f g l m. ((f ---> l) net /\ (g ---> m) net /\ ~(l = &0)
==> ((\x. f x spow g x) ---> l spow m) net)
proof
  let net be (A)net;
  let f g be A->real;
  let l m be real;
  assume (f ---> l) net /\ (g ---> m) net /\ ~(l = &0) [hyp];
  (f ---> l) net [part] by MESON_TAC, hyp;
  (g ---> m) net [part2] by MESON_TAC, hyp;
  ~(l = &0) [part3] by MESON_TAC, hyp;
  now [first]
    assume &0 < l [hyp2];
    assume ~(l < &0) [hyp3];
    thus ((\x. f x spow g x) ---> l spow m) net
    proof
      exists f'.
          eventually (\x. f' x = (\x. f x spow g x) x) net /\
          (f' ---> l rpow m) net [sufficient3]
      proof
        take \x. f x rpow g x;
        eventually (\x. f x rpow g x = f x spow g x) net /\
        ((\x. f x rpow g x) ---> l rpow m) net [sufficient4]
        proof
          thus eventually (\x. f x rpow g x = f x spow g x) net
          proof
            exists p.
                (forall x. p x ==> (\x. f x rpow g x = f x spow g x) x) /\
                eventually p net [sufficient6]
            proof
              take \x. &0 < f x;
              exists p. (forall x. p x ==> (\x. &0 < f x) x) /\ eventually p net [sufficient8]
              proof
                take \x. abs (f x - l) < l;
                (forall x. abs (f x - l) < l ==> &0 < f x) /\
                eventually (\x. abs (f x - l) < l) net [sufficient9]
                proof
                  thus forall x. abs (f x - l) < l ==> &0 < f x by REAL_ARITH_TAC, part, part2, part3, hyp2, hyp3;
                  thus eventually (\x. abs (f x - l) < l) net by FIRST_X_ASSUM ((o) MATCH_MP_TAC (REWRITE_RULE [tendsto_real])), part, part2, part3, hyp2, hyp3, hyp2;
                end;
              qed by REWRITE_TAC [], sufficient9;
              eventually (\x. &0 < f x) net [sufficient7] by MATCH_MP_TAC EVENTUALLY_MONO, sufficient8;
            qed by SIMP_TAC [spow; REAL_ARITH `&0 < x ==> ~(x = &0) /\ ~(x < &0)`], part, part2, part3, hyp2, hyp3, sufficient7;
          qed by MATCH_MP_TAC EVENTUALLY_MONO, sufficient6;
          thus ((\x. f x rpow g x) ---> l rpow m) net
          proof
            (f ---> l) net /\ (g ---> m) net /\ &0 < l [sufficient5] by ASM_REWRITE_TAC [], part, part2, hyp2;
          qed by MATCH_MP_TAC REALLIM_RPOW_COMPOSE, sufficient5;
        end;
      qed by REWRITE_TAC [], sufficient4;
      ((\x. f x spow g x) ---> l rpow m) net [sufficient2] by MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY, sufficient3;
      ((\x. f x spow g x) --->
       (if l = &0
        then &0
        else if l < &0 then cos (m * pi) * --l rpow m else l rpow m))
      net [sufficient] by ASM_REWRITE_TAC [], part, part2, part3, hyp2, hyp3, sufficient2;
    qed by GEN_REWRITE_TAC LAND_CONV [spow], part, part2, part3, hyp2, hyp3, sufficient;
  end;
  now [second]
    assume l < &0 [hyp4];
    assume ~(&0 < l) [hyp5];
    thus ((\x. f x spow g x) ---> l spow m) net
    proof
      exists f'.
          eventually (\x. f' x = (\x. f x spow g x) x) net /\
          (f' ---> cos (m * pi) * --l rpow m) net [sufficient12]
      proof
        take \x. cos (g x * pi) * --f x rpow g x;
        eventually (\x. cos (g x * pi) * --f x rpow g x = f x spow g x) net /\
        ((\x. cos (g x * pi) * --f x rpow g x) ---> cos (m * pi) * --l rpow m)
        net [sufficient13]
        proof
          thus eventually (\x. cos (g x * pi) * --f x rpow g x = f x spow g x) net
          proof
            exists p.
                (forall x.
                     p x ==> (\x. cos (g x * pi) * --f x rpow g x = f x spow g x) x) /\
                eventually p net [sufficient19]
            proof
              take \x. f x < &0;
              exists p. (forall x. p x ==> (\x. f x < &0) x) /\ eventually p net [sufficient21]
              proof
                take \x. abs (f x - l) < --l;
                (forall x. abs (f x - l) < --l ==> f x < &0) /\
                eventually (\x. abs (f x - l) < --l) net [sufficient22]
                proof
                  thus forall x. abs (f x - l) < --l ==> f x < &0 by REAL_ARITH_TAC, part, part2, part3, hyp4, hyp5;
                  thus eventually (\x. abs (f x - l) < --l) net
                  proof
                    &0 < --l [sufficient23] by ASM_REWRITE_TAC [REAL_NEG_GT0], hyp4;
                  qed by FIRST_X_ASSUM ((o) MATCH_MP_TAC (REWRITE_RULE [tendsto_real])), part, part2, part3, hyp4, hyp5, sufficient23;
                end;
              qed by REWRITE_TAC [], sufficient22;
              eventually (\x. f x < &0) net [sufficient20] by MATCH_MP_TAC EVENTUALLY_MONO, sufficient21;
            qed by SIMP_TAC [spow; REAL_ARITH `x < &0 ==> ~(x = &0)`], part, part2, part3, hyp4, hyp5, sufficient20;
          qed by MATCH_MP_TAC EVENTUALLY_MONO, sufficient19;
          thus ((\x. cos (g x * pi) * --f x rpow g x) ---> cos (m * pi) * --l rpow m)
          net
          proof
            ((((/\) :bool->bool->bool)
              ((((real_continuous) :(real->real)->(real)net->bool)
                (cos :real->real))
               ((atreal :real->(real)net)
                (((real_mul :real->real->real) (m :real)) (pi :real)))))
             (((((--->) :(real->real)->real->(real)net->bool)
                (\(_4317467 :real).
                 (((real_mul :real->real->real) (_4317467 :real)) (pi :real))))
               (((real_mul :real->real->real) (m :real)) (pi :real)))
              ((atreal :real->(real)net) (m :real)))) [sufficient18] by SIMP_TAC [REALLIM_RMUL; REALLIM_ATREAL_ID; REAL_CONTINUOUS_AT_COS];
            (((((--->) :(real->real)->real->(real)net->bool)
               (\(_4317467 :real).
                ((cos :real->real)
                 (((real_mul :real->real->real) (_4317467 :real)) (pi :real)))))
              ((cos :real->real)
               (((real_mul :real->real->real) (m :real)) (pi :real))))
             ((atreal :real->(real)net) (m :real))) [sufficient17] by MATCH_MP_TAC (ISPEC `cos` REALLIM_REAL_CONTINUOUS_FUNCTION), sufficient18;
            ((((/\) :bool->bool->bool)
              (((eventually :(A->bool)->(A)net->bool)
                (\(w :A).
                 ((((==>) :bool->bool->bool)
                   ((((=) :real->real->bool) ((g :A->real) (w :A))) (m :real)))
                  ((((=) :real->real->bool)
                    ((cos :real->real)
                     (((real_mul :real->real->real) (m :real)) (pi :real))))
                   ((cos :real->real)
                    (((real_mul :real->real->real) (m :real)) (pi :real)))))))
               (net :(A)net)))
             (((((--->) :(real->real)->real->(real)net->bool)
                (\(_4317467 :real).
                 ((cos :real->real)
                  (((real_mul :real->real->real) (_4317467 :real)) (pi :real)))))
               ((cos :real->real)
                (((real_mul :real->real->real) (m :real)) (pi :real))))
              ((atreal :real->(real)net) (m :real)))) [sufficient16] by REWRITE_TAC [EVENTUALLY_TRUE], sufficient17;
            ((\x. cos (g x * pi)) ---> cos (m * pi)) net [sufficient15] by FIRST_X_ASSUM
              ((o) MATCH_MP_TAC
                 (MATCH_MP
                    (REWRITE_RULE [o_DEF]
                       (ONCE_REWRITE_RULE [IMP_CONJ] REALLIM_COMPOSE_AT)))), part, part2, part3, hyp4, hyp5, sufficient16;
            ((\x. cos (g x * pi)) ---> cos (m * pi)) net /\
            ((\x. --f x rpow g x) ---> --l rpow m) net [sufficient14] by ASM_SIMP_TAC [REALLIM_RPOW_COMPOSE; REALLIM_NEG; REAL_NEG_GT0], part, part2, part3, hyp4, hyp5, sufficient15;
          qed by MATCH_MP_TAC REALLIM_MUL, sufficient14;
        end;
      qed by REWRITE_TAC [], sufficient13;
      ((\x. f x spow g x) ---> cos (m * pi) * --l rpow m) net [sufficient11] by MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY, sufficient12;
      ((\x. f x spow g x) --->
       (if l = &0
        then &0
        else if l < &0 then cos (m * pi) * --l rpow m else l rpow m))
      net [sufficient10] by ASM_REWRITE_TAC [], part, part2, part3, hyp4, hyp5, sufficient11;
    qed by GEN_REWRITE_TAC LAND_CONV [spow], part, part2, part3, hyp4, hyp5, sufficient10;
  end;
qed by FIRST_ASSUM
  ((o) (DISJ_CASES_THEN STRIP_ASSUME_TAC)
     (MATCH_MP
        (REAL_ARITH
           `~(x = &0) ==> &0 < x /\ ~(x < &0) \/ x < &0 /\ ~(&0 < x)`))), part, part2, part3, first, second;
|miz}));;

let RFACT_EQ_0 = Miz3_inline.prove
 (`!x. rfact x = &0 <=> integer x /\ x < &0`,
  ("@binding:WZ/wz.ml:243:4:RFACT_EQ_0:0", {miz|!x.
    (rfact x = (real_of_num 0)) =
    (integer x /\ real_lt x (real_of_num 0)) [1]
proof
  !x.
      (integer (real_add x (real_of_num 1)) /\
       real_le (real_add x (real_of_num 1)) (real_of_num 0)) =
      (integer x /\ real_lt x (real_of_num 0)) [2]
  proof
    let x be real;
    integer x
    ==> (integer (real_add x (real_of_num 1)) /\
    real_le (real_add x (real_of_num 1)) (real_of_num 0)) =
    (integer x /\ real_lt x (real_of_num 0)) [3]
    proof
      assume integer x [4];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [INTEGER_CLOSED; REAL_LT_INTEGERS]),4;
    ~integer x
    ==> (integer (real_add x (real_of_num 1)) /\
    real_le (real_add x (real_of_num 1)) (real_of_num 0)) =
    (integer x /\ real_lt x (real_of_num 0)) [5]
    proof
      assume ~integer x [6];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC
  [INTEGER_CLOSED; REAL_ARITH (parse_term "(x + a) - a:real = x")]),6;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "integer x")),3,5;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [rfact; GAMMA_EQ_0; GSYM NONPOSITIVE_INTEGER_ALT]),2;
|miz}));;

let REAL_CONTINUOUS_AT_RFACT = Miz3_inline.prove
 (`!x. ~(integer x /\ x <= -- &1) ==> rfact real_continuous atreal x`,
  ("@binding:WZ/wz.ml:250:4:REAL_CONTINUOUS_AT_RFACT:0", {miz|!x.
    ~(integer x /\ real_le x (real_neg (real_of_num 1)))
    ==> rfact real_continuous atreal x [1]
proof
  let x be real;
  assume ~(integer x /\ real_le x (real_neg (real_of_num 1))) [2];
  !n.
      ~(real_add (real_add x (real_of_num 1)) (real_of_num n) =
        (real_of_num 0)) [3]
  proof
    let n be num;
    real_add (real_add x (real_of_num 1)) (real_of_num n) = (real_of_num 0)
    ==> ~(integer x /\ real_le x (real_neg (real_of_num 1)))
    ==> F [4]
    proof
      assume real_add (real_add x (real_of_num 1)) (real_of_num n) =
             (real_of_num 0) [5];
      real_le (real_neg (real_add (real_of_num n) (real_of_num 1)))
      (real_neg (real_of_num 1)) [6]
        by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),5;
      ~(integer (real_neg (real_add (real_of_num n) (real_of_num 1))) /\
        real_le (real_neg (real_add (real_of_num n) (real_of_num 1)))
        (real_neg (real_of_num 1)))
      ==> F [7]
        by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [INTEGER_CLOSED]),5,6;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM
  ((o) SUBST1_TAC
     (MATCH_MP
        (REAL_ARITH (parse_term "(x + &1) + n = &0 ==> x = --(n + &1)"))))),5,7;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (fun th -> then_ (POP_ASSUM MP_TAC) (ASSUME_TAC th))),2,4;
  gamma real_continuous atreal (real_add x (real_of_num 1)) [8]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_GAMMA),2,3;
  (\x. real_add x (real_of_num 1)) real_continuous atreal x /\
  gamma real_continuous atreal ((\x. real_add x (real_of_num 1)) x) [9]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [REAL_CONTINUOUS_ADD; REAL_CONTINUOUS_CONST; REAL_CONTINUOUS_AT_ID])),2,8;
  gamma o (\x. real_add x (real_of_num 1)) real_continuous atreal x [10]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_COMPOSE),2,9;
  (\x. gamma (real_add x (real_of_num 1))) real_continuous atreal x [11]
    by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF]),2,10;
  (\x. rfact x) real_continuous atreal x [12]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [rfact]),2,11;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM ETA_AX]),2,12;
|miz}));;

let REAL_CONTINUOUS_AT_INV_RFACT = Miz3_inline.prove
 (`!x. (inv o rfact) real_continuous atreal x`,
  ("@binding:WZ/wz.ml:265:4:REAL_CONTINUOUS_AT_INV_RFACT:0", {miz|forall x. inv o rfact real_continuous atreal x
proof
  let x be real;
  (\x. x + &1) real_continuous atreal x /\
  inv o gamma real_continuous atreal ((\x. x + &1) x) [sufficient5] by SIMP_TAC
    [REAL_CONTINUOUS_ADD;
    REAL_CONTINUOUS_CONST;
    REAL_CONTINUOUS_AT_ID;
    REAL_CONTINUOUS_ATREAL_RECIP_GAMMA];
  (inv o gamma) o (\x. x + &1) real_continuous atreal x [sufficient4] by MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_COMPOSE, sufficient5;
  inv o gamma o (\x. x + &1) real_continuous atreal x [sufficient3] by REWRITE_TAC [o_ASSOC], sufficient4;
  inv o (\x. gamma (x + &1)) real_continuous atreal x [sufficient2] by GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [GSYM o_DEF], sufficient3;
  inv o (\x. rfact x) real_continuous atreal x [sufficient] by REWRITE_TAC [rfact], sufficient2;
qed by GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [GSYM ETA_AX], sufficient;
|miz}));;

let REAL_CONTINUOUS_RFACT_COMPOSE_WITHIN = Miz3_inline.prove
 (`!nn s z:real^N.
        nn real_continuous (at z within s) /\
        ~(integer(nn z) /\ nn z <= -- &1)
        ==> (\x. rfact(nn x)) real_continuous (at z within s)`,
  ("@binding:WZ/wz.ml:275:4:REAL_CONTINUOUS_RFACT_COMPOSE_WITHIN:0", {miz|!(nn:real^N->real) s z. (nn real_continuous at z within s /\ ~(integer (nn z) /\ nn z <= -- &1)
==> (\x. rfact (nn x)) real_continuous at z within s)
proof
  let nn be real^N->real;
  let s be real^N->bool;
  let z be real^N;
  assume nn real_continuous at z within s /\ ~(integer (nn z) /\ nn z <= -- &1) [hyp];
  rfact real_continuous atreal (nn z) [sufficient4] by ASM_SIMP_TAC [REAL_CONTINUOUS_AT_RFACT], hyp;
  rfact real_continuous atreal (nn z) within IMAGE nn s [sufficient3] by MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_WITHINREAL, sufficient4;
  nn real_continuous at z within s /\
  rfact real_continuous atreal (nn z) within IMAGE nn s [sufficient2] by ASM_REWRITE_TAC [], hyp, sufficient3;
  rfact o nn real_continuous at z within s [sufficient] by MATCH_MP_TAC REAL_CONTINUOUS_WITHIN_COMPOSE, sufficient2;
qed by REWRITE_TAC [GSYM o_DEF], sufficient;
|miz}));;

let REAL_CONTINUOUS_INV_RFACT_COMPOSE_WITHIN = Miz3_inline.prove
 (`!nn s z:real^N.
        nn real_continuous (at z within s)
        ==> (\x. inv(rfact(nn x))) real_continuous (at z within s)`,
  ("@binding:WZ/wz.ml:286:4:REAL_CONTINUOUS_INV_RFACT_COMPOSE_WITHIN:0", {miz|!(nn:real^N->real) s z. (nn real_continuous at z within s
==> (\x. inv (rfact (nn x))) real_continuous at z within s)
proof
  let nn be real^N->real;
  let s be real^N->bool;
  let z be real^N;
  assume nn real_continuous at z within s [hyp];
  inv o rfact real_continuous atreal (nn z) [sufficient4] by REWRITE_TAC [REAL_CONTINUOUS_AT_INV_RFACT];
  inv o rfact real_continuous atreal (nn z) within IMAGE nn s [sufficient3] by MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_WITHINREAL, sufficient4;
  nn real_continuous at z within s /\
  inv o rfact real_continuous atreal (nn z) within IMAGE nn s [sufficient2] by ASM_REWRITE_TAC [], hyp, sufficient3;
  (inv o rfact) o nn real_continuous at z within s [sufficient] by MATCH_MP_TAC REAL_CONTINUOUS_WITHIN_COMPOSE, sufficient2;
qed by REWRITE_TAC [GSYM o_DEF; o_ASSOC], sufficient;
|miz}));;

let REAL_CONTINUOUS_RBINOM_COMPOSE_WITHIN = Miz3_inline.prove
 (`!nn kk s a:real^N.
      nn real_continuous (at a within s) /\
      kk real_continuous (at a within s) /\
      ~(integer(nn a) /\ nn a <= -- &1)
      ==> (\x. rbinom (nn x,kk x)) real_continuous (at a within s)`,
  ("@binding:WZ/wz.ml:296:4:REAL_CONTINUOUS_RBINOM_COMPOSE_WITHIN:0", {miz|!(nn:real^N->real) kk s a. (nn real_continuous at a within s /\
kk real_continuous at a within s /\
~(integer (nn a) /\ nn a <= -- &1)
==> (\x. rbinom (nn x,kk x)) real_continuous at a within s)
proof
  let nn kk be real^N->real;
  let s be real^N->bool;
  let a be real^N;
  assume nn real_continuous at a within s /\
  kk real_continuous at a within s /\
  ~(integer (nn a) /\ nn a <= -- &1) [hyp];
  (\x. rfact (nn x)) real_continuous at a within s /\
  (\x. inv (rfact (kk x)) * inv (rfact (nn x - kk x))) real_continuous
  at a within s [sufficient2]
  proof
    thus (\x. rfact (nn x)) real_continuous at a within s by ASM_SIMP_TAC [REAL_CONTINUOUS_RFACT_COMPOSE_WITHIN], hyp;
    thus (\x. inv (rfact (kk x)) * inv (rfact (nn x - kk x))) real_continuous
    at a within s by ASM_SIMP_TAC
      [REAL_CONTINUOUS_INV_RFACT_COMPOSE_WITHIN;
      REAL_CONTINUOUS_MUL;
      REAL_CONTINUOUS_SUB], hyp;
  end;
  (\x. rfact (nn x) * inv (rfact (kk x)) * inv (rfact (nn x - kk x))) real_continuous
  at a within s [sufficient] by MATCH_MP_TAC REAL_CONTINUOUS_MUL, sufficient2;
qed by REWRITE_TAC [rbinom; real_div; REAL_INV_MUL], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Representation (using functions) of polynomials w.r.t. an N-indexed       *)
(* family of variables over the rational numbers.                            *)
(* ------------------------------------------------------------------------- *)

let ratpoly = new_definition
 `ratpoly p <=>
         (!m. rational(p m)) /\
         FINITE {m | ~(p m = &0)} /\
         (!m. ~(p m = &0) ==> FINITE {i:num | ~(m i = 0)})`;;

let COUNTABLE_RATPOLY = Miz3_inline.prove
 (`COUNTABLE ratpoly`,
  ("@binding:WZ/wz.ml:319:4:COUNTABLE_RATPOLY:0", {miz|COUNTABLE ratpoly [1]
proof
  !m1 m2.
      (FINITE :(num->bool)->bool) {i | ~(m1 i = 0)} /\
      (FINITE :(num->bool)->bool) {i | ~(m2 i = 0)} /\
      (\m. list_of_set (IMAGE (\i. i,m i) {i | ~(m i = 0)})) m1 =
      (\m. list_of_set (IMAGE (\i. i,m i) {i | ~(m i = 0)})) m2
      ==> m1 = m2 [2]
  proof
    let m1 m2 be num->num;
    list_of_set (IMAGE (\i. i,m1 i) {i | ~(m1 i = 0)}) =
    list_of_set (IMAGE (\i. i,m2 i) {i | ~(m2 i = 0)})
    ==> FINITE {i | ~(m2 i = 0)}
    ==> FINITE {i | ~(m1 i = 0)}
    ==> m1 = m2 [3]
    proof
      assume list_of_set (IMAGE (\i. i,m1 i) {i | ~(m1 i = 0)}) =
             list_of_set (IMAGE (\i. i,m2 i) {i | ~(m2 i = 0)}) [4];
      assume FINITE {i | ~(m2 i = 0)} [5];
      assume FINITE {i | ~(m1 i = 0)} [6];
      (!p1 p2.
           (?x. (p1 = x /\ p2 = m1 x) /\ ~(m1 x = 0)) =
           (?x. (p1 = x /\ p2 = m2 x) /\ ~(m2 x = 0)))
      ==> (!x. m1 x = m2 x) [7]
      proof
        assume !p1 p2.
                   (?x. (p1 = x /\ p2 = m1 x) /\ ~(m1 x = 0)) =
                   (?x. (p1 = x /\ p2 = m2 x) /\ ~(m2 x = 0)) [8];
        !i. m1 i = m2 i [9]
        proof
          let i be num;
          m2 i = 0 ==> m1 i = m2 i [10]
          proof
            assume m2 i = 0 [11];
            (!p2. ~(p2 = m1 i /\ ~(m1 i = 0))) ==> m1 i = 0 [12]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),6,5,11;
            (!p2.
                 (?x. (i = x /\ p2 = m1 x) /\ ~(m1 x = 0)) =
                 (?x. (i = x /\ p2 = m2 x) /\ ~(m2 x = 0)))
            ==> m1 i = m2 i [13]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM CONJ_ASSOC; UNWIND_THM1]),6,5,11,12;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "i:num")))),6,5,8,11,13;
          ~(m2 i = 0) ==> m1 i = m2 i [14]
          proof
            assume ~(m2 i = 0) [15];
            (!p2. (p2 = m1 i /\ ~(m1 i = 0)) = p2 = m2 i)
            ==> m1 i = m2 i [16]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),6,5,15;
            (!p2.
                 (?x. (i = x /\ p2 = m1 x) /\ ~(m1 x = 0)) =
                 (?x. (i = x /\ p2 = m2 x) /\ ~(m2 x = 0)))
            ==> m1 i = m2 i [17]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM CONJ_ASSOC; UNWIND_THM1]),6,5,15,16;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "i:num")))),6,5,8,15,17;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "m2(i:num) = 0")),6,5,8,10,14;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "i:num")),6,5,8,9;
      IMAGE (\i. i,m1 i) {i | ~(m1 i = 0)} =
      IMAGE (\i. i,m2 i) {i | ~(m2 i = 0)}
      ==> (!x. m1 x = m2 x) [18] by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [EXTENSION;
  IN_IMAGE;
  EXISTS_PAIR_THM;
  PAIR_EQ;
  FORALL_PAIR_THM;
  IN_ELIM_THM]),6,5,7;
      IMAGE (\i. i,m1 i) {i | ~(m1 i = 0)} =
      IMAGE (\i. i,m2 i) {i | ~(m2 i = 0)}
      ==> m1 = m2 [19]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [FUN_EQ_THM]),6,5,18;
      set_of_list (list_of_set (IMAGE (\i. i,m1 i) {i | ~(m1 i = 0)})) =
      set_of_list (list_of_set (IMAGE (\i. i,m2 i) {i | ~(m2 i = 0)}))
      ==> m1 = m2 [20]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [SET_OF_LIST_OF_SET; FINITE_IMAGE]),6,5,19;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (AP_TERM (parse_term "set_of_list:(num#num)list->num#num->bool")))),6,5,4,20;
    FINITE {i | ~(m1 i = 0)} /\
    FINITE {i | ~(m2 i = 0)} /\
    list_of_set (IMAGE (\i. i,m1 i) {i | ~(m1 i = 0)}) =
    list_of_set (IMAGE (\i. i,m2 i) {i | ~(m2 i = 0)})
    ==> m1 = m2 [21] by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  qed
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [])),21;
  !x y.
      (FINITE :(num->bool)->bool) {i | ~(x i = 0)} /\
      (FINITE :(num->bool)->bool) {i | ~(y i = 0)} /\
      (\m. list_of_set (IMAGE (\i. i,m i) {i | ~(m i = 0)})) x =
      (\m. list_of_set (IMAGE (\i. i,m i) {i | ~(m i = 0)})) y
      ==> x = y [22]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "m1:num->num"; parse_term "m2:num->num"])),2;
  ?(f :(num->num)->(num#num)list).
      !x y.
          FINITE {i | ~(x i = 0)} /\
          FINITE {i | ~(y i = 0)} /\
          (f :(num->num)->(num#num)list) x =
          (f :(num->num)->(num#num)list) y
          ==> x = y [23]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC
  (parse_term "\\m. list_of_set (IMAGE (\\i:num. (i,m i)) {i | ~(m i = 0)})")),22;
  {m | (FINITE :(num->bool)->bool) {i | ~(m i = 0)}} <=_c
  (:(num#num)list) [24]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [le_c; IN_ELIM_THM; IN_UNIV]),23;
  (:num) *_c (:num) =_c (:num) [25] from REWRITE_TAC [CARD_SQUARE_NUM];
  (:(num#num)list) =_c (:num) *_c (:num)
  ==> (:(num#num)list) =_c (:num) [26]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (ONCE_REWRITE_RULE [IMP_CONJ_ALT] CARD_EQ_TRANS)),25;
  (~((:num) = {} \/ (:num) = {} \/ FINITE (:num))
   ==> (:(num#num)list) =_c (:num) *_c (:num))
  ==> (:(num#num)list) =_c (:num) [27]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [UNIV_NOT_EMPTY; GSYM INFINITE; num_INFINITE]),26;
  (INFINITE (:num#num) ==> (:(num#num)list) =_c (:num#num))
  ==> (:(num#num)list) =_c (:num) [28]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM MUL_C_UNIV; INFINITE; CARD_MUL_FINITE_EQ]),27;
  (:(num#num)list) =_c (:num) [29] by MIZ3_HOL_BRANCHES [] 1 (W
  ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) lhand rand) CARD_EQ_LIST)) lhand)
     snd)),28;
  (:(num#num)list) <=_c (:num) [30]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC CARD_EQ_IMP_LE),29;
  {m | (FINITE :(num->bool)->bool) {i | ~(m i = 0)}} <=_c
  (:(num#num)list) /\
  (:(num#num)list) <=_c (:num) [31]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),24,30;
  {m | (FINITE :(num->bool)->bool) {i | ~(m i = 0)}} <=_c (:num) [32]
    by MIZ3_HOL_BRANCHES [] 1 (TRANS_TAC CARD_LE_TRANS (parse_term "(:(num#num)list)")),31;
  !j. ?y. FINITE {i | ~(y i = 0)} /\ (\m. m 0) y = j [33]
  proof
    let j be num;
    FINITE {i | i IN {0} /\ ~(j = 0)} [34]
      from SIMP_TAC [FINITE_RESTRICT; FINITE_SING];
    FINITE {i | i = 0 /\ ~(j = 0)} [35]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [SET_RULE (parse_term "{x | x = a /\\ P x} = {x | x IN {a} /\\ P x}")]),34;
    FINITE {i | ~((\i. if i = 0 then j else 0) i = 0)} /\
    (\m. m 0) (\i. if i = 0 then j else 0) = j [36]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [MESON []
     (parse_term "~((if x = a then c else z) = z) <=> x = a /\\ ~(c = z)")])),35;
  qed
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "\\i. if i = 0 then j else 0"))),36;
  !x. ?y. FINITE {i | ~(y i = 0)} /\ (\m. m 0) y = x [37]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "j:num"))),33;
  ?(g :(num->num)->num).
      !x. ?y. FINITE {i | ~(y i = 0)} /\ (g :(num->num)->num) y = x [38]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "\\m:num->num. m 0")),37;
  (:num) <=_c {m | (FINITE :(num->bool)->bool) {i | ~(m i = 0)}} [39]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LE_C; IN_UNIV; IN_ELIM_THM]),38;
  {m | (FINITE :(num->bool)->bool) {i | ~(m i = 0)}} <=_c (:num) /\
  (:num) <=_c {m | (FINITE :(num->bool)->bool) {i | ~(m i = 0)}} [40]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),32,39;
  {m | (FINITE :(num->bool)->bool) {i | ~(m i = 0)}} =_c (:num) [41]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM CARD_LE_ANTISYM]),40;
  {m | (FINITE :(num->bool)->bool) {i | ~(m i = 0)}} =_c (:num) /\
  rational =_c (:num) [42]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CARD_EQ_RATIONAL]),41;
  {m | (FINITE :(num->bool)->bool) {i | ~(m i = 0)}} *_c rational =_c
  (:num) *_c (:num) [43]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC CARD_MUL_CONG),42;
  {m | FINITE {(i :num) | ~(m (i :num) = 0)}} *_c rational =_c
  (:num) *_c (:num) /\
  (:num) *_c (:num) =_c (:num) [44]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CARD_SQUARE_NUM]),43;
  {m | (FINITE :(num->bool)->bool) {i | ~(m i = 0)}} *_c rational =_c
  (:num) [45]
    by MIZ3_HOL_BRANCHES [] 1 (TRANS_TAC CARD_EQ_TRANS (parse_term "(:num) *_c (:num)")),44;
  {m | (FINITE :(num->bool)->bool) {i | ~(m i = 0)}} CROSS rational =_c
  (:num) [46]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CROSS; GSYM mul_c]),45;
  {m | FINITE {(i :num) | ~(m (i :num) = 0)}} CROSS rational =_c (:num)
  ==> (INFINITE
       ({m | FINITE {(i :num) | ~(m (i :num) = 0)}} CROSS rational)
       ==> {l | !x.
                    MEM x l
                    ==> x IN
                        {m | FINITE {(i :num) | ~(m (i :num) = 0)}} CROSS
                        rational} =_c
           {m | FINITE {(i :num) | ~(m (i :num) = 0)}} CROSS rational)
  ==> (\x.
           (!m. rational (x m)) /\
           FINITE {m | ~(x m = (real_of_num 0))} /\
           (!m.
                ~(x m = (real_of_num 0))
                ==> FINITE {(i :num) | ~(m (i :num) = 0)})) <=_c
      (:num) [47]
  proof
    assume {m | (FINITE :(num->bool)->bool) {i | ~(m i = 0)}} CROSS
           rational =_c
           (:num) [48];
    !x.
    (!m. rational (x m)) /\
    FINITE {m | ~(x m = (real_of_num 0))} /\
    (!m. ~(x m = (real_of_num 0)) ==> FINITE {(i :num) | ~(m (i :num) = 0)})
    ==> (!x'.
       ~(x x' = (real_of_num 0))
       ==> FINITE {(i :num) | ~(x' (i :num) = 0)} /\ x x' IN rational) [49]
      from SIMP_TAC [IN];
    !p q.
    ((!m. rational (p m)) /\
    FINITE {m | ~(p m = (real_of_num 0))} /\
    (!m. ~(p m = (real_of_num 0)) ==> FINITE {(i :num) | ~(m (i :num) = 0)})) /\
    ((!m. rational (q m)) /\
    FINITE {m | ~(q m = (real_of_num 0))} /\
    (!m. ~(q m = (real_of_num 0)) ==> FINITE {(i :num) | ~(m (i :num) = 0)})) /\
    list_of_set (IMAGE (\m. m,p m) {m | ~(p m = (real_of_num 0))}) =
    list_of_set (IMAGE (\m. m,q m) {m | ~(q m = (real_of_num 0))})
    ==> p = q [50]
    proof
      let p q be (num->num)->real;
      list_of_set (IMAGE (\m. m,p m) {m | ~(p m = (real_of_num 0))}) =
      list_of_set (IMAGE (\m. m,q m) {m | ~(q m = (real_of_num 0))})
      ==> (!m. ~(q m = (real_of_num 0)) ==> FINITE {i | ~(m i = 0)})
      ==> FINITE {m | ~(q m = (real_of_num 0))}
      ==> (!m. rational (q m))
      ==> (!m. ~(p m = (real_of_num 0)) ==> FINITE {i | ~(m i = 0)})
      ==> FINITE {m | ~(p m = (real_of_num 0))}
      ==> (!m. rational (p m))
      ==> p = q [51]
      proof
        assume list_of_set
               (IMAGE (\m. m,p m) {m | ~(p m = (real_of_num 0))}) =
               list_of_set
               (IMAGE (\m. m,q m) {m | ~(q m = (real_of_num 0))}) [52];
        assume !m. ~(q m = (real_of_num 0)) ==> FINITE {i | ~(m i = 0)} [53];
        assume FINITE {m | ~(q m = (real_of_num 0))} [54];
        assume !m. rational (q m) [55];
        assume !m. ~(p m = (real_of_num 0)) ==> FINITE {i | ~(m i = 0)} [56];
        assume FINITE {m | ~(p m = (real_of_num 0))} [57];
        assume !m. rational (p m) [58];
        (!p1 p2.
             (?x. (p1 = x /\ p2 = p x) /\ ~(p x = (real_of_num 0))) =
             (?x. (p1 = x /\ p2 = q x) /\ ~(q x = (real_of_num 0))))
        ==> (!x. p x = q x) [59]
        proof
          assume !p1 p2.
                     (?x.
                          (p1 = x /\ p2 = p x) /\
                          ~(p x = (real_of_num 0))) =
                     (?x.
                          (p1 = x /\ p2 = q x) /\
                          ~(q x = (real_of_num 0))) [60];
          !f. p f = q f [61]
          proof
            let f be num->num;
            p f = (real_of_num 0) ==> p f = q f [62]
            proof
              assume p f = (real_of_num 0) [63];
              (!p2. ~(p2 = q f /\ ~(q f = (real_of_num 0))))
              ==> (real_of_num 0) = q f [64]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),58,57,56,55,54,53,63;
              (!p2.
                   (?x.
                        (f = x /\ p2 = p x) /\ ~(p x = (real_of_num 0))) =
                   (?x.
                        (f = x /\ p2 = q x) /\ ~(q x = (real_of_num 0))))
              ==> p f = q f [65]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM CONJ_ASSOC; UNWIND_THM1]),58,57,56,55,54,53,63,64;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "f:num->num")))),58,57,56,55,54,53,60,63,65;
            ~(p f = (real_of_num 0)) ==> p f = q f [66]
            proof
              assume ~(p f = (real_of_num 0)) [67];
              (!p2.
                   (p2 = p f) = (p2 = q f /\ ~(q f = (real_of_num 0))))
              ==> p f = q f [68]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),58,57,56,55,54,53,67;
              (!p2.
                   (?x.
                        (f = x /\ p2 = p x) /\ ~(p x = (real_of_num 0))) =
                   (?x.
                        (f = x /\ p2 = q x) /\ ~(q x = (real_of_num 0))))
              ==> p f = q f [69]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM CONJ_ASSOC; UNWIND_THM1]),58,57,56,55,54,53,67,68;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "f:num->num")))),58,57,56,55,54,53,60,67,69;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "p(f:num->num) = &0")),58,57,56,55,54,53,60,62,66;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "f:num->num")),58,57,56,55,54,53,60,61;
        IMAGE (\m. m,p m) {m | ~(p m = (real_of_num 0))} =
        IMAGE (\m. m,q m) {m | ~(q m = (real_of_num 0))}
        ==> (!x. p x = q x) [70] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [EXTENSION;
  IN_IMAGE;
  EXISTS_PAIR_THM;
  PAIR_EQ;
  FORALL_PAIR_THM;
  IN_ELIM_THM]),58,57,56,55,54,53,59;
        IMAGE (\m. m,p m) {m | ~(p m = (real_of_num 0))} =
        IMAGE (\m. m,q m) {m | ~(q m = (real_of_num 0))}
        ==> p = q [71]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [FUN_EQ_THM]),58,57,56,55,54,53,70;
        set_of_list
        (list_of_set
        (IMAGE (\m. m,p m) {m | ~(p m = (real_of_num 0))})) =
        set_of_list
        (list_of_set
        (IMAGE (\m. m,q m) {m | ~(q m = (real_of_num 0))}))
        ==> p = q [72]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [SET_OF_LIST_OF_SET; FINITE_IMAGE]),58,57,56,55,54,53,71;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (AP_TERM
        (parse_term
           "set_of_list:((num->num)#real)list->(num->num)#real->bool")))),58,57,56,55,54,53,52,72;
    qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),51;
    !x y.
    ((!m. rational (x m)) /\
    FINITE {m | ~(x m = (real_of_num 0))} /\
    (!m. ~(x m = (real_of_num 0)) ==> FINITE {(i :num) | ~(m (i :num) = 0)})) /\
    ((!m. rational (y m)) /\
    FINITE {m | ~(y m = (real_of_num 0))} /\
    (!m. ~(y m = (real_of_num 0)) ==> FINITE {(i :num) | ~(m (i :num) = 0)})) /\
    list_of_set (IMAGE (\m. m,x m) {m | ~(x m = (real_of_num 0))}) =
    list_of_set (IMAGE (\m. m,y m) {m | ~(y m = (real_of_num 0))})
    ==> x = y [73] by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "p:(num->num)->real"; parse_term "q:(num->num)->real"]),50;
    (!x.
    (!m. rational (x m)) /\
    FINITE {m | ~(x m = (real_of_num 0))} /\
    (!m. ~(x m = (real_of_num 0)) ==> FINITE {(i :num) | ~(m (i :num) = 0)})
    ==> (!x'.
        ~(x x' = (real_of_num 0))
        ==> FINITE {(i :num) | ~(x' (i :num) = 0)} /\ x x' IN rational)) /\
    (!x y.
    ((!m. rational (x m)) /\
    FINITE {m | ~(x m = (real_of_num 0))} /\
    (!m.
     ~(x m = (real_of_num 0)) ==> FINITE {(i :num) | ~(m (i :num) = 0)})) /\
    ((!m. rational (y m)) /\
    FINITE {m | ~(y m = (real_of_num 0))} /\
    (!m.
     ~(y m = (real_of_num 0)) ==> FINITE {(i :num) | ~(m (i :num) = 0)})) /\
    list_of_set (IMAGE (\m. m,x m) {m | ~(x m = (real_of_num 0))}) =
    list_of_set (IMAGE (\m. m,y m) {m | ~(y m = (real_of_num 0))})
    ==> x = y) [74] by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),49,73;
    (!x.
    (!m. rational (x m)) /\
    FINITE {m | ~(x m = (real_of_num 0))} /\
    (!m. ~(x m = (real_of_num 0)) ==> FINITE {(i :num) | ~(m (i :num) = 0)})
    ==> (!x'.
        x' IN IMAGE (\m. m,x m) {m | ~(x m = (real_of_num 0))}
        ==> x' IN
            {m | FINITE {(i :num) | ~(m (i :num) = 0)}} CROSS rational)) /\
    (!x y.
    ((!m. rational (x m)) /\
    FINITE {m | ~(x m = (real_of_num 0))} /\
    (!m.
     ~(x m = (real_of_num 0)) ==> FINITE {(i :num) | ~(m (i :num) = 0)})) /\
    ((!m. rational (y m)) /\
    FINITE {m | ~(y m = (real_of_num 0))} /\
    (!m.
     ~(y m = (real_of_num 0)) ==> FINITE {(i :num) | ~(m (i :num) = 0)})) /\
    list_of_set (IMAGE (\m. m,x m) {m | ~(x m = (real_of_num 0))}) =
    list_of_set (IMAGE (\m. m,y m) {m | ~(y m = (real_of_num 0))})
    ==> x = y) [75]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_IN_IMAGE; IN_CROSS; IN_ELIM_THM]),74;
    (!x.
    (!m. rational (x m)) /\
    FINITE {m | ~(x m = (real_of_num 0))} /\
    (!m. ~(x m = (real_of_num 0)) ==> FINITE {(i :num) | ~(m (i :num) = 0)})
    ==> (!x'.
        MEM x'
        ((\p.
              list_of_set
              (IMAGE (\m. m,p m) {m | ~(p m = (real_of_num 0))}))
        x)
        ==> x' IN
            {m | FINITE {(i :num) | ~(m (i :num) = 0)}} CROSS rational)) /\
    (!x y.
    ((!m. rational (x m)) /\
    FINITE {m | ~(x m = (real_of_num 0))} /\
    (!m.
     ~(x m = (real_of_num 0)) ==> FINITE {(i :num) | ~(m (i :num) = 0)})) /\
    ((!m. rational (y m)) /\
    FINITE {m | ~(y m = (real_of_num 0))} /\
    (!m.
     ~(y m = (real_of_num 0)) ==> FINITE {(i :num) | ~(m (i :num) = 0)})) /\
    (\p. list_of_set (IMAGE (\m. m,p m) {m | ~(p m = (real_of_num 0))})) x =
    (\p. list_of_set (IMAGE (\m. m,p m) {m | ~(p m = (real_of_num 0))})) y
    ==> x = y) [76]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [MEM_LIST_OF_SET; FINITE_IMAGE])),75;
    ?f.
    (!x.
    (!m. rational (x m)) /\
    FINITE {m | ~(x m = (real_of_num 0))} /\
    (!m.
        ~(x m = (real_of_num 0))
        ==> FINITE {(i :num) | ~(m (i :num) = 0)})
    ==> (!x'.
            MEM x' (f x)
            ==> x' IN
                {m | FINITE {(i :num) | ~(m (i :num) = 0)}} CROSS
                rational)) /\
    (!x y.
    ((!m. rational (x m)) /\
    FINITE {m | ~(x m = (real_of_num 0))} /\
    (!m.
         ~(x m = (real_of_num 0))
         ==> FINITE {(i :num) | ~(m (i :num) = 0)})) /\
    ((!m. rational (y m)) /\
    FINITE {m | ~(y m = (real_of_num 0))} /\
    (!m.
         ~(y m = (real_of_num 0))
         ==> FINITE {(i :num) | ~(m (i :num) = 0)})) /\
    f x = f y
    ==> x = y) [77]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC
  (parse_term
     "\\p. list_of_set (IMAGE (\\m. (m,p m)) {m:num->num | ~(p m = &0)})")),76;
    (\x.
    (!m. rational (x m)) /\
    FINITE {m | ~(x m = (real_of_num 0))} /\
    (!m. ~(x m = (real_of_num 0)) ==> FINITE {(i :num) | ~(m (i :num) = 0)})) <=_c
    {l | !x.
    MEM x l
    ==> x IN {m | FINITE {(i :num) | ~(m (i :num) = 0)}} CROSS rational} [78]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [le_c; IN_ELIM_THM]),77;
    {l | !x.
    MEM x l
    ==> x IN {m | FINITE {(i :num) | ~(m (i :num) = 0)}} CROSS rational} <=_c
    (:num)
    ==> (\x.
    (!m. rational (x m)) /\
    FINITE {m | ~(x m = (real_of_num 0))} /\
    (!m.
        ~(x m = (real_of_num 0))
        ==> FINITE {(i :num) | ~(m (i :num) = 0)})) <=_c
    (:num) [79]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ] CARD_LE_TRANS)),78;
    {l | !x.
    MEM x l
    ==> x IN {m | FINITE {(i :num) | ~(m (i :num) = 0)}} CROSS rational} =_c
    (:num)
    ==> (\x.
    (!m. rational (x m)) /\
    FINITE {m | ~(x m = (real_of_num 0))} /\
    (!m.
        ~(x m = (real_of_num 0))
        ==> FINITE {(i :num) | ~(m (i :num) = 0)})) <=_c
    (:num) [80]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP CARD_EQ_IMP_LE))),79;
    {l | !x.
    MEM x l
    ==> x IN {m | FINITE {(i :num) | ~(m (i :num) = 0)}} CROSS rational} =_c
    {m | FINITE {(i :num) | ~(m (i :num) = 0)}} CROSS rational /\
    {m | FINITE {(i :num) | ~(m (i :num) = 0)}} CROSS rational =_c (:num)
    ==> (\x.
    (!m. rational (x m)) /\
    FINITE {m | ~(x m = (real_of_num 0))} /\
    (!m.
        ~(x m = (real_of_num 0))
        ==> FINITE {(i :num) | ~(m (i :num) = 0)})) <=_c
    (:num) [81]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP CARD_EQ_TRANS))),80;
    {m | FINITE {(i :num) | ~(m (i :num) = 0)}} CROSS rational =_c (:num)
    ==> {l | !x.
       MEM x l
       ==> x IN
           {m | FINITE {(i :num) | ~(m (i :num) = 0)}} CROSS rational} =_c
    {m | FINITE {(i :num) | ~(m (i :num) = 0)}} CROSS rational
    ==> (\x.
    (!m. rational (x m)) /\
    FINITE {m | ~(x m = (real_of_num 0))} /\
    (!m.
        ~(x m = (real_of_num 0))
        ==> FINITE {(i :num) | ~(m (i :num) = 0)})) <=_c
    (:num) [82]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM IMP_CONJ_ALT]),81;
    {l | !x.
    MEM x l
    ==> x IN {m | FINITE {(i :num) | ~(m (i :num) = 0)}} CROSS rational} =_c
    {m | FINITE {(i :num) | ~(m (i :num) = 0)}} CROSS rational
    ==> (\x.
    (!m. rational (x m)) /\
    FINITE {m | ~(x m = (real_of_num 0))} /\
    (!m.
        ~(x m = (real_of_num 0))
        ==> FINITE {(i :num) | ~(m (i :num) = 0)})) <=_c
    (:num) [83] by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),48,82;
    INFINITE ({m | FINITE {(i :num) | ~(m (i :num) = 0)}} CROSS rational)
    ==> {l | !x.
       MEM x l
       ==> x IN
           {m | FINITE {(i :num) | ~(m (i :num) = 0)}} CROSS rational} =_c
    {m | FINITE {(i :num) | ~(m (i :num) = 0)}} CROSS rational
    ==> (\x.
    (!m. rational (x m)) /\
    FINITE {m | ~(x m = (real_of_num 0))} /\
    (!m.
        ~(x m = (real_of_num 0))
        ==> FINITE {(i :num) | ~(m (i :num) = 0)})) <=_c
    (:num) [84]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (K ALL_TAC)),48,83;
    INFINITE ({m | FINITE {(i :num) | ~(m (i :num) = 0)}} CROSS rational) =
    INFINITE (:num)
    ==> (INFINITE ({m | FINITE {(i :num) | ~(m (i :num) = 0)}} CROSS rational)
    ==> {l | !x.
            MEM x l
            ==> x IN
                {m | FINITE {(i :num) | ~(m (i :num) = 0)}} CROSS
                rational} =_c
    {m | FINITE {(i :num) | ~(m (i :num) = 0)}} CROSS rational)
    ==> (\x.
    (!m. rational (x m)) /\
    FINITE {m | ~(x m = (real_of_num 0))} /\
    (!m.
        ~(x m = (real_of_num 0))
        ==> FINITE {(i :num) | ~(m (i :num) = 0)})) <=_c
    (:num) [85]
      by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [num_INFINITE]),48,84;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP CARD_INFINITE_CONG))),48,85;
  (INFINITE
   ({m | FINITE {(i :num) | ~(m (i :num) = 0)}} CROSS rational)
   ==> {l | !x.
                MEM x l
                ==> x IN
                    {m | FINITE {(i :num) | ~(m (i :num) = 0)}} CROSS
                    rational} =_c
       {m | FINITE {(i :num) | ~(m (i :num) = 0)}} CROSS rational)
  ==> (\x.
           (!m. rational (x m)) /\
           FINITE {m | ~(x m = (real_of_num 0))} /\
           (!m.
                ~(x m = (real_of_num 0))
                ==> FINITE {(i :num) | ~(m (i :num) = 0)})) <=_c
      (:num) [86] by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN
  (parse_term "{m | FINITE {i:num | ~(m i = 0)}} CROSS rational =_c (:num)")
  ASSUME_TAC),46,47;
  (\x.
       (!m. rational (x m)) /\
       FINITE {m | ~(x m = (real_of_num 0))} /\
       (!m.
            ~(x m = (real_of_num 0))
            ==> FINITE {(i :num) | ~(m (i :num) = 0)})) <=_c
  (:num) [87] by MIZ3_HOL_BRANCHES [] 1 (MP_TAC
  (ISPEC (parse_term "{m | FINITE {i:num | ~(m i = 0)}} CROSS rational")
     CARD_EQ_LIST_GEN)),86;
  COUNTABLE
  (\x.
       (!m. rational (x m)) /\
       FINITE {m | ~(x m = (real_of_num 0))} /\
       (!m.
            ~(x m = (real_of_num 0))
            ==> FINITE {(i :num) | ~(m (i :num) = 0)})) [88]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [COUNTABLE; ge_c]),87;
  COUNTABLE (\x. ratpoly x) [89]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ratpoly]),88;
qed
  by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX]),89;
|miz}));;

let poly_eval = new_definition
 `poly_eval p x =
    sum (:num->num) (\m. p m * product (:num) (\i. x i pow m i))`;;

let POLY_EVAL_RATPOLY = Miz3_inline.prove
 (`!p x. ratpoly p
         ==> poly_eval p x =
             sum {m | ~(p m = &0)}
                 (\m. p m * product {i | ~(m i = 0)} (\i. x i pow m i))`,
  ("@binding:WZ/wz.ml:384:4:POLY_EVAL_RATPOLY:0", {miz|forall p x.
    ratpoly p
    ==> poly_eval p x =
        sum {m | ~(p m = &0)}
        (\m. p m * product {i | ~(m i = 0)} (\i. x i pow m i))
proof
  forall p x.
      (forall m. rational (p m)) /\
      FINITE {m | ~(p m = &0)} /\
      (forall m. ~(p m = &0) ==> FINITE {i | ~(m i = 0)})
      ==> poly_eval p x =
          sum {m | ~(p m = &0)}
          (\m. p m * product {i | ~(m i = 0)} (\i. x i pow m i)) [sufficient]
  proof
    let p be (num->num)->real;
    let x be num->real;
    assume (forall m. rational (p m)) /\
    FINITE {m | ~(p m = &0)} /\
    (forall m. ~(p m = &0) ==> FINITE {i | ~(m i = 0)}) [hyp];
    now [sufficient5]
      let m be num->num;
      thus ~(p m = &0)
      ==> p m * product (:num) (\i. x i pow m i) =
          p m * product {i | ~(m i = 0)} (\i. x i pow m i)
      proof
        assume ~(p m = &0) [hyp2];
        {i | ~(m i = 0)} SUBSET (:num) /\
        (forall x'.
             x' IN (:num) /\ ~(x' IN {i | ~(m i = 0)})
             ==> (\i. x i pow m i) x' = &1) [sufficient7] by SIMP_TAC [IN_ELIM_THM; SUBSET_UNIV; real_pow];
        product (:num) (\i. x i pow m i) =
        product {i | ~(m i = 0)} (\i. x i pow m i) [sufficient6] by MATCH_MP_TAC PRODUCT_SUPERSET, sufficient7;
      qed by AP_TERM_TAC, sufficient6;
    end;
    forall x'.
        ~(p x' = &0)
        ==> p x' * product (:num) (\i. x i pow x' i) =
            p x' * product {i | ~(x' i = 0)} (\i. x i pow x' i) [sufficient4] by X_GEN_TAC `m:num->num`, hyp, sufficient5;
    FINITE {m | ~(p m = &0)} /\
    {m | ~(p m = &0)} SUBSET (:num->num) /\
    (forall x'.
         x' IN {m | ~(p m = &0)}
         ==> (\m. p m * product (:num) (\i. x i pow m i)) x' =
             (\m. p m * product {i | ~(m i = 0)} (\i. x i pow m i)) x') /\
    (forall x'.
         x' IN (:num->num) /\ ~(x' IN {m | ~(p m = &0)})
         ==> (\m. p m * product (:num) (\i. x i pow m i)) x' = &0) [sufficient3] by ASM_SIMP_TAC [SUBSET_UNIV; IN_ELIM_THM; REAL_MUL_LZERO], hyp, sufficient4;
    sum (:num->num) (\m. p m * product (:num) (\i. x i pow m i)) =
    sum {m | ~(p m = &0)}
    (\m. p m * product {i | ~(m i = 0)} (\i. x i pow m i)) [sufficient2] by MATCH_MP_TAC SUM_EQ_SUPERSET, sufficient3;
  qed by REWRITE_TAC [poly_eval], sufficient2;
qed by REWRITE_TAC [ratpoly], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence polynomial functions of two real variables over the rationals       *)
(* plus a finite set of parameters.                                          *)
(* ------------------------------------------------------------------------- *)

let ratpolyfun = new_definition
 `ratpolyfun s f <=>
    ?p. ratpoly p /\
        f = \(x,y). poly_eval p (\i. EL i (CONS x (CONS y (list_of_set s))))`;;

let COUNTABLE_RATPOLYFUN = Miz3_inline.prove
 (`!s. COUNTABLE(ratpolyfun s)`,
  ("@binding:WZ/wz.ml:406:4:COUNTABLE_RATPOLYFUN:0", {miz|forall s. COUNTABLE (ratpolyfun s)
proof
  let s be real->bool;
  forall x.
      ratpolyfun s x
      ==> (exists x'.
               x =
               (\(x,y).
                    poly_eval x'
                    (\i. EL i (CONS x (CONS y (list_of_set s))))) /\
               ratpoly x') [sufficient4] by (REWRITE_TAC [ratpolyfun] THEN MESON_TAC []);
  forall x.
      x IN ratpolyfun s
      ==> (exists x'.
               x =
               (\(x,y).
                    poly_eval x'
                    (\i. EL i (CONS x (CONS y (list_of_set s))))) /\
               x' IN ratpoly) [sufficient3] by REWRITE_TAC [IN], sufficient4;
  ratpolyfun s SUBSET
  IMAGE
  (\p (x,y). poly_eval p (\i. EL i (CONS x (CONS y (list_of_set s)))))
  ratpoly [sufficient2] by REWRITE_TAC [SUBSET; IN_IMAGE], sufficient3;
  COUNTABLE
  (IMAGE
   (\p (x,y). poly_eval p (\i. EL i (CONS x (CONS y (list_of_set s)))))
  ratpoly)
  ==> COUNTABLE (ratpolyfun s) [sufficient] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] COUNTABLE_SUBSET), sufficient2;
qed by MP_TAC
  (ISPEC
     `\p (x,y). poly_eval p (\i. EL i (CONS x (CONS y (list_of_set s))))`
     (MATCH_MP COUNTABLE_IMAGE COUNTABLE_RATPOLY)), sufficient;
|miz}));;

let RATPOLYFUN_CONST = Miz3_inline.prove
 (`!s c. rational c ==> ratpolyfun s (\(x,y). c)`,
  ("@binding:WZ/wz.ml:415:4:RATPOLYFUN_CONST:0", {miz|!s c. rational c ==> ratpolyfun s (\(x,y). c) [1]
proof
  let s be real->bool;
  let c be real;
  assume rational c [2];
  !m. rational (if m = (\(i :num). 0) then c else (real_of_num 0)) [3]
  proof
    let m be num->num;
    m = (\i. 0) ==> rational c [4]
    proof
      assume m = (\i. 0) [5];
    qed by ACCEPT_TAC,2;
    ~(m = (\i. 0)) ==> rational (real_of_num 0) [6]
    proof
      assume ~(m = (\i. 0)) [7];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [RATIONAL_CLOSED]),2,7;
  qed by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),2,4,6;
  !x.
      ~((if x = (\(i :num). 0) then c else (real_of_num 0)) =
        (real_of_num 0))
      ==> x = (\(i :num). 0) [8]
  proof
    let x be num->num;
    x = (\i. 0) ==> ~(c = (real_of_num 0)) ==> T [9]
    proof
      assume x = (\i. 0) [10];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),2,10;
    ~(x = (\i. 0)) ==> ~((real_of_num 0) = (real_of_num 0)) ==> F [11]
    proof
      assume ~(x = (\i. 0)) [12];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),2,12;
  qed by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),2,9,11;
  FINITE {(\(i :num). 0)} /\
  {m | ~((if m = (\(i :num). 0) then c else (real_of_num 0)) =
         (real_of_num 0))} SUBSET
  {(\(i :num). 0)} [13]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING]),2,8;
  ?t.
      (FINITE :((num->num)->bool)->bool) t /\
      {m | ~((if m = (\i. 0) then c else (real_of_num 0)) =
             (real_of_num 0))} SUBSET
      t [14]
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "{(\\i:num. 0)}")),2,13;
  (FINITE :((num->num)->bool)->bool)
  {m | ~((if m = (\i. 0) then c else (real_of_num 0)) =
         (real_of_num 0))} [15]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC FINITE_SUBSET),2,14;
  !m.
      ~((if m = (\i. 0) then c else (real_of_num 0)) = (real_of_num 0))
      ==> (FINITE :(num->bool)->bool) {i | ~(m i = 0)} [16]
  proof
    let m be num->num;
    m = (\i. 0) ==> ~(c = (real_of_num 0)) ==> FINITE {i | ~(m i = 0)} [17]
    proof
      assume m = (\i. 0) [18];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [EMPTY_GSPEC; FINITE_EMPTY]),2,18;
    ~(m = (\i. 0))
    ==> ~((real_of_num 0) = (real_of_num 0))
    ==> FINITE {i | ~(m i = 0)} [19]
    proof
      assume ~(m = (\i. 0)) [20];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [EMPTY_GSPEC; FINITE_EMPTY]),2,20;
  qed by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),2,17,19;
  !p1 p2.
      c =
      sum (:num->num)
      (\m.
           if m = (\i. 0)
           then real_mul c
                (product (:num)
                (\i.
                     real_pow
                     (EL i (CONS p1 (CONS p2 (list_of_set s))))
                     (m i)))
           else (real_of_num 0)) [21]
    by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [SUM_DELTA; IN_UNIV; real_pow; PRODUCT_ONE; REAL_MUL_RID]),2;
  !p1 p2.
      c =
      sum (:num->num)
      (\m.
           real_mul (if m = (\i. 0) then c else (real_of_num 0))
           (product (:num)
           (\i.
                real_pow (EL i (CONS p1 (CONS p2 (list_of_set s))))
                (m i)))) [22]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [COND_RAND; COND_RATOR; REAL_MUL_LZERO]),2,21;
  !x.
      (\(x,y). c) x =
      (\(x,y).
           poly_eval (\m. if m = (\i. 0) then c else (real_of_num 0))
           (\i. EL i (CONS x (CONS y (list_of_set s)))))
      x [23]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [poly_eval; FORALL_PAIR_THM]),2,22;
  (\(x,y). c) =
  (\(x,y).
       poly_eval (\m. if m = (\i. 0) then c else (real_of_num 0))
       (\i. EL i (CONS x (CONS y (list_of_set s))))) [24]
    by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC I [FUN_EQ_THM]),2,23;
  ((!m. rational (if m = (\(i :num). 0) then c else (real_of_num 0))) /\
   FINITE
   {m | ~((if m = (\(i :num). 0) then c else (real_of_num 0)) =
          (real_of_num 0))} /\
   (!m.
        ~((if m = (\(i :num). 0) then c else (real_of_num 0)) =
          (real_of_num 0))
        ==> FINITE {(i :num) | ~(m (i :num) = 0)})) /\
  (\(x,y). c) =
  (\(x,y).
       poly_eval
       (\m. if m = (\(i :num). 0) then c else (real_of_num 0))
       (\(i :num). EL (i :num) (CONS x (CONS y (list_of_set s))))) [25]
    by MIZ3_HOL_BRANCHES [""] 4 (REPEAT CONJ_TAC),2,3,15,16,24;
  ((!m.
        rational
        ((\m. if m = (\(i :num). 0) then c else (real_of_num 0)) m)) /\
   FINITE
   {m | ~((\m. if m = (\(i :num). 0) then c else (real_of_num 0)) m =
          (real_of_num 0))} /\
   (!m.
        ~((\m. if m = (\(i :num). 0) then c else (real_of_num 0)) m =
          (real_of_num 0))
        ==> FINITE {(i :num) | ~(m (i :num) = 0)})) /\
  (\(x,y). c) =
  (\(x,y).
       poly_eval
       (\m. if m = (\(i :num). 0) then c else (real_of_num 0))
       (\(i :num). EL (i :num) (CONS x (CONS y (list_of_set s))))) [26]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [])),2,25;
  ?p.
      ((!m. rational (p m)) /\
       FINITE {m | ~(p m = (real_of_num 0))} /\
       (!m. ~(p m = (real_of_num 0)) ==> FINITE {i | ~(m i = 0)})) /\
      (\(x,y). c) =
      (\(x,y).
           poly_eval p (\i. EL i (CONS x (CONS y (list_of_set s))))) [27]
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "\\m. if m = \\i:num. 0 then c else &0")),2,26;
qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ratpolyfun; ratpoly]),2,27;
|miz}));;

let RATPOLYFUN_VAR = Miz3_inline.prove
 (`!s. ratpolyfun s (\(n,k). n) /\ ratpolyfun s (\(n,k). k)`,
  ("@binding:WZ/wz.ml:431:4:RATPOLYFUN_VAR:0", {miz|forall s. ratpolyfun s (\(n,k). n) /\ ratpolyfun s (\(n,k). k)
proof
  now [first]
    let s be real->bool;
    thus ratpolyfun s (\(n,k). n)
    proof
      exists p.
          ((forall m. rational (p m)) /\
           FINITE {m | ~(p m = &0)} /\
           (forall m. ~(p m = &0) ==> FINITE {i | ~(m i = 0)})) /\
          (\(n,k). n) =
          (\(x,y). poly_eval p (\i. EL i (CONS x (CONS y (list_of_set s))))) [sufficient]
      proof
        take \m. if m = (\i. if i = 0 then 1 else 0) then &1 else &0;
        now [sufficient17]
          let x y be real;
          thus x =
          sum (:num->num)
          (\m.
               (if m = (\i. if i = 0 then 1 else 0) then &1 else &0) *
               product (:num)
               (\i. EL i (CONS x (CONS y (list_of_set s))) pow m i))
          proof
            x =
            product (:num)
            (\x'.
                 if x' = 0
                 then EL x' (CONS x (CONS y (list_of_set s))) pow 1
                 else EL x' (CONS x (CONS y (list_of_set s))) pow 0) [sufficient20] by (REWRITE_TAC [real_pow; REAL_POW_1] THEN SIMP_TAC [PRODUCT_DELTA; IN_UNIV; EL; HD]);
            x =
            product (:num)
            (\x'.
                 EL x' (CONS x (CONS y (list_of_set s))) pow
                 (if x' = 0 then 1 else 0)) [sufficient19] by ONCE_REWRITE_TAC [COND_RAND], sufficient20;
            x =
            sum (:num->num)
            (\m.
                 if m = (\i. if i = 0 then 1 else 0)
                 then &1 *
                      product (:num)
                      (\i. EL i (CONS x (CONS y (list_of_set s))) pow m i)
                 else &0) [sufficient18] by SIMP_TAC [SUM_DELTA; IN_UNIV; REAL_MUL_LID], sufficient19;
          qed by REWRITE_TAC [COND_RAND; COND_RATOR; REAL_MUL_LZERO], sufficient18;
        end;
        forall p1 p2.
            p1 =
            sum (:num->num)
            (\m.
                 (if m = (\i. if i = 0 then 1 else 0) then &1 else &0) *
                 product (:num)
                 (\i. EL i (CONS p1 (CONS p2 (list_of_set s))) pow m i)) [sufficient16] by MAP_EVERY X_GEN_TAC [`x:real`; `y:real`], sufficient17;
        forall x.
            (\(n,k). n) x =
            (\(x,y).
                 poly_eval
                 (\m. if m = (\i. if i = 0 then 1 else 0) then &1 else &0)
                 (\i. EL i (CONS x (CONS y (list_of_set s)))))
            x [sufficient15] by REWRITE_TAC [poly_eval; FORALL_PAIR_THM], sufficient16;
        (\(n,k). n) =
        (\(x,y).
             poly_eval
             (\m. if m = (\i. if i = 0 then 1 else 0) then &1 else &0)
             (\i. EL i (CONS x (CONS y (list_of_set s))))) [sufficient14] by GEN_REWRITE_TAC I [FUN_EQ_THM], sufficient15;
        (forall m. m = (\i. if i = 0 then 1 else 0) ==> FINITE {i | i = 0}) /\
        (\(n,k). n) =
        (\(x,y).
             poly_eval
             (\m. if m = (\i. if i = 0 then 1 else 0) then &1 else &0)
             (\i. EL i (CONS x (CONS y (list_of_set s))))) [sufficient13] by REWRITE_TAC [SING_GSPEC; FINITE_SING], sufficient14;
        (forall m.
             m = (\i. if i = 0 then 1 else 0)
             ==> FINITE {i | ~(if i = 0 then false else true)}) /\
        (\(n,k). n) =
        (\(x,y).
             poly_eval
             (\m. if m = (\i. if i = 0 then 1 else 0) then &1 else &0)
             (\i. EL i (CONS x (CONS y (list_of_set s))))) [sufficient12] by REWRITE_TAC [MESON [] `~(if p then F else T) <=> p`], sufficient13;
        (forall m.
             m = (\i. if i = 0 then 1 else 0)
             ==> FINITE {i | ~(if i = 0 then 1 = 0 else 0 = 0)}) /\
        (\(n,k). n) =
        (\(x,y).
             poly_eval
             (\m. if m = (\i. if i = 0 then 1 else 0) then &1 else &0)
             (\i. EL i (CONS x (CONS y (list_of_set s))))) [sufficient11] by CONV_TAC NUM_REDUCE_CONV, sufficient12;
        (forall m.
             m = (\i. if i = 0 then 1 else 0)
             ==> FINITE {i | ~(if i = 0 then (=) 1 else (=) 0) 0}) /\
        (\(n,k). n) =
        (\(x,y).
             poly_eval
             (\m. if m = (\i. if i = 0 then 1 else 0) then &1 else &0)
             (\i. EL i (CONS x (CONS y (list_of_set s))))) [sufficient10] by ONCE_REWRITE_TAC [COND_RATOR], sufficient11;
        (forall m.
             m = (\i. if i = 0 then 1 else 0)
             ==> FINITE {i | ~((if i = 0 then 1 else 0) = 0)}) /\
        (\(n,k). n) =
        (\(x,y).
             poly_eval
             (\m. if m = (\i. if i = 0 then 1 else 0) then &1 else &0)
             (\i. EL i (CONS x (CONS y (list_of_set s))))) [sufficient9] by ONCE_REWRITE_TAC [COND_RAND], sufficient10;
        (forall m.
             m = (\i. if i = 0 then 1 else 0) ==> FINITE {i | ~(m i = 0)}) /\
        (\(n,k). n) =
        (\(x,y).
             poly_eval
             (\m. if m = (\i. if i = 0 then 1 else 0) then &1 else &0)
             (\i. EL i (CONS x (CONS y (list_of_set s))))) [sufficient8] by SIMP_TAC [], sufficient9;
        (FINITE {m | m = (\i. if i = 0 then 1 else 0)} /\
         (forall m.
              m = (\i. if i = 0 then 1 else 0) ==> FINITE {i | ~(m i = 0)})) /\
        (\(n,k). n) =
        (\(x,y).
             poly_eval
             (\m. if m = (\i. if i = 0 then 1 else 0) then &1 else &0)
             (\i. EL i (CONS x (CONS y (list_of_set s))))) [sufficient7] by REWRITE_TAC [SING_GSPEC; FINITE_SING], sufficient8;
        (FINITE
         {m | ~(if m = (\i. if i = 0 then 1 else 0) then false else true)} /\
         (forall m.
              ~(if m = (\i. if i = 0 then 1 else 0) then false else true)
              ==> FINITE {i | ~(m i = 0)})) /\
        (\(n,k). n) =
        (\(x,y).
             poly_eval
             (\m. if m = (\i. if i = 0 then 1 else 0) then &1 else &0)
             (\i. EL i (CONS x (CONS y (list_of_set s))))) [sufficient6] by REWRITE_TAC [MESON [] `~(if p then F else T) <=> p`], sufficient7;
        (FINITE
         {m | ~(if m = (\i. if i = 0 then 1 else 0) then &1 = &0 else &0 = &0)} /\
         (forall m.
              ~(if m = (\i. if i = 0 then 1 else 0) then &1 = &0 else &0 = &0)
              ==> FINITE {i | ~(m i = 0)})) /\
        (\(n,k). n) =
        (\(x,y).
             poly_eval
             (\m. if m = (\i. if i = 0 then 1 else 0) then &1 else &0)
             (\i. EL i (CONS x (CONS y (list_of_set s))))) [sufficient5] by CONV_TAC REAL_RAT_REDUCE_CONV, sufficient6;
        (FINITE
         {m | ~(if m = (\i. if i = 0 then 1 else 0) then (=) (&1) else (=) (&0))
               (&0)} /\
         (forall m.
              ~(if m = (\i. if i = 0 then 1 else 0) then (=) (&1) else (=) (&0))
               (&0)
              ==> FINITE {i | ~(m i = 0)})) /\
        (\(n,k). n) =
        (\(x,y).
             poly_eval
             (\m. if m = (\i. if i = 0 then 1 else 0) then &1 else &0)
             (\i. EL i (CONS x (CONS y (list_of_set s))))) [sufficient4] by ONCE_REWRITE_TAC [COND_RATOR], sufficient5;
        ((forall m.
              if m = (\i. if i = 0 then 1 else 0)
              then rational (&1)
              else rational (&0)) /\
         FINITE
         {m | ~(if m = (\i. if i = 0 then 1 else 0) then (=) (&1) else (=) (&0))
               (&0)} /\
         (forall m.
              ~(if m = (\i. if i = 0 then 1 else 0) then (=) (&1) else (=) (&0))
               (&0)
              ==> FINITE {i | ~(m i = 0)})) /\
        (\(n,k). n) =
        (\(x,y).
             poly_eval
             (\m. if m = (\i. if i = 0 then 1 else 0) then &1 else &0)
             (\i. EL i (CONS x (CONS y (list_of_set s))))) [sufficient3] by REWRITE_TAC [RATIONAL_CLOSED; COND_ID], sufficient4;
        ((forall m.
              rational (if m = (\i. if i = 0 then 1 else 0) then &1 else &0)) /\
         FINITE
         {m | ~((if m = (\i. if i = 0 then 1 else 0) then &1 else &0) = &0)} /\
         (forall m.
              ~((if m = (\i. if i = 0 then 1 else 0) then &1 else &0) = &0)
              ==> FINITE {i | ~(m i = 0)})) /\
        (\(n,k). n) =
        (\(x,y).
             poly_eval
             (\m. if m = (\i. if i = 0 then 1 else 0) then &1 else &0)
             (\i. EL i (CONS x (CONS y (list_of_set s))))) [sufficient2] by ONCE_REWRITE_TAC [COND_RAND], sufficient3;
      qed by REWRITE_TAC [], sufficient2;
    qed by REWRITE_TAC [ratpolyfun; ratpoly], sufficient;
  end;
  now [second]
    let s be real->bool;
    thus ratpolyfun s (\(n,k). k)
    proof
      exists p.
          ((forall m. rational (p m)) /\
           FINITE {m | ~(p m = &0)} /\
           (forall m. ~(p m = &0) ==> FINITE {i | ~(m i = 0)})) /\
          (\(n,k). k) =
          (\(x,y). poly_eval p (\i. EL i (CONS x (CONS y (list_of_set s))))) [sufficient21]
      proof
        take \m. if m = (\i. if i = 1 then 1 else 0) then &1 else &0;
        now [sufficient37]
          let x y be real;
          thus y =
          sum (:num->num)
          (\m.
               (if m = (\i. if i = 1 then 1 else 0) then &1 else &0) *
               product (:num)
               (\i. EL i (CONS x (CONS y (list_of_set s))) pow m i))
          proof
            y =
            product (:num)
            (\x'. if x' = 1 then EL x' (CONS x (CONS y (list_of_set s))) else &1) [sufficient41] by (SIMP_TAC [PRODUCT_DELTA; IN_UNIV; EL; HD] THEN REWRITE_TAC [num_CONV `1`; EL; HD; TL]);
            y =
            product (:num)
            (\x'.
                 if x' = 1
                 then EL x' (CONS x (CONS y (list_of_set s))) pow 1
                 else EL x' (CONS x (CONS y (list_of_set s))) pow 0) [sufficient40] by REWRITE_TAC [real_pow; REAL_POW_1], sufficient41;
            y =
            product (:num)
            (\x'.
                 EL x' (CONS x (CONS y (list_of_set s))) pow
                 (if x' = 1 then 1 else 0)) [sufficient39] by ONCE_REWRITE_TAC [COND_RAND], sufficient40;
            y =
            sum (:num->num)
            (\m.
                 if m = (\i. if i = 1 then 1 else 0)
                 then &1 *
                      product (:num)
                      (\i. EL i (CONS x (CONS y (list_of_set s))) pow m i)
                 else &0) [sufficient38] by SIMP_TAC [SUM_DELTA; IN_UNIV; REAL_MUL_LID], sufficient39;
          qed by REWRITE_TAC [COND_RAND; COND_RATOR; REAL_MUL_LZERO], sufficient38;
        end;
        forall p1 p2.
            p2 =
            sum (:num->num)
            (\m.
                 (if m = (\i. if i = 1 then 1 else 0) then &1 else &0) *
                 product (:num)
                 (\i. EL i (CONS p1 (CONS p2 (list_of_set s))) pow m i)) [sufficient36] by MAP_EVERY X_GEN_TAC [`x:real`; `y:real`], sufficient37;
        forall x.
            (\(n,k). k) x =
            (\(x,y).
                 poly_eval
                 (\m. if m = (\i. if i = 1 then 1 else 0) then &1 else &0)
                 (\i. EL i (CONS x (CONS y (list_of_set s)))))
            x [sufficient35] by REWRITE_TAC [poly_eval; FORALL_PAIR_THM], sufficient36;
        (\(n,k). k) =
        (\(x,y).
             poly_eval
             (\m. if m = (\i. if i = 1 then 1 else 0) then &1 else &0)
             (\i. EL i (CONS x (CONS y (list_of_set s))))) [sufficient34] by GEN_REWRITE_TAC I [FUN_EQ_THM], sufficient35;
        (forall m. m = (\i. if i = 1 then 1 else 0) ==> FINITE {i | i = 1}) /\
        (\(n,k). k) =
        (\(x,y).
             poly_eval
             (\m. if m = (\i. if i = 1 then 1 else 0) then &1 else &0)
             (\i. EL i (CONS x (CONS y (list_of_set s))))) [sufficient33] by REWRITE_TAC [SING_GSPEC; FINITE_SING], sufficient34;
        (forall m.
             m = (\i. if i = 1 then 1 else 0)
             ==> FINITE {i | ~(if i = 1 then false else true)}) /\
        (\(n,k). k) =
        (\(x,y).
             poly_eval
             (\m. if m = (\i. if i = 1 then 1 else 0) then &1 else &0)
             (\i. EL i (CONS x (CONS y (list_of_set s))))) [sufficient32] by REWRITE_TAC [MESON [] `~(if p then F else T) <=> p`], sufficient33;
        (forall m.
             m = (\i. if i = 1 then 1 else 0)
             ==> FINITE {i | ~(if i = 1 then 1 = 0 else 0 = 0)}) /\
        (\(n,k). k) =
        (\(x,y).
             poly_eval
             (\m. if m = (\i. if i = 1 then 1 else 0) then &1 else &0)
             (\i. EL i (CONS x (CONS y (list_of_set s))))) [sufficient31] by CONV_TAC NUM_REDUCE_CONV, sufficient32;
        (forall m.
             m = (\i. if i = 1 then 1 else 0)
             ==> FINITE {i | ~(if i = 1 then (=) 1 else (=) 0) 0}) /\
        (\(n,k). k) =
        (\(x,y).
             poly_eval
             (\m. if m = (\i. if i = 1 then 1 else 0) then &1 else &0)
             (\i. EL i (CONS x (CONS y (list_of_set s))))) [sufficient30] by ONCE_REWRITE_TAC [COND_RATOR], sufficient31;
        (forall m.
             m = (\i. if i = 1 then 1 else 0)
             ==> FINITE {i | ~((if i = 1 then 1 else 0) = 0)}) /\
        (\(n,k). k) =
        (\(x,y).
             poly_eval
             (\m. if m = (\i. if i = 1 then 1 else 0) then &1 else &0)
             (\i. EL i (CONS x (CONS y (list_of_set s))))) [sufficient29] by ONCE_REWRITE_TAC [COND_RAND], sufficient30;
        (forall m.
             m = (\i. if i = 1 then 1 else 0) ==> FINITE {i | ~(m i = 0)}) /\
        (\(n,k). k) =
        (\(x,y).
             poly_eval
             (\m. if m = (\i. if i = 1 then 1 else 0) then &1 else &0)
             (\i. EL i (CONS x (CONS y (list_of_set s))))) [sufficient28] by SIMP_TAC [], sufficient29;
        (FINITE {m | m = (\i. if i = 1 then 1 else 0)} /\
         (forall m.
              m = (\i. if i = 1 then 1 else 0) ==> FINITE {i | ~(m i = 0)})) /\
        (\(n,k). k) =
        (\(x,y).
             poly_eval
             (\m. if m = (\i. if i = 1 then 1 else 0) then &1 else &0)
             (\i. EL i (CONS x (CONS y (list_of_set s))))) [sufficient27] by REWRITE_TAC [SING_GSPEC; FINITE_SING], sufficient28;
        (FINITE
         {m | ~(if m = (\i. if i = 1 then 1 else 0) then false else true)} /\
         (forall m.
              ~(if m = (\i. if i = 1 then 1 else 0) then false else true)
              ==> FINITE {i | ~(m i = 0)})) /\
        (\(n,k). k) =
        (\(x,y).
             poly_eval
             (\m. if m = (\i. if i = 1 then 1 else 0) then &1 else &0)
             (\i. EL i (CONS x (CONS y (list_of_set s))))) [sufficient26] by REWRITE_TAC [MESON [] `~(if p then F else T) <=> p`], sufficient27;
        (FINITE
         {m | ~(if m = (\i. if i = 1 then 1 else 0) then &1 = &0 else &0 = &0)} /\
         (forall m.
              ~(if m = (\i. if i = 1 then 1 else 0) then &1 = &0 else &0 = &0)
              ==> FINITE {i | ~(m i = 0)})) /\
        (\(n,k). k) =
        (\(x,y).
             poly_eval
             (\m. if m = (\i. if i = 1 then 1 else 0) then &1 else &0)
             (\i. EL i (CONS x (CONS y (list_of_set s))))) [sufficient25] by CONV_TAC REAL_RAT_REDUCE_CONV, sufficient26;
        (FINITE
         {m | ~(if m = (\i. if i = 1 then 1 else 0) then (=) (&1) else (=) (&0))
               (&0)} /\
         (forall m.
              ~(if m = (\i. if i = 1 then 1 else 0) then (=) (&1) else (=) (&0))
               (&0)
              ==> FINITE {i | ~(m i = 0)})) /\
        (\(n,k). k) =
        (\(x,y).
             poly_eval
             (\m. if m = (\i. if i = 1 then 1 else 0) then &1 else &0)
             (\i. EL i (CONS x (CONS y (list_of_set s))))) [sufficient24] by ONCE_REWRITE_TAC [COND_RATOR], sufficient25;
        ((forall m.
              if m = (\i. if i = 1 then 1 else 0)
              then rational (&1)
              else rational (&0)) /\
         FINITE
         {m | ~(if m = (\i. if i = 1 then 1 else 0) then (=) (&1) else (=) (&0))
               (&0)} /\
         (forall m.
              ~(if m = (\i. if i = 1 then 1 else 0) then (=) (&1) else (=) (&0))
               (&0)
              ==> FINITE {i | ~(m i = 0)})) /\
        (\(n,k). k) =
        (\(x,y).
             poly_eval
             (\m. if m = (\i. if i = 1 then 1 else 0) then &1 else &0)
             (\i. EL i (CONS x (CONS y (list_of_set s))))) [sufficient23] by REWRITE_TAC [RATIONAL_CLOSED; COND_ID], sufficient24;
        ((forall m.
              rational (if m = (\i. if i = 1 then 1 else 0) then &1 else &0)) /\
         FINITE
         {m | ~((if m = (\i. if i = 1 then 1 else 0) then &1 else &0) = &0)} /\
         (forall m.
              ~((if m = (\i. if i = 1 then 1 else 0) then &1 else &0) = &0)
              ==> FINITE {i | ~(m i = 0)})) /\
        (\(n,k). k) =
        (\(x,y).
             poly_eval
             (\m. if m = (\i. if i = 1 then 1 else 0) then &1 else &0)
             (\i. EL i (CONS x (CONS y (list_of_set s))))) [sufficient22] by ONCE_REWRITE_TAC [COND_RAND], sufficient23;
      qed by REWRITE_TAC [], sufficient22;
    qed by REWRITE_TAC [ratpolyfun; ratpoly], sufficient21;
  end;
qed by REPEAT STRIP_TAC, first, second;
|miz}));;

let RATPOLYFUN_PARAMETER = Miz3_inline.prove
 (`!s a. FINITE s /\ a IN s ==> ratpolyfun s (\(x,y). a)`,
  ("@binding:WZ/wz.ml:453:4:RATPOLYFUN_PARAMETER:0", {miz|forall s a. FINITE s /\ a IN s ==> ratpolyfun s (\(x,y). a)
proof
  let s be real->bool;
  let a be real;
  assume FINITE s /\ a IN s [hyp];
  FINITE s [part] by MESON_TAC, hyp;
  a IN s [part2] by MESON_TAC, hyp;
  now [sufficient3]
    let n be num;
    assume n < LENGTH (list_of_set s) [hyp2];
    assume EL n (list_of_set s) = a [hyp3];
    thus ratpolyfun s (\(x,y). a)
    proof
      exists p.
          ((forall m. rational (p m)) /\
           FINITE {m | ~(p m = &0)} /\
           (forall m. ~(p m = &0) ==> FINITE {i | ~(m i = 0)})) /\
          (\(x,y). a) =
          (\(x,y). poly_eval p (\i. EL i (CONS x (CONS y (list_of_set s))))) [sufficient4]
      proof
        take \m. if m = (\i. if i = n + 2 then 1 else 0) then &1 else &0;
        now [sufficient20]
          let x y be real;
          thus a =
          sum (:num->num)
          (\m.
               (if m = (\i. if i = n + 2 then 1 else 0) then &1 else &0) *
               product (:num)
               (\i. EL i (CONS x (CONS y (list_of_set s))) pow m i))
          proof
            a =
            product (:num)
            (\x'.
                 if x' = n + 2 then EL x' (CONS x (CONS y (list_of_set s))) else &1) [sufficient24] by (SIMP_TAC [PRODUCT_DELTA; IN_UNIV] THEN ASM_REWRITE_TAC [ARITH_RULE `n + 2 = SUC(SUC n)`; EL; HD; TL]), part2, hyp2, hyp3;
            a =
            product (:num)
            (\x'.
                 if x' = n + 2
                 then EL x' (CONS x (CONS y (list_of_set s))) pow 1
                 else EL x' (CONS x (CONS y (list_of_set s))) pow 0) [sufficient23] by REWRITE_TAC [real_pow; REAL_POW_1], sufficient24;
            a =
            product (:num)
            (\x'.
                 EL x' (CONS x (CONS y (list_of_set s))) pow
                 (if x' = n + 2 then 1 else 0)) [sufficient22] by ONCE_REWRITE_TAC [COND_RAND], sufficient23;
            a =
            sum (:num->num)
            (\m.
                 if m = (\i. if i = n + 2 then 1 else 0)
                 then &1 *
                      product (:num)
                      (\i. EL i (CONS x (CONS y (list_of_set s))) pow m i)
                 else &0) [sufficient21] by SIMP_TAC [SUM_DELTA; IN_UNIV; REAL_MUL_LID], part2, hyp2, hyp3, sufficient22;
          qed by REWRITE_TAC [COND_RAND; COND_RATOR; REAL_MUL_LZERO], sufficient21;
        end;
        forall p1 p2.
            a =
            sum (:num->num)
            (\m.
                 (if m = (\i. if i = n + 2 then 1 else 0) then &1 else &0) *
                 product (:num)
                 (\i. EL i (CONS p1 (CONS p2 (list_of_set s))) pow m i)) [sufficient19] by MAP_EVERY X_GEN_TAC [`x:real`; `y:real`], part2, hyp2, hyp3, sufficient20;
        forall x.
            (\(x,y). a) x =
            (\(x,y).
                 poly_eval
                 (\m. if m = (\i. if i = n + 2 then 1 else 0) then &1 else &0)
                 (\i. EL i (CONS x (CONS y (list_of_set s)))))
            x [sufficient18] by REWRITE_TAC [poly_eval; FORALL_PAIR_THM], sufficient19;
        (\(x,y). a) =
        (\(x,y).
             poly_eval
             (\m. if m = (\i. if i = n + 2 then 1 else 0) then &1 else &0)
             (\i. EL i (CONS x (CONS y (list_of_set s))))) [sufficient17] by GEN_REWRITE_TAC I [FUN_EQ_THM], part2, hyp2, hyp3, sufficient18;
        (forall m.
             m = (\i. if i = n + 2 then 1 else 0) ==> FINITE {i | i = n + 2}) /\
        (\(x,y). a) =
        (\(x,y).
             poly_eval
             (\m. if m = (\i. if i = n + 2 then 1 else 0) then &1 else &0)
             (\i. EL i (CONS x (CONS y (list_of_set s))))) [sufficient16] by REWRITE_TAC [SING_GSPEC; FINITE_SING], sufficient17;
        (forall m.
             m = (\i. if i = n + 2 then 1 else 0)
             ==> FINITE {i | ~(if i = n + 2 then false else true)}) /\
        (\(x,y). a) =
        (\(x,y).
             poly_eval
             (\m. if m = (\i. if i = n + 2 then 1 else 0) then &1 else &0)
             (\i. EL i (CONS x (CONS y (list_of_set s))))) [sufficient15] by REWRITE_TAC [MESON [] `~(if p then F else T) <=> p`], sufficient16;
        (forall m.
             m = (\i. if i = n + 2 then 1 else 0)
             ==> FINITE {i | ~(if i = n + 2 then 1 = 0 else 0 = 0)}) /\
        (\(x,y). a) =
        (\(x,y).
             poly_eval
             (\m. if m = (\i. if i = n + 2 then 1 else 0) then &1 else &0)
             (\i. EL i (CONS x (CONS y (list_of_set s))))) [sufficient14] by CONV_TAC NUM_REDUCE_CONV, part2, hyp2, hyp3, sufficient15;
        (forall m.
             m = (\i. if i = n + 2 then 1 else 0)
             ==> FINITE {i | ~(if i = n + 2 then (=) 1 else (=) 0) 0}) /\
        (\(x,y). a) =
        (\(x,y).
             poly_eval
             (\m. if m = (\i. if i = n + 2 then 1 else 0) then &1 else &0)
             (\i. EL i (CONS x (CONS y (list_of_set s))))) [sufficient13] by ONCE_REWRITE_TAC [COND_RATOR], sufficient14;
        (forall m.
             m = (\i. if i = n + 2 then 1 else 0)
             ==> FINITE {i | ~((if i = n + 2 then 1 else 0) = 0)}) /\
        (\(x,y). a) =
        (\(x,y).
             poly_eval
             (\m. if m = (\i. if i = n + 2 then 1 else 0) then &1 else &0)
             (\i. EL i (CONS x (CONS y (list_of_set s))))) [sufficient12] by ONCE_REWRITE_TAC [COND_RAND], sufficient13;
        (forall m.
             m = (\i. if i = n + 2 then 1 else 0) ==> FINITE {i | ~(m i = 0)}) /\
        (\(x,y). a) =
        (\(x,y).
             poly_eval
             (\m. if m = (\i. if i = n + 2 then 1 else 0) then &1 else &0)
             (\i. EL i (CONS x (CONS y (list_of_set s))))) [sufficient11] by SIMP_TAC [], part2, hyp2, hyp3, sufficient12;
        (FINITE {m | m = (\i. if i = n + 2 then 1 else 0)} /\
         (forall m.
              m = (\i. if i = n + 2 then 1 else 0) ==> FINITE {i | ~(m i = 0)})) /\
        (\(x,y). a) =
        (\(x,y).
             poly_eval
             (\m. if m = (\i. if i = n + 2 then 1 else 0) then &1 else &0)
             (\i. EL i (CONS x (CONS y (list_of_set s))))) [sufficient10] by REWRITE_TAC [SING_GSPEC; FINITE_SING], sufficient11;
        (FINITE
         {m | ~(if m = (\i. if i = n + 2 then 1 else 0) then false else true)} /\
         (forall m.
              ~(if m = (\i. if i = n + 2 then 1 else 0) then false else true)
              ==> FINITE {i | ~(m i = 0)})) /\
        (\(x,y). a) =
        (\(x,y).
             poly_eval
             (\m. if m = (\i. if i = n + 2 then 1 else 0) then &1 else &0)
             (\i. EL i (CONS x (CONS y (list_of_set s))))) [sufficient9] by REWRITE_TAC [MESON [] `~(if p then F else T) <=> p`], sufficient10;
        (FINITE
         {m | ~(if m = (\i. if i = n + 2 then 1 else 0)
                then &1 = &0
                else &0 = &0)} /\
         (forall m.
              ~(if m = (\i. if i = n + 2 then 1 else 0)
                then &1 = &0
                else &0 = &0)
              ==> FINITE {i | ~(m i = 0)})) /\
        (\(x,y). a) =
        (\(x,y).
             poly_eval
             (\m. if m = (\i. if i = n + 2 then 1 else 0) then &1 else &0)
             (\i. EL i (CONS x (CONS y (list_of_set s))))) [sufficient8] by CONV_TAC REAL_RAT_REDUCE_CONV, part2, hyp2, hyp3, sufficient9;
        (FINITE
         {m | ~(if m = (\i. if i = n + 2 then 1 else 0)
                then (=) (&1)
                else (=) (&0))
               (&0)} /\
         (forall m.
              ~(if m = (\i. if i = n + 2 then 1 else 0)
                then (=) (&1)
                else (=) (&0))
               (&0)
              ==> FINITE {i | ~(m i = 0)})) /\
        (\(x,y). a) =
        (\(x,y).
             poly_eval
             (\m. if m = (\i. if i = n + 2 then 1 else 0) then &1 else &0)
             (\i. EL i (CONS x (CONS y (list_of_set s))))) [sufficient7] by ONCE_REWRITE_TAC [COND_RATOR], sufficient8;
        ((forall m.
              if m = (\i. if i = n + 2 then 1 else 0)
              then rational (&1)
              else rational (&0)) /\
         FINITE
         {m | ~(if m = (\i. if i = n + 2 then 1 else 0)
                then (=) (&1)
                else (=) (&0))
               (&0)} /\
         (forall m.
              ~(if m = (\i. if i = n + 2 then 1 else 0)
                then (=) (&1)
                else (=) (&0))
               (&0)
              ==> FINITE {i | ~(m i = 0)})) /\
        (\(x,y). a) =
        (\(x,y).
             poly_eval
             (\m. if m = (\i. if i = n + 2 then 1 else 0) then &1 else &0)
             (\i. EL i (CONS x (CONS y (list_of_set s))))) [sufficient6] by REWRITE_TAC [RATIONAL_CLOSED; COND_ID], sufficient7;
        ((forall m.
              rational
              (if m = (\i. if i = n + 2 then 1 else 0) then &1 else &0)) /\
         FINITE
         {m | ~((if m = (\i. if i = n + 2 then 1 else 0) then &1 else &0) = &0)} /\
         (forall m.
              ~((if m = (\i. if i = n + 2 then 1 else 0) then &1 else &0) = &0)
              ==> FINITE {i | ~(m i = 0)})) /\
        (\(x,y). a) =
        (\(x,y).
             poly_eval
             (\m. if m = (\i. if i = n + 2 then 1 else 0) then &1 else &0)
             (\i. EL i (CONS x (CONS y (list_of_set s))))) [sufficient5] by ONCE_REWRITE_TAC [COND_RAND], sufficient6;
      qed by REWRITE_TAC [], sufficient5;
    qed by REWRITE_TAC [ratpolyfun; ratpoly], sufficient4;
  end;
  (exists i. i < LENGTH (list_of_set s) /\ a = EL i (list_of_set s))
  ==> ratpolyfun s (\(x,y). a) [sufficient2] by DISCH_THEN (X_CHOOSE_THEN `n:num` ((o) STRIP_ASSUME_TAC GSYM)), part2, sufficient3;
  (MEM a (list_of_set s) <=> a IN s) ==> ratpolyfun s (\(x,y). a) [sufficient] by ASM_REWRITE_TAC [MEM_EXISTS_EL], part2, sufficient2;
qed by FIRST_X_ASSUM
  ((o) ((o) MP_TAC (SPEC `a:real`)) (MATCH_MP MEM_LIST_OF_SET)), part, part2, sufficient;
|miz}));;

let RATPOLYFUN_NEG = Miz3_inline.prove
 (`!p s. ratpolyfun s (\(n,k). p n k) ==> ratpolyfun s (\(n,k). --(p n k))`,
  ("@binding:WZ/wz.ml:478:4:RATPOLYFUN_NEG:0", {miz|!p s.
    ratpolyfun s (\(n,k). p n k)
    ==> ratpolyfun s (\(n,k). real_neg (p n k)) [1]
proof
  !s f.
      ratpolyfun s (\(n,k). f n k)
      ==> ratpolyfun s (\(n,k). real_neg (f n k)) [2]
  proof
    let s be real->bool;
    let f be real->real->real;
    !p.
    ratpoly p /\
    (!p1 p2.
    f p1 p2 = poly_eval p (\i. EL i (CONS p1 (CONS p2 (list_of_set s)))))
    ==> (?p'.
       ratpoly p' /\
       (!p1 p2.
            real_neg
            (poly_eval p
            (\i. EL i (CONS p1 (CONS p2 (list_of_set s))))) =
            poly_eval p' (\i. EL i (CONS p1 (CONS p2 (list_of_set s)))))) [3]
    proof
      let p be (num->num)->real;
      ratpoly p
      ==> (?p'.
               ratpoly p' /\
               (!p1 p2.
                    real_neg
                    (poly_eval p
                    (\i. EL i (CONS p1 (CONS p2 (list_of_set s))))) =
                    poly_eval p'
                    (\i. EL i (CONS p1 (CONS p2 (list_of_set s)))))) [4]
      proof
        assume ratpoly p [5];
        (!m. rational (p m)) /\
        FINITE {m | ~(p m = (real_of_num 0))} /\
        (!m. ~(p m = (real_of_num 0)) ==> FINITE {i | ~(m i = 0)})
        ==> ratpoly (\m. real_neg (p m)) [6]
        proof
          assume (!m. rational (p m)) /\
                 FINITE {m | ~(p m = (real_of_num 0))} /\
                 (!m.
                      ~(p m = (real_of_num 0))
                      ==> FINITE {i | ~(m i = 0)}) [7];
          (!m. rational (real_neg (p m))) /\
          FINITE {m | ~(real_neg (p m) = (real_of_num 0))} /\
          (!m.
               ~(real_neg (p m) = (real_of_num 0))
               ==> FINITE {i | ~(m i = 0)}) [8]
            by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [RATIONAL_CLOSED; REAL_NEG_EQ_0]),7;
        qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ratpoly]),7,8;
        ratpoly (\m. real_neg (p m)) [9]
          by MIZ3_HOL_BRANCHES [""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [ratpoly])),5,6;
        ratpoly (\m. real_neg (p m)) /\
        (!xs.
             real_neg (poly_eval p xs) =
             poly_eval (\m. real_neg (p m)) xs) [10]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [poly_eval; REAL_MUL_LNEG; SUM_NEG]),5,9;
        ?r.
            ratpoly r /\
            (!xs. real_neg (poly_eval p xs) = poly_eval r xs) [11]
          by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "(\\m. --(p m)):(num->num)->real")),5,10;
        !r.
            ratpoly r /\
            (!xs. real_neg (poly_eval p xs) = poly_eval r xs)
            ==> ratpoly r /\
                (!p1 p2.
                     real_neg
                     (poly_eval p
                     (\i. EL i (CONS p1 (CONS p2 (list_of_set s))))) =
                     poly_eval r
                     (\i. EL i (CONS p1 (CONS p2 (list_of_set s))))) [12]
          by MIZ3_HOL_CONTEXT [""] (SIMP_TAC []),5;
        (?r.
             ratpoly r /\
             (!xs. real_neg (poly_eval p xs) = poly_eval r xs))
        ==> (?p'.
                 ratpoly p' /\
                 (!p1 p2.
                      real_neg
                      (poly_eval p
                      (\i. EL i (CONS p1 (CONS p2 (list_of_set s))))) =
                      poly_eval p'
                      (\i. EL i (CONS p1 (CONS p2 (list_of_set s)))))) [13]
          by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_EXISTS),5,12;
      qed by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN
  (parse_term "?r. ratpoly r /\\ !xs. --(poly_eval p xs) = poly_eval r xs")
  MP_TAC),5,11,13;
    qed
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) ASSUME_TAC CONJUNCT1)),4;
    (?p.
    ratpoly p /\
    (!p1 p2.
    f p1 p2 =
    poly_eval p (\i. EL i (CONS p1 (CONS p2 (list_of_set s))))))
    ==> (?p.
    ratpoly p /\
    (!p1 p2.
        real_neg (f p1 p2) =
        poly_eval p (\i. EL i (CONS p1 (CONS p2 (list_of_set s)))))) [14]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [LEFT_IMP_EXISTS_THM]),3;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ratpolyfun; FUN_EQ_THM; FORALL_PAIR_THM]),14;
qed by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "f:real->real->real"; parse_term "s:real->bool"]),2;
|miz}));;

let RATPOLYFUN_ADD = Miz3_inline.prove
 (`!p q s. ratpolyfun s (\(n,k). p n k) /\ ratpolyfun s (\(n,k). q n k)
           ==> ratpolyfun s (\(n,k). p n k + q n k)`,
  ("@binding:WZ/wz.ml:492:4:RATPOLYFUN_ADD:0", {miz|!p q s.
    ratpolyfun s (\(n,k). p n k) /\ ratpolyfun s (\(n,k). q n k)
    ==> ratpolyfun s (\(n,k). real_add (p n k) (q n k)) [1]
proof
  !s f g.
      ratpolyfun s (\(n,k). f n k) /\ ratpolyfun s (\(n,k). g n k)
      ==> ratpolyfun s (\(n,k). real_add (f n k) (g n k)) [2]
  proof
    let s be real->bool;
    let f g be real->real->real;
    !q p.
    (\(n,k). g n k) =
    (\(x,y). poly_eval q (\i. EL i (CONS x (CONS y (list_of_set s)))))
    ==> ratpoly q
    ==> (\(n,k). f n k) =
    (\(x,y). poly_eval p (\i. EL i (CONS x (CONS y (list_of_set s)))))
    ==> ratpoly p
    ==> (?p.
       ratpoly p /\
       (\(n,k). real_add (f n k) (g n k)) =
       (\(x,y).
            poly_eval p (\i. EL i (CONS x (CONS y (list_of_set s)))))) [3]
    proof
      let q p be (num->num)->real;
      assume (\(n,k). g n k) =
             (\(x,y).
                  poly_eval q
                  (\i. EL i (CONS x (CONS y (list_of_set s))))) [4];
      assume ratpoly q [5];
      assume (\(n,k). f n k) =
             (\(x,y).
                  poly_eval p
                  (\i. EL i (CONS x (CONS y (list_of_set s))))) [6];
      assume ratpoly p [7];
      !m.
          (!m. ~(q m = (real_of_num 0)) ==> FINITE {i | ~(m i = 0)})
          ==> FINITE {m | ~(q m = (real_of_num 0))}
          ==> (!m. rational (q m))
          ==> (!m.
                   ~(p m = (real_of_num 0)) ==> FINITE {i | ~(m i = 0)})
          ==> FINITE {m | ~(p m = (real_of_num 0))}
          ==> (!m. rational (p m))
          ==> rational (real_add (p m) (q m)) [8]
      proof
        let m be num->num;
        assume !m. ~(q m = (real_of_num 0)) ==> FINITE {i | ~(m i = 0)} [9];
        assume FINITE {m | ~(q m = (real_of_num 0))} [10];
        assume !m. rational (q m) [11];
        assume !m. ~(p m = (real_of_num 0)) ==> FINITE {i | ~(m i = 0)} [12];
        assume FINITE {m | ~(p m = (real_of_num 0))} [13];
        assume !m. rational (p m) [14];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [RATIONAL_CLOSED]),14,13,12,11,10,9;
      (!m. ~(q m = (real_of_num 0)) ==> FINITE {i | ~(m i = 0)})
      ==> FINITE {m | ~(q m = (real_of_num 0))}
      ==> (!m. rational (q m))
      ==> (!m. ~(p m = (real_of_num 0)) ==> FINITE {i | ~(m i = 0)})
      ==> FINITE {m | ~(p m = (real_of_num 0))}
      ==> (!m. rational (p m))
      ==> FINITE {m | ~(real_add (p m) (q m) = (real_of_num 0))} [15]
      proof
        assume !m. ~(q m = (real_of_num 0)) ==> FINITE {i | ~(m i = 0)} [16];
        assume FINITE {m | ~(q m = (real_of_num 0))} [17];
        assume !m. rational (q m) [18];
        assume !m. ~(p m = (real_of_num 0)) ==> FINITE {i | ~(m i = 0)} [19];
        assume FINITE {m | ~(p m = (real_of_num 0))} [20];
        assume !m. rational (p m) [21];
        !x.
            ~(real_add (p x) (q x) = (real_of_num 0))
            ==> ~(p x = (real_of_num 0)) \/ ~(q x = (real_of_num 0)) [22]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),21,20,19,18,17,16;
        FINITE
        ({m | ~(p m = (real_of_num 0))} UNION
         {m | ~(q m = (real_of_num 0))}) /\
        {m | ~(real_add (p m) (q m) = (real_of_num 0))} SUBSET
        {m | ~(p m = (real_of_num 0))} UNION
        {m | ~(q m = (real_of_num 0))} [23]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FINITE_UNION; SUBSET; IN_UNION; IN_ELIM_THM]),21,20,19,18,17,16,22;
        ?t.
            FINITE t /\
            {m | ~(real_add (p m) (q m) = (real_of_num 0))} SUBSET t [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "{m:num->num | ~(p m = &0)} UNION {m | ~(q m = &0)}")),21,20,19,18,17,16,23;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),21,20,19,18,17,16,24;
      !m.
          ~(real_add (p m) (q m) = (real_of_num 0))
          ==> (!m.
                   ~(q m = (real_of_num 0)) ==> FINITE {i | ~(m i = 0)})
          ==> FINITE {m | ~(q m = (real_of_num 0))}
          ==> (!m. rational (q m))
          ==> (!m.
                   ~(p m = (real_of_num 0)) ==> FINITE {i | ~(m i = 0)})
          ==> FINITE {m | ~(p m = (real_of_num 0))}
          ==> (!m. rational (p m))
          ==> FINITE {i | ~(m i = 0)} [25]
      proof
        let m be num->num;
        assume ~(real_add (p m) (q m) = (real_of_num 0)) [26];
        assume !m. ~(q m = (real_of_num 0)) ==> FINITE {i | ~(m i = 0)} [27];
        assume FINITE {m | ~(q m = (real_of_num 0))} [28];
        assume !m. rational (q m) [29];
        assume !m. ~(p m = (real_of_num 0)) ==> FINITE {i | ~(m i = 0)} [30];
        assume FINITE {m | ~(p m = (real_of_num 0))} [31];
        assume !m. rational (p m) [32];
        ~(p m = (real_of_num 0)) ==> FINITE {i | ~(m i = 0)} [33]
        proof
          assume ~(p m = (real_of_num 0)) [34];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),32,31,30,29,28,27,34;
        ~(q m = (real_of_num 0)) ==> FINITE {i | ~(m i = 0)} [35]
        proof
          assume ~(q m = (real_of_num 0)) [36];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),32,31,30,29,28,27,36;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (FIRST_X_ASSUM
  ((o) DISJ_CASES_TAC
     (MATCH_MP
        (REAL_ARITH (parse_term "~(x + y = &0) ==> ~(x = &0) \\/ ~(y = &0)"))))),32,31,30,29,28,27,26,33,35;
      (!m. rational (p m)) /\
      FINITE {m | ~(p m = (real_of_num 0))} /\
      (!m. ~(p m = (real_of_num 0)) ==> FINITE {i | ~(m i = 0)})
      ==> (!m. rational (q m)) /\
          FINITE {m | ~(q m = (real_of_num 0))} /\
          (!m. ~(q m = (real_of_num 0)) ==> FINITE {i | ~(m i = 0)})
      ==> (!m. rational (real_add (p m) (q m))) /\
          FINITE {m | ~(real_add (p m) (q m) = (real_of_num 0))} /\
          (!m.
               ~(real_add (p m) (q m) = (real_of_num 0))
               ==> FINITE {i | ~(m i = 0)}) [37]
        by MIZ3_HOL_BRANCHES [] 3 (REPEAT STRIP_TAC),8,15,25;
      ratpoly p ==> ratpoly q ==> ratpoly (\m. real_add (p m) (q m)) [38]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ratpoly]),37;
      ratpoly (\m. real_add (p m) (q m)) [39]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),7,5,38;
      !xs.
          real_add (poly_eval p xs) (poly_eval q xs) =
          poly_eval (\m. real_add (p m) (q m)) xs [40]
      proof
        let xs be num->real;
        (!m. rational (q m)) /\
        FINITE {m | ~(q m = (real_of_num 0))} /\
        (!m. ~(q m = (real_of_num 0)) ==> FINITE {i | ~(m i = 0)})
        ==> (!m. rational (p m)) /\
            FINITE {m | ~(p m = (real_of_num 0))} /\
            (!m. ~(p m = (real_of_num 0)) ==> FINITE {i | ~(m i = 0)})
        ==> FINITE
            {m | m IN (:num->num) /\
                 ~(real_mul (p m)
                   (product (:num) (\i. real_pow (xs i) (m i))) =
                   (real_of_num 0))} /\
            FINITE
            {m | m IN (:num->num) /\
                 ~(real_mul (q m)
                   (product (:num) (\i. real_pow (xs i) (m i))) =
                   (real_of_num 0))} [41]
        proof
          assume (!m. rational (q m)) /\
                 FINITE {m | ~(q m = (real_of_num 0))} /\
                 (!m.
                      ~(q m = (real_of_num 0))
                      ==> FINITE {i | ~(m i = 0)}) [42];
          assume (!m. rational (p m)) /\
                 FINITE {m | ~(p m = (real_of_num 0))} /\
                 (!m.
                      ~(p m = (real_of_num 0))
                      ==> FINITE {i | ~(m i = 0)}) [43];
          FINITE
          {m | m IN {y | ~(p y = (real_of_num 0))} /\
               ~(product (:num) (\i. real_pow (xs i) (m i)) =
                 (real_of_num 0))} /\
          FINITE
          {m | m IN {y | ~(q y = (real_of_num 0))} /\
               ~(product (:num) (\i. real_pow (xs i) (m i)) =
                 (real_of_num 0))} [44]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [FINITE_RESTRICT]),43,42;
          FINITE
          {m | ~(p m = (real_of_num 0)) /\
               ~(product (:num) (\i. real_pow (xs i) (m i)) =
                 (real_of_num 0))} /\
          FINITE
          {m | ~(q m = (real_of_num 0)) /\
               ~(product (:num) (\i. real_pow (xs i) (m i)) =
                 (real_of_num 0))} [45]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC
  [SET_RULE (parse_term "{x | P x /\\ Q x} = {x | x IN {y | P y} /\\ Q x}")]),43,42,44;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_ENTIRE; IN_UNIV; DE_MORGAN_THM]),43,42,45;
        FINITE
        {m | m IN (:num->num) /\
             ~(real_mul (p m)
               (product (:num) (\i. real_pow (xs i) (m i))) =
               (real_of_num 0))} /\
        FINITE
        {m | m IN (:num->num) /\
             ~(real_mul (q m)
               (product (:num) (\i. real_pow (xs i) (m i))) =
               (real_of_num 0))} [46]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [ratpoly])),7,5,41;
        sum (:num->num)
        (\m.
             real_add
             (real_mul (p m)
             (product (:num) (\i. real_pow (xs i) (m i))))
             (real_mul (q m)
             (product (:num) (\i. real_pow (xs i) (m i))))) =
        real_add
        (sum (:num->num)
        (\m.
             real_mul (p m)
             (product (:num) (\i. real_pow (xs i) (m i)))))
        (sum (:num->num)
        (\m.
             real_mul (q m)
             (product (:num) (\i. real_pow (xs i) (m i))))) [47]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC SUM_ADD_GEN),7,5,46;
        real_add
        (sum (:num->num)
        (\m.
             real_mul (p m)
             (product (:num) (\i. real_pow (xs i) (m i)))))
        (sum (:num->num)
        (\m.
             real_mul (q m)
             (product (:num) (\i. real_pow (xs i) (m i))))) =
        sum (:num->num)
        (\m.
             real_add
             (real_mul (p m)
             (product (:num) (\i. real_pow (xs i) (m i))))
             (real_mul (q m)
             (product (:num) (\i. real_pow (xs i) (m i))))) [48]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC SYM_CONV),7,5,47;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [poly_eval; REAL_ADD_RDISTRIB]),7,5,48;
      ratpoly (\m. real_add (p m) (q m)) /\
      (!xs.
           real_add (poly_eval p xs) (poly_eval q xs) =
           poly_eval (\m. real_add (p m) (q m)) xs) [49]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),7,5,39,40;
      ?r.
          ratpoly r /\
          (!xs.
               real_add (poly_eval p xs) (poly_eval q xs) =
               poly_eval r xs) [50]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "\\m. (p:(num->num)->real) m + q m")),7,5,49;
      !r.
          ratpoly r /\
          (!xs.
               real_add (poly_eval p xs) (poly_eval q xs) =
               poly_eval r xs)
          ==> ratpoly r /\
              (!p1 p2.
                   real_add
                   (poly_eval p
                   (\i. EL i (CONS p1 (CONS p2 (list_of_set s)))))
                   (poly_eval q
                   (\i. EL i (CONS p1 (CONS p2 (list_of_set s))))) =
                   poly_eval r
                   (\i. EL i (CONS p1 (CONS p2 (list_of_set s))))) [51]
        by MIZ3_HOL_CONTEXT [""; ""] (SIMP_TAC []),7,5;
      (?r.
           ratpoly r /\
           (!xs.
                real_add (poly_eval p xs) (poly_eval q xs) =
                poly_eval r xs))
      ==> (?p'.
               ratpoly p' /\
               (!p1 p2.
                    real_add
                    (poly_eval p
                    (\i. EL i (CONS p1 (CONS p2 (list_of_set s)))))
                    (poly_eval q
                    (\i. EL i (CONS p1 (CONS p2 (list_of_set s))))) =
                    poly_eval p'
                    (\i. EL i (CONS p1 (CONS p2 (list_of_set s)))))) [52]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),7,5,51;
      ?p'.
          ratpoly p' /\
          (!p1 p2.
               real_add
               (poly_eval p
               (\i. EL i (CONS p1 (CONS p2 (list_of_set s)))))
               (poly_eval q
               (\i. EL i (CONS p1 (CONS p2 (list_of_set s))))) =
               poly_eval p'
               (\i. EL i (CONS p1 (CONS p2 (list_of_set s))))) [53] by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?r. ratpoly r /\\ !xs. poly_eval p xs + poly_eval q xs = poly_eval r xs")
  MP_TAC),7,5,50,52;
      (!p1 p2.
           f p1 p2 =
           poly_eval p (\i. EL i (CONS p1 (CONS p2 (list_of_set s)))))
      ==> (!p1 p2.
               g p1 p2 =
               poly_eval q
               (\i. EL i (CONS p1 (CONS p2 (list_of_set s)))))
      ==> (?p'.
               ratpoly p' /\
               (!p1 p2.
                    real_add
                    (poly_eval p
                    (\i. EL i (CONS p1 (CONS p2 (list_of_set s)))))
                    (poly_eval q
                    (\i. EL i (CONS p1 (CONS p2 (list_of_set s))))) =
                    poly_eval p'
                    (\i. EL i (CONS p1 (CONS p2 (list_of_set s)))))) [54]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (DISCH_THEN (K ALL_TAC))),7,5,53;
      (!x.
           (\(n,k). f n k) x =
           (\(x,y).
                poly_eval p
                (\i. EL i (CONS x (CONS y (list_of_set s)))))
           x)
      ==> (!x.
               (\(n,k). g n k) x =
               (\(x,y).
                    poly_eval q
                    (\i. EL i (CONS x (CONS y (list_of_set s)))))
               x)
      ==> (?p.
               ratpoly p /\
               (\(n,k). real_add (f n k) (g n k)) =
               (\(x,y).
                    poly_eval p
                    (\i. EL i (CONS x (CONS y (list_of_set s)))))) [55]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [FUN_EQ_THM; FORALL_PAIR_THM]),7,5,54;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [FUN_EQ_THM])))),7,6,5,4,55;
    (?p.
    ratpoly p /\
    (\(n,k). f n k) =
    (\(x,y). poly_eval p (\i. EL i (CONS x (CONS y (list_of_set s)))))) /\
    (?p.
    ratpoly p /\
    (\(n,k). g n k) =
    (\(x,y). poly_eval p (\i. EL i (CONS x (CONS y (list_of_set s))))))
    ==> (?p.
    ratpoly p /\
    (\(n,k). real_add (f n k) (g n k)) =
    (\(x,y). poly_eval p (\i. EL i (CONS x (CONS y (list_of_set s)))))) [56]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (CONJUNCTS_THEN2
     (X_CHOOSE_THEN (parse_term "p:(num->num)->real") STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN (parse_term "q:(num->num)->real") STRIP_ASSUME_TAC))),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ratpolyfun]),56;
qed by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "f:real->real->real";
  parse_term "g:real->real->real";
  parse_term "s:real->bool"]),2;
|miz}));;

let RATPOLYFUN_SUB = Miz3_inline.prove
 (`!p q s. ratpolyfun s (\(n,k). p n k) /\ ratpolyfun s (\(n,k). q n k)
           ==> ratpolyfun s (\(n,k). p n k - q n k)`,
  ("@binding:WZ/wz.ml:523:4:RATPOLYFUN_SUB:0", {miz|forall p q s.
    ratpolyfun s (\(n,k). p n k) /\ ratpolyfun s (\(n,k). q n k)
    ==> ratpolyfun s (\(n,k). p n k - q n k) by SIMP_TAC [real_sub; RATPOLYFUN_ADD; RATPOLYFUN_NEG];
|miz}));;

let RATPOLYFUN_MUL = prove
 (`!p q s. ratpolyfun s (\(n,k). p n k) /\ ratpolyfun s (\(n,k). q n k)
           ==> ratpolyfun s (\(n,k). p n k * q n k)`,
  MAP_EVERY X_GEN_TAC
   [`f:real->real->real`; `g:real->real->real`; `s:real->bool`] THEN
  REWRITE_TAC[ratpolyfun] THEN DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `p:(num->num)->real` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `q:(num->num)->real` STRIP_ASSUME_TAC)) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [FUN_EQ_THM])) THEN
  SIMP_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN REPEAT(DISCH_THEN(K ALL_TAC)) THEN
  SUBGOAL_THEN
   `?r. ratpoly r /\ !xs. poly_eval p xs * poly_eval q xs = poly_eval r xs`
  MP_TAC THENL [ALL_TAC; MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[]] THEN
  EXISTS_TAC `\m. sum {(k,l) | (\i. k i + l i) = m}
                      (\(k:num->num,l). p k * q l)` THEN
  CONJ_TAC THENL
   [REPEAT(POP_ASSUM MP_TAC) THEN REWRITE_TAC[ratpoly] THEN
    REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC RATIONAL_SUM THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
      ASM_SIMP_TAC[RATIONAL_CLOSED];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `IMAGE (\(k:num->num,l) i. k i + l i)
                        {k,l | ~(p k * q l = &0)}` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_IMAGE THEN REWRITE_TAC[REAL_ENTIRE] THEN
        REWRITE_TAC[SET_RULE
         `{k,l | ~(P k \/ Q l)} =
          {k,l | k IN {x | ~P x} /\ l IN {x | ~Q x}}`] THEN
        MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `m:num->num` THEN
        DISCH_THEN(MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[GSYM CONTRAPOS_THM]
          SUM_EQ_0)) THEN
        REWRITE_TAC[FORALL_IN_GSPEC; IN_IMAGE; EXISTS_PAIR_THM] THEN
        REWRITE_TAC[IN_ELIM_PAIR_THM] THEN SET_TAC[]];
      FIRST_ASSUM(MP_TAC o MATCH_MP
        (ONCE_REWRITE_RULE[GSYM CONTRAPOS_THM] SUM_EQ_0)) THEN
      REWRITE_TAC[FORALL_IN_GSPEC] THEN
      REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`k:num->num`; `l:num->num`] THEN
      REWRITE_TAC[DE_MORGAN_THM; REAL_ENTIRE] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[ADD_EQ_0; FINITE_UNION; SET_RULE
       `{x | ~(P x /\ Q x)} = {x | ~P x} UNION {x | ~Q x}`]];
    GEN_TAC THEN REWRITE_TAC[poly_eval] THEN
    GEN_REWRITE_TAC (LAND_CONV o BINOP_CONV) [GSYM SUM_SUPPORT] THEN
    REWRITE_TAC[GSYM SUM_RMUL] THEN REWRITE_TAC[GSYM SUM_LMUL] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) SUM_SUM_PRODUCT o lhand o snd) THEN
    REWRITE_TAC[support; IN_UNIV; NEUTRAL_REAL_ADD; IN_ELIM_THM] THEN
    ANTS_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[ratpoly]) THEN
      REWRITE_TAC[REAL_ENTIRE; IN_UNIV; DE_MORGAN_THM] THEN
      ONCE_REWRITE_TAC[SET_RULE
       `{x | P x /\ Q x} = {x | x IN {y | P y} /\ Q x}`] THEN
      ASM_SIMP_TAC[FINITE_RESTRICT];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`\(k:num->num,l) i. k i + l i`; `(:num->num)`]
     (ONCE_REWRITE_RULE[MESON[]
        `(!f g s t. P f g s t) <=> (!f t g s. P f g s t)`] SUM_GROUP)) THEN
    DISCH_THEN(fun th ->
     W(MP_TAC o PART_MATCH (rand o rand) th o lhand o snd)) THEN
    REWRITE_TAC[SUBSET_UNIV] THEN ANTS_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[IN] FINITE_PRODUCT_DEPENDENT) THEN
      REWRITE_TAC[REAL_ENTIRE; IN_UNIV; DE_MORGAN_THM] THEN
      ONCE_REWRITE_TAC[SET_RULE
       `(\x. P x /\ Q x) = {x | x IN {y | P y} /\ Q x}`] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ratpoly]) THEN
      ASM_SIMP_TAC[FINITE_RESTRICT];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `m:num->num` THEN
    REWRITE_TAC[IN_UNIV] THEN GEN_REWRITE_TAC RAND_CONV [GSYM SUM_SUPPORT] THEN
    REWRITE_TAC[support; IN_UNIV; NEUTRAL_REAL_ADD] THEN
    REWRITE_TAC[SET_RULE `{x | x IN {a,b | P a b} /\ Q x} =
      {a,b | P a b /\ Q(a,b)}`] THEN
    MATCH_MP_TAC(MESON[SUM_EQ]
     `s = t /\ (!x. x IN s ==> f x = g x) ==> sum s f = sum t g`) THEN
    REWRITE_TAC[FORALL_IN_GSPEC] THEN CONJ_TAC THENL
     [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
      MAP_EVERY X_GEN_TAC [`m1:num->num`; `m2:num->num`] THEN
      MATCH_MP_TAC(TAUT
       `(r ==> (p <=> q)) ==> (p /\ r <=> r /\ q)`) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[REAL_ENTIRE; DE_MORGAN_THM] THEN
      ASM_CASES_TAC `(p:(num->num)->real) m1 = &0` THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `(q:(num->num)->real) m2 = &0` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[GSYM DE_MORGAN_THM; GSYM REAL_ENTIRE; REAL_POW_ADD] THEN
      AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV;
      MAP_EVERY X_GEN_TAC [`m1:num->num`; `m2:num->num`] THEN
      REWRITE_TAC[REAL_ENTIRE; DE_MORGAN_THM] THEN STRIP_TAC THEN
      MATCH_MP_TAC(REAL_RING
       `z:real = x * y ==> (p * x) * q * y = (p * q) * z`) THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[REAL_POW_ADD]] THEN
    MATCH_MP_TAC PRODUCT_MUL_GEN THEN
    REWRITE_TAC[REAL_POW_EQ_1; SET_RULE
     `{i | i IN UNIV /\ ~(p i \/ q i)} = {i | i IN {j | ~q j} /\ ~p i}`] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ratpoly]) THEN
    ASM_SIMP_TAC[FINITE_RESTRICT]]);;

let RATPOLYFUN_POW = Miz3_inline.prove
 (`!p r s. ratpolyfun s (\(n,k). p n k)
           ==> ratpolyfun s (\(n,k). (p n k) pow r)`,
  ("@binding:WZ/wz.ml:626:4:RATPOLYFUN_POW:0", {miz|forall p r s.
    ratpolyfun s (\(n,k). p n k) ==> ratpolyfun s (\(n,k). p n k pow r)
proof
  let p be real->real->real;
  forall s r.
      ratpolyfun s (\(n,k). p n k) ==> ratpolyfun s (\(n,k). p n k pow r) [sufficient]
  proof
    let s be real->bool;
    ratpolyfun s (\(n,k). p n k)
    ==> (forall r. ratpolyfun s (\(n,k). p n k pow r)) [sufficient2]
    proof
      assume ratpolyfun s (\(n,k). p n k) [hyp];
      ratpolyfun s (\(n,k). p n k pow 0) [base] by SIMP_TAC [real_pow; RATPOLYFUN_CONST; RATIONAL_CLOSED];
      now [step]
        let r be num;
        assume ratpolyfun s (\(n,k). p n k pow r) [hyp2];
        thus ratpolyfun s (\(n,k). p n k pow SUC r) by (SIMP_TAC [real_pow; RATPOLYFUN_CONST; RATIONAL_CLOSED] THEN ASM_SIMP_TAC [RATPOLYFUN_MUL]), hyp, hyp2;
      end;
    qed by INDUCT_TAC, base, step;
  qed by REWRITE_TAC [RIGHT_FORALL_IMP_THM], sufficient2;
qed by ONCE_REWRITE_TAC [SWAP_FORALL_THM], sufficient;
|miz}));;

let RATPOLYFUN_TAC =
  REPEAT((MATCH_MP_TAC RATPOLYFUN_NEG) ORELSE
         (MATCH_MP_TAC RATPOLYFUN_POW) ORELSE
         (MATCH_MP_TAC RATPOLYFUN_ADD THEN CONJ_TAC) ORELSE
         (MATCH_MP_TAC RATPOLYFUN_SUB THEN CONJ_TAC) ORELSE
         (MATCH_MP_TAC RATPOLYFUN_MUL THEN CONJ_TAC)) THEN
  REWRITE_TAC[RATPOLYFUN_VAR] THEN
  ((MATCH_MP_TAC RATPOLYFUN_PARAMETER THEN
    REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; IN_INSERT] THEN
    NO_TAC) ORELSE
   (MATCH_MP_TAC RATPOLYFUN_CONST THEN
    ASM_SIMP_TAC[RATIONAL_CLOSED]));;

(* ------------------------------------------------------------------------- *)
(* The magical set avoiding all rational algebraic varieties.                *)
(* ------------------------------------------------------------------------- *)

let ratty = new_definition
 `ratty s t <=> ?p. ratpolyfun s p /\ p t = &0 /\ ~(!w. p w = &0)`;;

let magical_set = new_definition
 `magical_set s =
        INTERS { {z | ~((FST p)(FST(SND p) + Re z,SND(SND p) + Im z) = &0)} |
                 p IN (ratpolyfun s DELETE (\x. &0)) CROSS
                      (integer CROSS integer)}`;;

let IN_MAGICAL_SET_IMP_NOT_RATTY = Miz3_inline.prove
 (`!s d e n k. integer k /\ complex(d,e) IN magical_set s
             ==> ~ratty s (&n + d,k + e)`,
  ("@binding:WZ/wz.ml:660:4:IN_MAGICAL_SET_IMP_NOT_RATTY:0", {miz|forall s d e n k.
    integer k /\ complex (d,e) IN magical_set s
    ==> ~ratty s (&n + d,k + e)
proof
  let s be real->bool;
  let d e be real;
  let n be num;
  let k be real;
  assume integer k /\ complex (d,e) IN magical_set s [hyp];
  integer k [part] by MESON_TAC, hyp;
  complex (d,e) IN magical_set s [part2] by MESON_TAC, hyp;
  now [sufficient5]
    let p be real#real->real;
    thus (forall p1 p2.
         p IN ratpolyfun s DELETE (\x. &0) /\
         p1 IN integer /\
         p2 IN integer
         ==> ~(p (p1 + Re (complex (d,e)),p2 + Im (complex (d,e))) = &0))
    ==> ~(ratpolyfun s p /\ p (&n + d,k + e) = &0 /\ ~(forall w. p w = &0))
    proof
      ratpolyfun s p /\ p (&n + d,k + e) = &0 /\ ~(forall w. p w = &0)
      ==> ~(ratpolyfun s p /\ ~(p = (\x. &0))
            ==> ~(p (&n + Re (complex (d,e)),k + Im (complex (d,e))) = &0)) [sufficient10]
      proof
        assume ratpolyfun s p /\ p (&n + d,k + e) = &0 /\ ~(forall w. p w = &0) [hyp2];
        ratpolyfun s p [part3] by MESON_TAC, hyp2;
        p (&n + d,k + e) = &0 [part4] by MESON_TAC, hyp2;
        ~(forall w. p w = &0) [part5] by MESON_TAC, hyp2;
      qed by ASM_REWRITE_TAC [FUN_EQ_THM; IM; RE], part3, part4, part5;
      ~ ~(ratpolyfun s p /\ p (&n + d,k + e) = &0 /\ ~(forall w. p w = &0))
      ==> ~(ratpolyfun s p /\ ~(p = (\x. &0))
            ==> ~(p (&n + Re (complex (d,e)),k + Im (complex (d,e))) = &0)) [sufficient9] by REWRITE_TAC [], sufficient10;
      (ratpolyfun s p /\ ~(p = (\x. &0))
       ==> ~(p (&n + Re (complex (d,e)),k + Im (complex (d,e))) = &0))
      ==> ~(ratpolyfun s p /\ p (&n + d,k + e) = &0 /\ ~(forall w. p w = &0)) [sufficient8] by ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM], sufficient9;
      ((p IN ratpolyfun s /\ ~(p = (\x. &0))) /\
       &n IN integer /\
       k IN integer
       ==> ~(p (&n + Re (complex (d,e)),k + Im (complex (d,e))) = &0))
      ==> ~(ratpolyfun s p /\ p (&n + d,k + e) = &0 /\ ~(forall w. p w = &0)) [sufficient7] by ASM_SIMP_TAC [IN; INTEGER_CLOSED], part, sufficient8;
      (p IN ratpolyfun s DELETE (\x. &0) /\ &n IN integer /\ k IN integer
       ==> ~(p (&n + Re (complex (d,e)),k + Im (complex (d,e))) = &0))
      ==> ~(ratpolyfun s p /\ p (&n + d,k + e) = &0 /\ ~(forall w. p w = &0)) [sufficient6] by REWRITE_TAC [IN_DELETE], sufficient7;
    qed by DISCH_THEN ((o) MP_TAC (SPECL [`&n:real`; `k:real`])), part, sufficient6;
  end;
  forall p1.
      (forall p1' p2.
           p1 IN ratpolyfun s DELETE (\x. &0) /\
           p1' IN integer /\
           p2 IN integer
           ==> ~(p1 (p1' + Re (complex (d,e)),p2 + Im (complex (d,e))) =
                 &0))
      ==> ~(ratpolyfun s p1 /\
            p1 (&n + d,k + e) = &0 /\
            ~(forall w. p1 w = &0)) [sufficient4] by X_GEN_TAC `p:real#real->real`, part, sufficient5;
  (forall p1 p1' p2.
       p1 IN ratpolyfun s DELETE (\x. &0) /\
       p1' IN integer /\
       p2 IN integer
       ==> ~(p1 (p1' + Re (complex (d,e)),p2 + Im (complex (d,e))) = &0))
  ==> (forall p.
           ~(ratpolyfun s p /\
             p (&n + d,k + e) = &0 /\
             ~(forall w. p w = &0))) [sufficient3] by MATCH_MP_TAC MONO_FORALL, sufficient4;
  (forall p1 p1' p2.
       p1 IN ratpolyfun s DELETE (\x. &0) /\
       p1' IN integer /\
       p2 IN integer
       ==> ~(p1 (p1' + Re (complex (d,e)),p2 + Im (complex (d,e))) = &0))
  ==> ~ratty s (&n + d,k + e) [sufficient2] by REWRITE_TAC [ratty; NOT_EXISTS_THM], sufficient3;
  complex (d,e) IN
  INTERS
  {{z | ~(FST p (FST (SND p) + Re z,SND (SND p) + Im z) = &0)} | p IN
                                                                 (ratpolyfun
                                                                  s DELETE
                                                                  (\x.
                                                                      &0)) CROSS
                                                                 integer CROSS
                                                                 integer}
  ==> ~ratty s (&n + d,k + e) [sufficient] by REWRITE_TAC [INTERS_GSPEC; IN_ELIM_THM; FORALL_PAIR_THM; IN_CROSS], sufficient2;
qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [magical_set])), part, part2, sufficient;
|miz}));;

let DENSE_MAGICAL_SET = Miz3_inline.prove
 (`closure (magical_set s) = (:complex)`,
  ("@binding:WZ/wz.ml:673:4:DENSE_MAGICAL_SET:0", {miz|parameter s be real->bool;
closure (magical_set s) = (:real^2)
proof
  COUNTABLE
  {(:real^2) DIFF t | t IN
                      {{z | ~(FST p
                              (FST (SND p) + Re z,SND (SND p) + Im z) =
                              &0)} | p IN
                                     (ratpolyfun s DELETE (\x. &0)) CROSS
                                     integer CROSS
                                     integer}} /\
  (forall s'.
       s' IN
       {(:real^2) DIFF t | t IN
                           {{z | ~(FST p
                                   (FST (SND p) + Re z,
                                    SND (SND p) + Im z) =
                                   &0)} | p IN
                                          (ratpolyfun s DELETE (\x. &0)) CROSS
                                          integer CROSS
                                          integer}}
       ==> interior (closure s') = {}) [sufficient5]
  proof
    thus COUNTABLE
    {(:real^2) DIFF t | t IN
                        {{z | ~(FST p
                                (FST (SND p) + Re z,SND (SND p) + Im z) =
                                &0)} | p IN
                                       (ratpolyfun s DELETE (\x. &0)) CROSS
                                       integer CROSS
                                       integer}}
    proof
      COUNTABLE (ratpolyfun s DELETE (\x. &0)) /\
      COUNTABLE (integer CROSS integer) [sufficient41] by SIMP_TAC
        [COUNTABLE_CROSS;
        COUNTABLE_INTEGER;
        COUNTABLE_RATPOLYFUN;
        COUNTABLE_DELETE];
      COUNTABLE ((ratpolyfun s DELETE (\x. &0)) CROSS integer CROSS integer) [sufficient40] by MATCH_MP_TAC COUNTABLE_CROSS, sufficient41;
      COUNTABLE
      (IMAGE
       (\p. {z | ~(FST p (FST (SND p) + Re z,SND (SND p) + Im z) = &0)})
      ((ratpolyfun s DELETE (\x. &0)) CROSS integer CROSS integer)) [sufficient39] by MATCH_MP_TAC COUNTABLE_IMAGE, sufficient40;
      COUNTABLE
      (IMAGE (\t. (:real^2) DIFF t)
      (IMAGE
       (\p. {z | ~(FST p (FST (SND p) + Re z,SND (SND p) + Im z) = &0)})
      ((ratpolyfun s DELETE (\x. &0)) CROSS integer CROSS integer))) [sufficient38] by MATCH_MP_TAC COUNTABLE_IMAGE, sufficient39;
    qed by REWRITE_TAC [SIMPLE_IMAGE], sufficient38;
    thus forall s'.
        s' IN
        {(:real^2) DIFF t | t IN
                            {{z | ~(FST p
                                    (FST (SND p) + Re z,SND (SND p) + Im z) =
                                    &0)} | p IN
                                           (ratpolyfun s DELETE (\x. &0)) CROSS
                                           integer CROSS
                                           integer}}
        ==> interior (closure s') = {}
    proof
      now [sufficient8]
        let p be real#real->real;
        let n k be real;
        thus (p IN ratpolyfun s /\ ~(p = (\x. &0))) /\ n IN integer /\ k IN integer
        ==> interior (closure {x | p (n + Re x,k + Im x) = &0}) = {}
        proof
          (ratpolyfun s p /\ ~(p = (\x. &0))) /\ integer n /\ integer k
          ==> interior (closure {x | p (n + Re x,k + Im x) = &0}) = {} [sufficient9]
          proof
            assume (ratpolyfun s p /\ ~(p = (\x. &0))) /\ integer n /\ integer k [hyp];
            ratpolyfun s p [part] by MESON_TAC, hyp;
            ~(p = (\x. &0)) [part2] by MESON_TAC, hyp;
            integer n [part3] by MESON_TAC, hyp;
            integer k [part4] by MESON_TAC, hyp;
            set q = \z. p (n + Re z,k + Im z) [definition];
            (\z. p (n + Re z,k + Im z)) = q [fold] by SYM, definition;
            real_polynomial_function q [fact]
            proof
              q = (\z. p (Re z,Im z)) o (\z. complex (n,k) + z) [first] by (EXPAND_TAC "q" THEN REWRITE_TAC [o_DEF; FUN_EQ_THM; RE; IM; RE_ADD; IM_ADD]), part, part2, part3, part4, fold;
              real_polynomial_function
              ((\z. p (Re z,Im z)) o (\z. complex (n,k) + z)) [second]
              proof
                now [sufficient19]
                  let q be (num->num)->real;
                  assume ratpoly q [hyp3];
                  assume p = (\(x,y). poly_eval q (\i. EL i (CONS x (CONS y (list_of_set s))))) [hyp4];
                  thus real_polynomial_function (\z. p (Re z,Im z))
                  proof
                    now [sufficient24]
                      assume (forall m. rational (q m)) /\
                      FINITE {m | ~(q m = &0)} /\
                      (forall m. ~(q m = &0) ==> FINITE {i | ~(m i = 0)}) [hyp5];
                      thus FINITE {m | ~(q m = &0)} /\
                      (forall a.
                           a IN {m | ~(q m = &0)}
                           ==> real_polynomial_function
                               (\z.
                                    (\x.
                                         q x *
                                         product {i | ~(x i = 0)}
                                         (\x'.
                                              EL x'
                                              (CONS (Re z) (CONS (Im z) (list_of_set s))) pow
                                              x x'))
                                    a))
                      proof
                        now [sufficient26]
                          let m be num->num;
                          thus m IN {m | ~(q m = &0)}
                          ==> real_polynomial_function
                              (\z.
                                   q m *
                                   product {i | ~(m i = 0)}
                                   (\x. EL x (CONS (Re z) (CONS (Im z) (list_of_set s))) pow m x))
                          proof
                            ~(q m = &0)
                            ==> real_polynomial_function
                                (\z.
                                     q m *
                                     product {i | ~(m i = 0)}
                                     (\x. EL x (CONS (Re z) (CONS (Im z) (list_of_set s))) pow m x)) [sufficient27]
                            proof
                              assume ~(q m = &0) [hyp6];
                              now [sufficient32]
                                let i be num;
                                thus ~(m i = 0)
                                ==> real_polynomial_function
                                    (\z. EL i (CONS (Re z) (CONS (Im z) (list_of_set s))) pow m i)
                                proof
                                  assume ~(m i = 0) [hyp7];
                                  ((real_polynomial_function :(real^2->real)->bool)
                                   (\z. EL 0 (CONS (z$1) (CONS (z$2) (list_of_set s))))
                                   ==> (real_polynomial_function :(real^2->real)->bool)
                                       (\z. EL 0 (CONS (z$2) (list_of_set s)))) /\
                                  (forall j.
                                       ((real_polynomial_function :(real^2->real)->bool)
                                        (\z. EL j (CONS (z$1) (CONS (z$2) (list_of_set s))))
                                        ==> (real_polynomial_function :(real^2->real)->bool)
                                            (\z. EL j (CONS (z$2) (list_of_set s))))
                                       ==> (real_polynomial_function :(real^2->real)->bool)
                                           (\z. EL (SUC j) (CONS (z$1) (CONS (z$2) (list_of_set s))))
                                       ==> (real_polynomial_function :(real^2->real)->bool)
                                           (\z. EL (SUC j) (CONS (z$2) (list_of_set s)))) [sufficient37] by SIMP_TAC [real_polynomial_function_RULES; DIMINDEX_2; ARITH; EL; HD; TL];
                                  forall j.
                                      (real_polynomial_function :(real^2->real)->bool)
                                      (\z. EL j (CONS (z$1) (CONS (z$2) (list_of_set s))))
                                      ==> (real_polynomial_function :(real^2->real)->bool)
                                          (\z. EL j (CONS (z$2) (list_of_set s))) [sufficient36] by MATCH_MP_TAC num_INDUCTION, sufficient37;
                                  real_polynomial_function
                                  (\z. EL 0 (CONS (Re z) (CONS (Im z) (list_of_set s)))) /\
                                  (forall j.
                                       real_polynomial_function
                                       (\z. EL j (CONS (Re z) (CONS (Im z) (list_of_set s))))
                                       ==> real_polynomial_function
                                           (\z. EL (SUC j) (CONS (Re z) (CONS (Im z) (list_of_set s))))) [sufficient35] by SIMP_TAC
                                    [RE_DEF;
                                    real_polynomial_function_RULES;
                                    DIMINDEX_2;
                                    ARITH;
                                    EL;
                                    HD;
                                    TL;
                                    IM_DEF], part2, part3, part4, fold, hyp5, hyp6, hyp7, sufficient36;
                                  forall j.
                                      real_polynomial_function
                                      (\z. EL j (CONS (Re z) (CONS (Im z) (list_of_set s)))) [sufficient34] by MATCH_MP_TAC num_INDUCTION, sufficient35;
                                  real_polynomial_function
                                  (\z. EL i (CONS (Re z) (CONS (Im z) (list_of_set s)))) [sufficient33] by SPEC_TAC (`i:num`, `j:num`), part2, part3, part4, fold, hyp5, hyp6, hyp7, sufficient34;
                                qed by MATCH_MP_TAC REAL_POLYNOMIAL_FUNCTION_POW, sufficient33;
                              end;
                              forall a.
                                  ~(m a = 0)
                                  ==> real_polynomial_function
                                      (\z. EL a (CONS (Re z) (CONS (Im z) (list_of_set s))) pow m a) [sufficient31] by X_GEN_TAC `i:num`, part2, part3, part4, fold, hyp5, hyp6, sufficient32;
                              FINITE {i | ~(m i = 0)} /\
                              (forall a.
                                   a IN {i | ~(m i = 0)}
                                   ==> real_polynomial_function
                                       (\z.
                                            (\x.
                                                 EL x (CONS (Re z) (CONS (Im z) (list_of_set s))) pow
                                                 m x)
                                            a)) [sufficient30] by ASM_SIMP_TAC [IN_ELIM_THM], part2, part3, part4, fold, hyp5, hyp6, sufficient31;
                              real_polynomial_function
                              (\z.
                                   product {i | ~(m i = 0)}
                                   (\x. EL x (CONS (Re z) (CONS (Im z) (list_of_set s))) pow m x)) [sufficient29] by MATCH_MP_TAC REAL_POLYNOMIAL_FUNCTION_PRODUCT, sufficient30;
                              (real_polynomial_function :(real^2->real)->bool) (\z. q m) /\
                              (real_polynomial_function :(real^2->real)->bool)
                              (\z.
                                   product {i | ~(m i = 0)}
                                   (\x. EL x (CONS (Re z) (CONS (Im z) (list_of_set s))) pow m x)) [sufficient28] by REWRITE_TAC [real_polynomial_function_RULES], sufficient29;
                            qed by MATCH_MP_TAC REAL_POLYNOMIAL_FUNCTION_MUL, sufficient28;
                          qed by REWRITE_TAC [IN_ELIM_THM], sufficient27;
                        end;
                        forall a.
                            a IN {m | ~(q m = &0)}
                            ==> real_polynomial_function
                                (\z.
                                     q a *
                                     product {i | ~(a i = 0)}
                                     (\x.
                                          EL x (CONS (Re z) (CONS (Im z) (list_of_set s))) pow
                                          a x)) [sufficient25] by X_GEN_TAC `m:num->num`, part2, part3, part4, fold, hyp5, sufficient26;
                      qed by ASM_REWRITE_TAC [], part2, part3, part4, fold, hyp5, sufficient25;
                    end;
                    FINITE {m | ~(q m = &0)} /\
                    (forall a.
                         a IN {m | ~(q m = &0)}
                         ==> real_polynomial_function
                             (\z.
                                  (\x.
                                       q x *
                                       product {i | ~(x i = 0)}
                                       (\x'.
                                            EL x'
                                            (CONS (Re z) (CONS (Im z) (list_of_set s))) pow
                                            x x'))
                                  a)) [sufficient23] by RULE_ASSUM_TAC (REWRITE_RULE [ratpoly]), part2, part3, part4, fold, hyp3, sufficient24;
                    real_polynomial_function
                    (\z.
                         sum {m | ~(q m = &0)}
                         (\x.
                              q x *
                              product {i | ~(x i = 0)}
                              (\x'.
                                   EL x' (CONS (Re z) (CONS (Im z) (list_of_set s))) pow
                                   x x'))) [sufficient22] by MATCH_MP_TAC REAL_POLYNOMIAL_FUNCTION_SUM, sufficient23;
                    real_polynomial_function
                    (\z.
                         poly_eval q (\i. EL i (CONS (Re z) (CONS (Im z) (list_of_set s))))) [sufficient21] by ASM_SIMP_TAC [POLY_EVAL_RATPOLY], part2, part3, part4, fold, hyp3, sufficient22;
                    real_polynomial_function
                    (\z.
                         (\(x,y). poly_eval q (\i. EL i (CONS x (CONS y (list_of_set s)))))
                         (Re z,Im z)) [sufficient20] by REWRITE_TAC [], sufficient21;
                  qed by FIRST_X_ASSUM SUBST1_TAC, part2, part3, part4, fold, hyp3, hyp4, sufficient20;
                end;
                (exists p'.
                     ratpoly p' /\
                     p =
                     (\(x,y).
                          poly_eval p' (\i. EL i (CONS x (CONS y (list_of_set s))))))
                ==> real_polynomial_function (\z. p (Re z,Im z)) [sufficient18] by DISCH_THEN (X_CHOOSE_THEN `q:(num->num)->real` STRIP_ASSUME_TAC), part2, part3, part4, fold, sufficient19;
                real_polynomial_function (\z. p (Re z,Im z)) [sufficient17] by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [ratpolyfun])), part, part2, part3, part4, fold, sufficient18;
                vector_polynomial_function (\z. complex (n,k) + z) /\
                real_polynomial_function (\z. p (Re z,Im z)) [sufficient16] by SIMP_TAC
                  [VECTOR_POLYNOMIAL_FUNCTION_ADD;
                  VECTOR_POLYNOMIAL_FUNCTION_ID;
                  VECTOR_POLYNOMIAL_FUNCTION_CONST], part, part2, part3, part4, fold, sufficient17;
              qed by MATCH_MP_TAC REAL_VECTOR_POLYNOMIAL_FUNCTION_o, sufficient16;
            qed by SUBGOAL_THEN
              `q:complex->real = (\z. p(Re z,Im z)) o (\z. complex(n,k) + z)`
              SUBST1_TAC, part, part2, part3, part4, fold, first, second;
            (forall x. p (n + Re x,k + Im x) = &0)
            ==> (forall p1 p2. p (p1,p2) = &0) [sufficient13]
            proof
              assume forall x. p (n + Re x,k + Im x) = &0 [hyp2];
              now [sufficient14]
                let x y be real;
                thus p (x,y) = &0
                proof
                  p (n + Re (complex (x - n,y - k)),k + Im (complex (x - n,y - k))) = &0 [fact2] by SPEC `complex(x - n,y - k)`, hyp2;
                  p (n + Re (complex (x - n,y - k)),k + Im (complex (x - n,y - k))) = &0
                  ==> p (x,y) = &0 [sufficient15] by REWRITE_TAC [RE; IM; REAL_SUB_ADD2];
                qed by MATCH_MP_TAC, sufficient15, fact2;
              end;
            qed by MAP_EVERY X_GEN_TAC [`x:real`; `y:real`], part, part3, part4, fold, fact, hyp2, sufficient14;
            ~(p = (\x. &0)) ==> ~(forall x. p (n + Re x,k + Im x) = &0) [sufficient12] by REWRITE_TAC [CONTRAPOS_THM; FORALL_PAIR_THM; FUN_EQ_THM], sufficient13;
            ~(forall x. p (n + Re x,k + Im x) = &0) [sufficient11] by MATCH_MP_TAC, sufficient12, part2;
            real_polynomial_function (\x. p (n + Re x,k + Im x)) /\
            ~(forall x. p (n + Re x,k + Im x) = &0) [sufficient10] by ASM_REWRITE_TAC [], part, part2, part3, part4, fold, fact, sufficient11;
          qed by MATCH_MP_TAC NOWHERE_DENSE_ALGEBRAIC_VARIETY, sufficient10;
        qed by REWRITE_TAC [IN], sufficient9;
      end;
      forall p1 p1' p2.
          (p1 IN ratpolyfun s /\ ~(p1 = (\x. &0))) /\
          p1' IN integer /\
          p2 IN integer
          ==> interior (closure {x | p1 (p1' + Re x,p2 + Im x) = &0}) = {} [sufficient7] by MAP_EVERY X_GEN_TAC
        [`p:real#real->real`; `n:real`; `k:real`], sufficient8;
      forall p.
          p IN (ratpolyfun s DELETE (\x. &0)) CROSS integer CROSS integer
          ==> interior
              (closure
              {x | FST p (FST (SND p) + Re x,SND (SND p) + Im x) = &0}) =
              {} [sufficient6] by REWRITE_TAC [FORALL_PAIR_THM; IN_CROSS; IN_DELETE], sufficient7;
    qed by REWRITE_TAC
      [FORALL_IN_GSPEC; SET_RULE `UNIV DIFF {z | ~P z} = {x | P x}`], sufficient6;
  end;
  interior
  (UNIONS
  {(:real^2) DIFF t | t IN
                      {{z | ~(FST p
                              (FST (SND p) + Re z,SND (SND p) + Im z) =
                              &0)} | p IN
                                     (ratpolyfun s DELETE (\x. &0)) CROSS
                                     integer CROSS
                                     integer}}) =
  {} [sufficient4] by MATCH_MP_TAC NOWHERE_DENSE_COUNTABLE_UNIONS, sufficient5;
  interior
  ((:real^2) DIFF
   ((:real^2) DIFF
    UNIONS
    {(:real^2) DIFF t | t IN
                        {{z | ~(FST p
                                (FST (SND p) + Re z,SND (SND p) + Im z) =
                                &0)} | p IN
                                       (ratpolyfun s DELETE (\x. &0)) CROSS
                                       integer CROSS
                                       integer}})) =
  {} [sufficient3] by REWRITE_TAC [SET_RULE `UNIV DIFF (UNIV DIFF s) = s`], sufficient4;
  interior ((:real^2) DIFF magical_set s) = {} [sufficient2] by REWRITE_TAC [magical_set; INTERS_UNIONS], sufficient3;
  (:real^2) DIFF closure (magical_set s) = {} [sufficient] by REWRITE_TAC [GSYM INTERIOR_COMPLEMENT], sufficient2;
qed by REWRITE_TAC [SET_RULE `s = UNIV <=> UNIV DIFF s = {}`], sufficient;
|miz}));;

let APPROACHABLE_WITHIN_AUGMENTED_MAGICAL_SET = Miz3_inline.prove
 (`!p s. open s /\ Cx(&0) limit_point_of s
       ==> ~trivial_limit (at(Cx(&0)) within (s INTER magical_set p))`,
  ("@binding:WZ/wz.ml:728:4:APPROACHABLE_WITHIN_AUGMENTED_MAGICAL_SET:0", {miz|forall p s.
    open s /\ Cx (&0) limit_point_of s
    ==> ~trivial_limit (at (Cx (&0)) within s INTER magical_set p)
proof
  forall p s.
      open s /\ Cx (&0) IN closure (s DELETE Cx (&0))
      ==> Cx (&0) IN closure (s DELETE Cx (&0) INTER magical_set p) [sufficient2] by ASM_SIMP_TAC
    [CLOSURE_OPEN_INTER_SUPERSET; DENSE_MAGICAL_SET; SUBSET_UNIV; OPEN_DELETE];
  forall p s.
      open s /\ Cx (&0) IN closure (s DELETE Cx (&0))
      ==> Cx (&0) IN closure ((s INTER magical_set p) DELETE Cx (&0)) [sufficient] by REWRITE_TAC
    [SET_RULE `(s INTER t) DELETE a = (s DELETE a) INTER t`], sufficient2;
qed by REWRITE_TAC [TRIVIAL_LIMIT_WITHIN; GSYM IN_CLOSURE_DELETE], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The key theorem supporting the WZ method.                                 *)
(* ------------------------------------------------------------------------- *)

let ZEILBERGER_GEN = prove
 (`!P e f h ff hh p q s.
        open s /\ Cx(&0) limit_point_of (s INTER {z | &0 < Re z}) /\
        ((!n. FINITE {k | ~(f n k = &0)}) /\
         (!n. FINITE {k | ~(h n k = &0)})) /\
        ((!n k. P n ==> (ff ---> f n k) (at(complex(&n,&k)) within
                                         { complex(&n,&k) + x | x IN s})) /\
         (!n k. P n ==> (hh ---> h n k) (at(complex(&n,&k))
                                    within { complex(&n,&k) + x | x IN s}))) /\
        (ratpolyfun e p /\ ratpolyfun e q) /\
        (!n. P n ==> ~(q(&n,&0) = &0)) /\
        (!n k. ~ratty e (n,k) /\ &0 < n
               ==> hh(complex(n,k)) =
                   p(n,k + &1) / q(n,k + &1) * ff(complex(n,k + &1)) -
                   p(n,k) / q(n,k) * ff(complex(n,k)))
        ==> !n. P n
                ==> sum (:num) (\k. h n k) = --(p(&n,&0) / q(&n,&0) * f n 0)`,
  let lemma = prove
   (`(f ---> l) (at a within {a + z | z IN s}) <=>
     ((\w. f(a + w)) ---> l) (at (Cx(&0)) within s)`,
    REWRITE_TAC[REALLIM_WITHIN] THEN
    REWRITE_TAC[IMP_CONJ; FORALL_IN_GSPEC] THEN
    REWRITE_TAC[dist; COMPLEX_SUB_RZERO; VECTOR_ARITH
     `(a + z) - a:complex = z`]) in
  REWRITE_TAC[lemma] THEN REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `n:num`)) THEN
  ASM_REWRITE_TAC[] THEN UNDISCH_THEN `(P:num->bool) n` (K ALL_TAC) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?m.  ~(q(&n,&m + &1) = &0) /\
          (!k. ~(f n k = &0) ==> k < m) /\
          (!k. ~(h n k = &0) ==> k < m)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `FINITE {k | ~((f:num->num->real) n k = &0)} /\
      FINITE {k | ~((h:num->num->real) n k = &0)}`
    MP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `FINITE {k | (q:real#real->real)(&n,&k) = &0}`
    MP_TAC THENL
     [REWRITE_TAC[SET_RULE
       `{k | (q:real#real->real)(&n,&k) = &0} =
        {k | &k IN {x | (q:real#real->real)(&n,x) = &0}}`] THEN
      MATCH_MP_TAC FINITE_IMAGE_INJ THEN REWRITE_TAC[REAL_OF_NUM_EQ] THEN
      W(MP_TAC o PART_MATCH (lhs o rand)
        POLYNOMIAL_FUNCTION_FINITE_ROOTS o snd) THEN
      ANTS_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
      UNDISCH_TAC `ratpolyfun e q` THEN
      REWRITE_TAC[ratpolyfun; LEFT_IMP_EXISTS_THM] THEN
      X_GEN_TAC `s:(num->num)->real` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[POLY_EVAL_RATPOLY] THEN
      MATCH_MP_TAC POLYNOMIAL_FUNCTION_SUM THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ratpoly]) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; REAL_MUL_ASSOC] THEN
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC POLYNOMIAL_FUNCTION_MUL THEN
      REWRITE_TAC[POLYNOMIAL_FUNCTION_CONST] THEN
      MATCH_MP_TAC POLYNOMIAL_FUNCTION_PRODUCT THEN
      ASM_SIMP_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC POLYNOMIAL_FUNCTION_POW THEN
      SPEC_TAC(`i:num`,`j:num`) THEN MATCH_MP_TAC num_INDUCTION THEN
      REWRITE_TAC[EL; HD; POLYNOMIAL_FUNCTION_CONST] THEN
      MATCH_MP_TAC num_INDUCTION THEN
      REWRITE_TAC[EL; HD; POLYNOMIAL_FUNCTION_CONST; TL] THEN
      REWRITE_TAC[POLYNOMIAL_FUNCTION_ID];
      ALL_TAC] THEN
    REWRITE_TAC[IMP_IMP; GSYM FINITE_UNION] THEN DISCH_THEN
     (MP_TAC o SPEC `\i:num. i` o MATCH_MP UPPER_BOUND_FINITE_SET) THEN
    REWRITE_TAC[FORALL_IN_UNION; IN_ELIM_THM] THEN
    MATCH_MP_TAC(MESON[]
     `(!a. P a ==> Q(a + 1)) ==> ((?a. P a) ==> (?b. Q b))`) THEN
    SIMP_TAC[REAL_OF_NUM_ADD; ARITH_RULE `m < n + 1 <=> m <= n`] THEN
    MESON_TAC[ARITH_RULE `~((a + 1) + 1 <= a)`];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `at (Cx(&0)) within
     ((s INTER {z | &0 < Re z}) INTER magical_set e)`
        REALLIM_UNIQUE) THEN
  EXISTS_TAC `\z. sum (0..m) (\k. hh(complex(&n,&k) + z))` THEN
  ASM_SIMP_TAC[APPROACHABLE_WITHIN_AUGMENTED_MAGICAL_SET;
               OPEN_INTER; REWRITE_RULE[real_gt] OPEN_HALFSPACE_RE_GT] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `sum (:num) (\k. (h:num->num->real) n k) =
      sum (0..m) (\k. (h:num->num->real) n k)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC SUM_SUPERSET THEN
      REWRITE_TAC[SUBSET_UNIV; IN_UNIV; IN_NUMSEG; LE_0] THEN
      ASM_MESON_TAC[LT_IMP_LE];
      MATCH_MP_TAC REALLIM_SUM THEN
      REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN X_GEN_TAC `k:num` THEN
      STRIP_TAC THEN MATCH_MP_TAC REALLIM_WITHIN_SUBSET THEN
      EXISTS_TAC `s:complex->bool` THEN ASM_REWRITE_TAC[] THEN SET_TAC[]];
    MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
    EXISTS_TAC
     `\z. sum (0..m)
              (\k. p(&n + Re z,(&k + &1) + Im z) /
                   q(&n + Re z,(&k + &1) + Im z) *
                   ff(complex (&n,&k + &1) + z) -
                   p(&n + Re z,&k + Im z) /
                   q(&n + Re z,&k + Im z) *
                   ff(complex (&n,&k) + z))` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[EVENTUALLY_WITHIN] THEN EXISTS_TAC `&1` THEN
      REWRITE_TAC[REAL_LT_01; GSYM DIST_NZ] THEN X_GEN_TAC `w:complex` THEN
      STRIP_TAC THEN REWRITE_TAC[complex_add; RE; IM] THEN
      MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[FINITE_INTSEG] THEN
      X_GEN_TAC `k:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_ADD; REAL_ARITH
       `(x + &1) + y = (x + y) + &1`] THEN
      CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC IN_MAGICAL_SET_IMP_NOT_RATTY THEN
        ASM_REWRITE_TAC[COMPLEX; INTEGER_CLOSED] THEN ASM SET_TAC[];
        FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_INTER]) THEN
        REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_OF_NUM_ADD; SUM_DIFFS_ALT; LE_0] THEN
    SUBGOAL_THEN
     `--(p (&n,&0) / q (&n,&0) * f n 0):real =
      p(&n,&(m + 1)) / q(&n,&(m + 1)) * f n (m + 1) -
      p(&n,&0) / q(&n,&0) * f n 0`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(REAL_RING `b = &0 ==> --y = a * b - y`) THEN
      ASM_MESON_TAC[ARITH_RULE `~(m + 1 < m)`];
      ALL_TAC] THEN
    MATCH_MP_TAC REALLIM_SUB THEN CONJ_TAC THEN
    MATCH_MP_TAC REALLIM_MUL THEN
    (CONJ_TAC THENL
      [ALL_TAC;
       MATCH_MP_TAC REALLIM_WITHIN_SUBSET THEN
       EXISTS_TAC `s:complex->bool` THEN ASM_REWRITE_TAC[] THEN
       ASM SET_TAC[]]) THEN
    MATCH_MP_TAC(MESON[REAL_CONTINUOUS_AT_WITHIN; REAL_CONTINUOUS_WITHIN]
     `f real_continuous at z /\ f z = l ==> (f ---> l) (at z within s)`) THEN
    REWRITE_TAC[IM_CX; RE_CX; REAL_ADD_RID] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_DIV_AT THEN
    ASM_REWRITE_TAC[RE_CX; IM_CX; REAL_ADD_RID; GSYM REAL_OF_NUM_ADD] THEN
    (CONJ_TAC THENL
      [UNDISCH_TAC `ratpolyfun e p`; UNDISCH_TAC `ratpolyfun e q`]) THEN
    REWRITE_TAC[ratpolyfun; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `s:(num->num)->real` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[POLY_EVAL_RATPOLY] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_SUM THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ratpoly]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC REAL_CONTINUOUS_LMUL THEN
    MATCH_MP_TAC REAL_CONTINUOUS_PRODUCT THEN
    ASM_SIMP_TAC[IN_ELIM_THM] THEN X_GEN_TAC `i:num` THEN
    DISCH_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_POW THEN
    SPEC_TAC(`i:num`,`j:num`) THEN
    REPLICATE_TAC 2 (TRY(MATCH_MP_TAC num_INDUCTION THEN
           REWRITE_TAC[EL; HD; TL] THEN CONJ_TAC)) THEN
    REWRITE_TAC[REAL_CONTINUOUS_CONST] THEN
    REPEAT(DISCH_THEN(K ALL_TAC)) THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ADD THEN
    REWRITE_TAC[REAL_CONTINUOUS_CONST] THEN
    REWRITE_TAC[REAL_CONTINUOUS_COMPLEX_COMPONENTS_AT]]);;

(* ------------------------------------------------------------------------- *)
(* The basic case that we normally use.                                      *)
(* ------------------------------------------------------------------------- *)

let ZEILBERGER = Miz3_inline.prove
 (`!P e f h ff hh p q.
        ((!n. FINITE {k | ~(f n k = &0)}) /\
         (!n. FINITE {k | ~(h n k = &0)})) /\
        ((!n k. P n ==> (ff ---> f n k) (at(complex(&n,&k)))) /\
         (!n k. P n ==> (hh ---> h n k) (at(complex(&n,&k))))) /\
        (ratpolyfun e p /\ ratpolyfun e q) /\
        (!n. P n ==> ~(q(&n,&0) = &0)) /\
        (!n k. ~ratty e (n,k) /\ &0 < n
               ==> hh(complex(n,k)) =
                   p(n,k + &1) / q(n,k + &1) * ff(complex(n,k + &1)) -
                   p(n,k) / q(n,k) * ff(complex(n,k)))
        ==> !n. P n
                ==> sum (:num) (\k. h n k) = --(p(&n,&0) / q(&n,&0) * f n 0)`,
  ("@binding:WZ/wz.ml:902:4:ZEILBERGER:0", {miz|!P e f h ff hh p q. (((forall n. FINITE {k | ~(f n k = &0)}) /\
 (forall n. FINITE {k | ~(h n k = &0)})) /\
((forall n k. P n ==> (ff ---> f n k) (at (complex (&n,&k)))) /\
 (forall n k. P n ==> (hh ---> h n k) (at (complex (&n,&k))))) /\
(ratpolyfun e p /\ ratpolyfun e q) /\
(forall n. P n ==> ~(q (&n,&0) = &0)) /\
(forall n k.
     ~ratty e (n,k) /\ &0 < n
     ==> hh (complex (n,k)) =
         p (n,k + &1) / q (n,k + &1) * ff (complex (n,k + &1)) -
         p (n,k) / q (n,k) * ff (complex (n,k)))
==> (forall n.
         P n
         ==> sum (:num) (\k. h n k) = --(p (&n,&0) / q (&n,&0) * f n 0)))
proof
  now [sufficient2]
    let e be real->bool;
    let hh ff be real^2->real;
    let P be num->bool;
    let h f be num->num->real;
    let p q be real#real->real;
    thus (forall s.
         open s /\
         Cx (&0) limit_point_of s INTER {z | &0 < Re z} /\
         ((forall n. FINITE {k | ~(f n k = &0)}) /\
          (forall n. FINITE {k | ~(h n k = &0)})) /\
         ((forall n k.
               P n
               ==> (ff ---> f n k)
                   (at (complex (&n,&k)) within
                    {complex (&n,&k) + x | x IN s})) /\
          (forall n k.
               P n
               ==> (hh ---> h n k)
                   (at (complex (&n,&k)) within
                    {complex (&n,&k) + x | x IN s}))) /\
         (ratpolyfun e p /\ ratpolyfun e q) /\
         (forall n. P n ==> ~(q (&n,&0) = &0)) /\
         (forall n k.
              ~ratty e (n,k) /\ &0 < n
              ==> hh (complex (n,k)) =
                  p (n,k + &1) / q (n,k + &1) * ff (complex (n,k + &1)) -
                  p (n,k) / q (n,k) * ff (complex (n,k)))
         ==> (forall n.
                  P n
                  ==> sum (:num) (\k. h n k) =
                      --(p (&n,&0) / q (&n,&0) * f n 0)))
    ==> ((forall n. FINITE {k | ~(f n k = &0)}) /\
         (forall n. FINITE {k | ~(h n k = &0)})) /\
        ((forall n k. P n ==> (ff ---> f n k) (at (complex (&n,&k)))) /\
         (forall n k. P n ==> (hh ---> h n k) (at (complex (&n,&k))))) /\
        (ratpolyfun e p /\ ratpolyfun e q) /\
        (forall n. P n ==> ~(q (&n,&0) = &0)) /\
        (forall n k.
             ~ratty e (n,k) /\ &0 < n
             ==> hh (complex (n,k)) =
                 p (n,k + &1) / q (n,k + &1) * ff (complex (n,k + &1)) -
                 p (n,k) / q (n,k) * ff (complex (n,k)))
    ==> (forall n.
             P n
             ==> sum (:num) (\k. h n k) = --(p (&n,&0) / q (&n,&0) * f n 0))
    proof
      Cx (&0) limit_point_of {z | &0 < Re z} [first]
      proof
        Cx (&0) IN {z | z$1 >= &0} [sufficient8] by (REWRITE_TAC [GSYM RE_DEF; RE_CX; IN_ELIM_THM] THEN REAL_ARITH_TAC);
        Cx (&0) IN closure {z | &0 < Re z} [sufficient7] by REWRITE_TAC [RE_DEF; GSYM real_gt; CLOSURE_HALFSPACE_COMPONENT_GT], sufficient8;
        Cx (&0) IN closure ({z | &0 < Re z} DELETE Cx (&0)) [sufficient6] by SIMP_TAC
          [SET_RULE `~(a IN s) ==> s DELETE a = s`;
          IN_ELIM_THM;
          RE_CX;
          REAL_LT_REFL], sufficient7;
      qed by REWRITE_TAC [GSYM IN_CLOSURE_DELETE], sufficient6;
      (((forall n. FINITE {k | ~(f n k = &0)}) /\
        (forall n. FINITE {k | ~(h n k = &0)})) /\
       ((forall n k.
             P n
             ==> (ff ---> f n k)
                 (at (complex (&n,&k)) within
                  {complex (&n,&k) + x | x IN (:real^2)})) /\
        (forall n k.
             P n
             ==> (hh ---> h n k)
                 (at (complex (&n,&k)) within
                  {complex (&n,&k) + x | x IN (:real^2)}))) /\
       (ratpolyfun e p /\ ratpolyfun e q) /\
       (forall n. P n ==> ~(q (&n,&0) = &0)) /\
       (forall n k.
            ~ratty e (n,k) /\ &0 < n
            ==> hh (complex (n,k)) =
                p (n,k + &1) / q (n,k + &1) * ff (complex (n,k + &1)) -
                p (n,k) / q (n,k) * ff (complex (n,k)))
       ==> (forall n.
                P n
                ==> sum (:num) (\k. h n k) =
                    --(p (&n,&0) / q (&n,&0) * f n 0)))
      ==> ((forall n. FINITE {k | ~(f n k = &0)}) /\
           (forall n. FINITE {k | ~(h n k = &0)})) /\
          ((forall n k. P n ==> (ff ---> f n k) (at (complex (&n,&k)))) /\
           (forall n k. P n ==> (hh ---> h n k) (at (complex (&n,&k))))) /\
          (ratpolyfun e p /\ ratpolyfun e q) /\
          (forall n. P n ==> ~(q (&n,&0) = &0)) /\
          (forall n k.
               ~ratty e (n,k) /\ &0 < n
               ==> hh (complex (n,k)) =
                   p (n,k + &1) / q (n,k + &1) * ff (complex (n,k + &1)) -
                   p (n,k) / q (n,k) * ff (complex (n,k)))
      ==> (forall n.
               P n
               ==> sum (:num) (\k. h n k) = --(p (&n,&0) / q (&n,&0) * f n 0)) [second]
      proof
        forall w. {w + z | z IN (:real^2)} = (:real^2) [sufficient9]
        proof
          let w be real^2;
          (forall y. y IN (:real^2) ==> (exists x. (\z. w + z) x = y)) /\
          (forall x. (\z. w + z) x IN (:real^2) <=> x IN (:real^2)) [sufficient11] by REWRITE_TAC [IN_UNIV; COMPLEX_RING `w + z:complex = y <=> z = y - w`; EXISTS_REFL];
          IMAGE (\z. w + z) (:real^2) = (:real^2) [sufficient10] by MATCH_MP_TAC SURJECTIVE_IMAGE_EQ, sufficient11;
        qed by REWRITE_TAC [SIMPLE_IMAGE], sufficient10;
      qed by SUBGOAL_THEN `!w. {w + z | z IN (:complex)} = (:complex)`
        (fun th -> REWRITE_TAC [th; WITHIN_UNIV]), sufficient9;
      (Cx (&0) limit_point_of {z | &0 < Re z}
       ==> ((forall n. FINITE {k | ~(f n k = &0)}) /\
            (forall n. FINITE {k | ~(h n k = &0)})) /\
           ((forall n k.
                 P n
                 ==> (ff ---> f n k)
                     (at (complex (&n,&k)) within
                      {complex (&n,&k) + x | x IN (:real^2)})) /\
            (forall n k.
                 P n
                 ==> (hh ---> h n k)
                     (at (complex (&n,&k)) within
                      {complex (&n,&k) + x | x IN (:real^2)}))) /\
           (ratpolyfun e p /\ ratpolyfun e q) /\
           (forall n. P n ==> ~(q (&n,&0) = &0)) /\
           (forall n k.
                ~ratty e (n,k) /\ &0 < n
                ==> hh (complex (n,k)) =
                    p (n,k + &1) / q (n,k + &1) * ff (complex (n,k + &1)) -
                    p (n,k) / q (n,k) * ff (complex (n,k)))
       ==> (forall n.
                P n
                ==> sum (:num) (\k. h n k) =
                    --(p (&n,&0) / q (&n,&0) * f n 0)))
      ==> ((forall n. FINITE {k | ~(f n k = &0)}) /\
           (forall n. FINITE {k | ~(h n k = &0)})) /\
          ((forall n k. P n ==> (ff ---> f n k) (at (complex (&n,&k)))) /\
           (forall n k. P n ==> (hh ---> h n k) (at (complex (&n,&k))))) /\
          (ratpolyfun e p /\ ratpolyfun e q) /\
          (forall n. P n ==> ~(q (&n,&0) = &0)) /\
          (forall n k.
               ~ratty e (n,k) /\ &0 < n
               ==> hh (complex (n,k)) =
                   p (n,k + &1) / q (n,k + &1) * ff (complex (n,k + &1)) -
                   p (n,k) / q (n,k) * ff (complex (n,k)))
      ==> (forall n.
               P n
               ==> sum (:num) (\k. h n k) = --(p (&n,&0) / q (&n,&0) * f n 0)) [sufficient5] by ANTS_TAC, first, second;
      (Cx (&0) limit_point_of {z | &0 < Re z} /\
       ((forall n. FINITE {k | ~(f n k = &0)}) /\
        (forall n. FINITE {k | ~(h n k = &0)})) /\
       ((forall n k.
             P n
             ==> (ff ---> f n k)
                 (at (complex (&n,&k)) within
                  {complex (&n,&k) + x | x IN (:real^2)})) /\
        (forall n k.
             P n
             ==> (hh ---> h n k)
                 (at (complex (&n,&k)) within
                  {complex (&n,&k) + x | x IN (:real^2)}))) /\
       (ratpolyfun e p /\ ratpolyfun e q) /\
       (forall n. P n ==> ~(q (&n,&0) = &0)) /\
       (forall n k.
            ~ratty e (n,k) /\ &0 < n
            ==> hh (complex (n,k)) =
                p (n,k + &1) / q (n,k + &1) * ff (complex (n,k + &1)) -
                p (n,k) / q (n,k) * ff (complex (n,k)))
       ==> (forall n.
                P n
                ==> sum (:num) (\k. h n k) =
                    --(p (&n,&0) / q (&n,&0) * f n 0)))
      ==> ((forall n. FINITE {k | ~(f n k = &0)}) /\
           (forall n. FINITE {k | ~(h n k = &0)})) /\
          ((forall n k. P n ==> (ff ---> f n k) (at (complex (&n,&k)))) /\
           (forall n k. P n ==> (hh ---> h n k) (at (complex (&n,&k))))) /\
          (ratpolyfun e p /\ ratpolyfun e q) /\
          (forall n. P n ==> ~(q (&n,&0) = &0)) /\
          (forall n k.
               ~ratty e (n,k) /\ &0 < n
               ==> hh (complex (n,k)) =
                   p (n,k + &1) / q (n,k + &1) * ff (complex (n,k + &1)) -
                   p (n,k) / q (n,k) * ff (complex (n,k)))
      ==> (forall n.
               P n
               ==> sum (:num) (\k. h n k) = --(p (&n,&0) / q (&n,&0) * f n 0)) [sufficient4] by GEN_REWRITE_TAC LAND_CONV [IMP_CONJ], sufficient5;
      (open (:real^2) /\
       Cx (&0) limit_point_of (:real^2) INTER {z | &0 < Re z} /\
       ((forall n. FINITE {k | ~(f n k = &0)}) /\
        (forall n. FINITE {k | ~(h n k = &0)})) /\
       ((forall n k.
             P n
             ==> (ff ---> f n k)
                 (at (complex (&n,&k)) within
                  {complex (&n,&k) + x | x IN (:real^2)})) /\
        (forall n k.
             P n
             ==> (hh ---> h n k)
                 (at (complex (&n,&k)) within
                  {complex (&n,&k) + x | x IN (:real^2)}))) /\
       (ratpolyfun e p /\ ratpolyfun e q) /\
       (forall n. P n ==> ~(q (&n,&0) = &0)) /\
       (forall n k.
            ~ratty e (n,k) /\ &0 < n
            ==> hh (complex (n,k)) =
                p (n,k + &1) / q (n,k + &1) * ff (complex (n,k + &1)) -
                p (n,k) / q (n,k) * ff (complex (n,k)))
       ==> (forall n.
                P n
                ==> sum (:num) (\k. h n k) =
                    --(p (&n,&0) / q (&n,&0) * f n 0)))
      ==> ((forall n. FINITE {k | ~(f n k = &0)}) /\
           (forall n. FINITE {k | ~(h n k = &0)})) /\
          ((forall n k. P n ==> (ff ---> f n k) (at (complex (&n,&k)))) /\
           (forall n k. P n ==> (hh ---> h n k) (at (complex (&n,&k))))) /\
          (ratpolyfun e p /\ ratpolyfun e q) /\
          (forall n. P n ==> ~(q (&n,&0) = &0)) /\
          (forall n k.
               ~ratty e (n,k) /\ &0 < n
               ==> hh (complex (n,k)) =
                   p (n,k + &1) / q (n,k + &1) * ff (complex (n,k + &1)) -
                   p (n,k) / q (n,k) * ff (complex (n,k)))
      ==> (forall n.
               P n
               ==> sum (:num) (\k. h n k) = --(p (&n,&0) / q (&n,&0) * f n 0)) [sufficient3] by REWRITE_TAC [OPEN_UNIV; INTER_UNIV], sufficient4;
    qed by DISCH_THEN ((o) MP_TAC (SPEC `(:complex)`)), sufficient3;
  end;
  (forall P e f h ff hh p q s.
       open s /\
       Cx (&0) limit_point_of s INTER {z | &0 < Re z} /\
       ((forall n. FINITE {k | ~(f n k = &0)}) /\
        (forall n. FINITE {k | ~(h n k = &0)})) /\
       ((forall n k.
             P n
             ==> (ff ---> f n k)
                 (at (complex (&n,&k)) within
                  {complex (&n,&k) + x | x IN s})) /\
        (forall n k.
             P n
             ==> (hh ---> h n k)
                 (at (complex (&n,&k)) within
                  {complex (&n,&k) + x | x IN s}))) /\
       (ratpolyfun e p /\ ratpolyfun e q) /\
       (forall n. P n ==> ~(q (&n,&0) = &0)) /\
       (forall n k.
            ~ratty e (n,k) /\ &0 < n
            ==> hh (complex (n,k)) =
                p (n,k + &1) / q (n,k + &1) * ff (complex (n,k + &1)) -
                p (n,k) / q (n,k) * ff (complex (n,k)))
       ==> (forall n.
                P n
                ==> sum (:num) (\k. h n k) =
                    --(p (&n,&0) / q (&n,&0) * f n 0)))
  ==> (forall P e f h ff hh p q.
           ((forall n. FINITE {k | ~(f n k = &0)}) /\
            (forall n. FINITE {k | ~(h n k = &0)})) /\
           ((forall n k. P n ==> (ff ---> f n k) (at (complex (&n,&k)))) /\
            (forall n k. P n ==> (hh ---> h n k) (at (complex (&n,&k))))) /\
           (ratpolyfun e p /\ ratpolyfun e q) /\
           (forall n. P n ==> ~(q (&n,&0) = &0)) /\
           (forall n k.
                ~ratty e (n,k) /\ &0 < n
                ==> hh (complex (n,k)) =
                    p (n,k + &1) / q (n,k + &1) * ff (complex (n,k + &1)) -
                    p (n,k) / q (n,k) * ff (complex (n,k)))
           ==> (forall n.
                    P n
                    ==> sum (:num) (\k. h n k) =
                        --(p (&n,&0) / q (&n,&0) * f n 0))) [sufficient] by REPLICATE_TAC 8 (then_ (MATCH_MP_TAC MONO_FORALL) GEN_TAC), sufficient2;
qed by MP_TAC ZEILBERGER_GEN, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Finite-support preprocessing for summands over the natural numbers.       *)
(* ------------------------------------------------------------------------- *)

let FINITE_SUPPORT_BINOM = Miz3_inline.prove
 (`!m n. (!k. k <= m k) ==> FINITE {k | ~(binom(n,m k) = 0)}`,
  ("@binding:WZ/wz.ml:937:4:FINITE_SUPPORT_BINOM:0", {miz|forall m n. (forall k. k <= m k) ==> FINITE {k | ~(binom (n,m k) = 0)}
proof
  let m be num->num;
  let n be num;
  assume forall k. k <= m k [hyp];
  exists t. FINITE t /\ {k | ~(binom (n,m k) = 0)} SUBSET t [sufficient]
  proof
    take 0..n;
    now [sufficient3]
      let k be num;
      thus ~(n < m k) ==> 0 <= k /\ k <= n
      proof
        k <= m k [fact] by SPEC `k:num`, hyp;
        k <= m k ==> ~(n < m k) ==> 0 <= k /\ k <= n [sufficient4] by ARITH_TAC;
      qed by MATCH_MP_TAC, sufficient4, fact;
    end;
    forall x. ~(n < m x) ==> 0 <= x /\ x <= n [sufficient2] by X_GEN_TAC `k:num`, hyp, sufficient3;
  qed by REWRITE_TAC [FINITE_NUMSEG; BINOM_EQ_0; SUBSET; IN_ELIM_THM; IN_NUMSEG], sufficient2;
qed by MATCH_MP_TAC FINITE_SUBSET, sufficient;
|miz}));;

let FINITE_SUPPORT_ADD = Miz3_inline.prove
 (`!f g:A->num.
        FINITE {k | ~(f k = 0)} /\ FINITE {k | ~(g k = 0)}
        ==> FINITE {k | ~(f k + g k = 0)}`,
  ("@binding:WZ/wz.ml:944:4:FINITE_SUPPORT_ADD:0", {miz|!(f:A->num) g. (FINITE {k | ~(f k = 0)} /\ FINITE {k | ~(g k = 0)}
==> FINITE {k | ~(f k + g k = 0)})
proof
  let f g be A->num;
  {k | ~(f k + g k = 0)} SUBSET {k | ~(f k = 0)} UNION {k | ~(g k = 0)} [sufficient2] by (REWRITE_TAC [SUBSET; IN_UNION; IN_ELIM_THM] THEN ARITH_TAC);
  FINITE ({k | ~(f k = 0)} UNION {k | ~(g k = 0)})
  ==> FINITE {k | ~(f k + g k = 0)} [sufficient] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] FINITE_SUBSET), sufficient2;
qed by REWRITE_TAC [GSYM FINITE_UNION], sufficient;
|miz}));;

let FINITE_SUPPORT_MUL = Miz3_inline.prove
 (`!f g:A->num.
        FINITE {k | ~(f k = 0)} \/ FINITE {k | ~(g k = 0)}
        ==> FINITE {k | ~(f k * g k = 0)}`,
  ("@binding:WZ/wz.ml:952:4:FINITE_SUPPORT_MUL:0", {miz|!(f:A->num) g. (FINITE {k | ~(f k = 0)} \/ FINITE {k | ~(g k = 0)}
==> FINITE {k | ~(f k * g k = 0)})
proof
  let f g be A->num;
  FINITE {k | ~(f k = 0)} ==> FINITE {k | ~(f k * g k = 0)} [first]
  proof
    {k | ~(f k * g k = 0)} SUBSET {k | ~(f k = 0)} [sufficient] by (REWRITE_TAC [SUBSET; IN_INTER; IN_ELIM_THM] THEN CONV_TAC NUM_RING);
  qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] FINITE_SUBSET), sufficient;
  FINITE {k | ~(g k = 0)} ==> FINITE {k | ~(f k * g k = 0)} [second]
  proof
    {k | ~(f k * g k = 0)} SUBSET {k | ~(g k = 0)} [sufficient2] by (REWRITE_TAC [SUBSET; IN_INTER; IN_ELIM_THM] THEN CONV_TAC NUM_RING);
  qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] FINITE_SUBSET), sufficient2;
qed by DISCH_THEN (DISJ_CASES_THEN MP_TAC), first, second;
|miz}));;

let rec FINITE_SUPPORT_TAC gl =
  ((MATCH_MP_TAC FINITE_SUPPORT_BINOM THEN ARITH_TAC) ORELSE
   (MATCH_MP_TAC FINITE_SUPPORT_ADD THEN
    CONJ_TAC THEN FINITE_SUPPORT_TAC) ORELSE
   (MATCH_MP_TAC FINITE_SUPPORT_MUL THEN
     ((DISJ1_TAC THEN FINITE_SUPPORT_TAC) ORELSE
      (DISJ2_TAC THEN FINITE_SUPPORT_TAC)))) gl;;

(* ------------------------------------------------------------------------- *)
(* A variant over the reals that devolves to the above at the base.          *)
(* ------------------------------------------------------------------------- *)

let FINITE_SUPPORT_REAL_ADD = Miz3_inline.prove
 (`!f g:A->real.
        FINITE {k | ~(f k = &0)} /\ FINITE {k | ~(g k = &0)}
        ==> FINITE {k | ~(f k + g k = &0)}`,
  ("@binding:WZ/wz.ml:972:4:FINITE_SUPPORT_REAL_ADD:0", {miz|!(f:A->real) g. (FINITE {k | ~(f k = &0)} /\ FINITE {k | ~(g k = &0)}
==> FINITE {k | ~(f k + g k = &0)})
proof
  let f g be A->real;
  {k | ~(f k + g k = &0)} SUBSET
  {k | ~(f k = &0)} UNION {k | ~(g k = &0)} [sufficient2] by (REWRITE_TAC [SUBSET; IN_UNION; IN_ELIM_THM] THEN REAL_ARITH_TAC);
  FINITE ({k | ~(f k = &0)} UNION {k | ~(g k = &0)})
  ==> FINITE {k | ~(f k + g k = &0)} [sufficient] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] FINITE_SUBSET), sufficient2;
qed by REWRITE_TAC [GSYM FINITE_UNION], sufficient;
|miz}));;

let FINITE_SUPPORT_REAL_SUB = Miz3_inline.prove
 (`!f g:A->real.
        FINITE {k | ~(f k = &0)} /\ FINITE {k | ~(g k = &0)}
        ==> FINITE {k | ~(f k - g k = &0)}`,
  ("@binding:WZ/wz.ml:980:4:FINITE_SUPPORT_REAL_SUB:0", {miz|!(f:A->real) g. (FINITE {k | ~(f k = &0)} /\ FINITE {k | ~(g k = &0)}
==> FINITE {k | ~(f k - g k = &0)})
proof
  let f g be A->real;
  {k | ~(f k - g k = &0)} SUBSET
  {k | ~(f k = &0)} UNION {k | ~(g k = &0)} [sufficient2] by (REWRITE_TAC [SUBSET; IN_UNION; IN_ELIM_THM] THEN REAL_ARITH_TAC);
  FINITE ({k | ~(f k = &0)} UNION {k | ~(g k = &0)})
  ==> FINITE {k | ~(f k - g k = &0)} [sufficient] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] FINITE_SUBSET), sufficient2;
qed by REWRITE_TAC [GSYM FINITE_UNION], sufficient;
|miz}));;

let FINITE_SUPPORT_REAL_INV = Miz3_inline.prove
 (`!f:A->real.
        FINITE {k | ~(f k = &0)} ==> FINITE {k | ~(inv(f k) = &0)}`,
  ("@binding:WZ/wz.ml:988:4:FINITE_SUPPORT_REAL_INV:0", {miz|!(f:A->real). (FINITE {k | ~(f k = &0)} ==> FINITE {k | ~(inv (f k) = &0)}) by REWRITE_TAC [REAL_INV_EQ_0];
|miz}));;

let FINITE_SUPPORT_REAL_POW = Miz3_inline.prove
 (`!f:A->real n.
        FINITE {k | ~(f k = &0)} /\ ~(n = 0)
        ==> FINITE {k | ~(f k pow n = &0)}`,
  ("@binding:WZ/wz.ml:993:4:FINITE_SUPPORT_REAL_POW:0", {miz|!(f:A->real) n. (FINITE {k | ~(f k = &0)} /\ ~(n = 0) ==> FINITE {k | ~(f k pow n = &0)}) by SIMP_TAC [REAL_POW_EQ_0];
|miz}));;

let FINITE_SUPPORT_SPOW = Miz3_inline.prove
 (`!f:A->real y.
        FINITE {k | ~(f k = &0)} /\ ~(y = &0)
        ==> FINITE {k | ~(f k spow y = &0)}`,
  ("@binding:WZ/wz.ml:999:4:FINITE_SUPPORT_SPOW:0", {miz|!(f:A->real) y. (FINITE {k | ~(f k = &0)} /\ ~(y = &0)
==> FINITE {k | ~(f k spow y = &0)})
proof
  let f be A->real;
  let y be real;
  {k | ~(f k = &0 \/ f k < &0 /\ cos (y * pi) = &0)} SUBSET
  {k | ~(f k = &0)} [sufficient3] by SET_TAC [];
  FINITE {k | ~(f k = &0)}
  ==> FINITE {k | ~(f k = &0 \/ f k < &0 /\ cos (y * pi) = &0)} [sufficient2] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] FINITE_SUBSET), sufficient3;
  FINITE {k | ~(f k = &0)} /\ ~(y = &0)
  ==> FINITE {k | ~(f k = &0 \/ f k < &0 /\ cos (y * pi) = &0)} [sufficient] by DISCH_THEN ((o) MP_TAC CONJUNCT1), sufficient2;
qed by SIMP_TAC [SPOW_EQ_0], sufficient;
|miz}));;

let FINITE_SUPPORT_REAL_MUL = Miz3_inline.prove
 (`!f g:A->real.
        FINITE {k | ~(f k = &0)} \/ FINITE {k | ~(g k = &0)}
        ==> FINITE {k | ~(f k * g k = &0)}`,
  ("@binding:WZ/wz.ml:1008:4:FINITE_SUPPORT_REAL_MUL:0", {miz|!(f:A->real) g. (FINITE {k | ~(f k = &0)} \/ FINITE {k | ~(g k = &0)}
==> FINITE {k | ~(f k * g k = &0)})
proof
  let f g be A->real;
  FINITE {k | ~(f k = &0)} ==> FINITE {k | ~(f k * g k = &0)} [first]
  proof
    {k | ~(f k * g k = &0)} SUBSET {k | ~(f k = &0)} [sufficient] by (REWRITE_TAC [REAL_ENTIRE] THEN SET_TAC []);
  qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] FINITE_SUBSET), sufficient;
  FINITE {k | ~(g k = &0)} ==> FINITE {k | ~(f k * g k = &0)} [second]
  proof
    {k | ~(f k * g k = &0)} SUBSET {k | ~(g k = &0)} [sufficient2] by (REWRITE_TAC [REAL_ENTIRE] THEN SET_TAC []);
  qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] FINITE_SUBSET), sufficient2;
qed by DISCH_THEN (DISJ_CASES_THEN MP_TAC), first, second;
|miz}));;

let FINITE_SUPPORT_REAL_DIV = Miz3_inline.prove
 (`!f g:A->real.
        FINITE {k | ~(f k = &0)} \/ FINITE {k | ~(g k = &0)}
        ==> FINITE {k | ~(f k / g k = &0)}`,
  ("@binding:WZ/wz.ml:1016:4:FINITE_SUPPORT_REAL_DIV:0", {miz|!(f:A->real) g. (FINITE {k | ~(f k = &0)} \/ FINITE {k | ~(g k = &0)}
==> FINITE {k | ~(f k / g k = &0)})
proof
  let f g be A->real;
  FINITE {k | ~(f k = &0)} ==> FINITE {k | ~(f k / g k = &0)} [first]
  proof
    {k | ~(f k / g k = &0)} SUBSET {k | ~(f k = &0)} [sufficient] by (REWRITE_TAC [REAL_DIV_EQ_0] THEN SET_TAC []);
  qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] FINITE_SUBSET), sufficient;
  FINITE {k | ~(g k = &0)} ==> FINITE {k | ~(f k / g k = &0)} [second]
  proof
    {k | ~(f k / g k = &0)} SUBSET {k | ~(g k = &0)} [sufficient2] by (REWRITE_TAC [REAL_DIV_EQ_0] THEN SET_TAC []);
  qed by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] FINITE_SUBSET), sufficient2;
qed by DISCH_THEN (DISJ_CASES_THEN MP_TAC), first, second;
|miz}));;

let FINITE_SUPPORT_REAL_OF_NUM = Miz3_inline.prove
 (`!f:A->num.
        FINITE {k | ~(f k = 0)} ==> FINITE {k | ~(&(f k) = &0)}`,
  ("@binding:WZ/wz.ml:1024:4:FINITE_SUPPORT_REAL_OF_NUM:0", {miz|!(f:A->num). (FINITE {k | ~(f k = 0)} ==> FINITE {k | ~(&(f k) = &0)}) by REWRITE_TAC [REAL_OF_NUM_EQ];
|miz}));;

let rec REAL_FINITE_SUPPORT_TAC gl =
  ((MATCH_MP_TAC FINITE_SUPPORT_REAL_OF_NUM THEN FINITE_SUPPORT_TAC) ORELSE
   (MATCH_MP_TAC FINITE_SUPPORT_REAL_INV THEN
    REAL_FINITE_SUPPORT_TAC) ORELSE
   (MATCH_MP_TAC FINITE_SUPPORT_REAL_POW THEN
    CONJ_TAC THENL [REAL_FINITE_SUPPORT_TAC; ARITH_TAC]) ORELSE
   (MATCH_MP_TAC FINITE_SUPPORT_SPOW THEN
    CONJ_TAC THENL [REAL_FINITE_SUPPORT_TAC; REAL_ARITH_TAC]) ORELSE
   ((MATCH_MP_TAC FINITE_SUPPORT_REAL_ADD ORELSE
     MATCH_MP_TAC FINITE_SUPPORT_REAL_SUB) THEN
   CONJ_TAC THEN FINITE_SUPPORT_TAC) ORELSE
   ((MATCH_MP_TAC FINITE_SUPPORT_REAL_MUL ORELSE
     MATCH_MP_TAC FINITE_SUPPORT_REAL_DIV) THEN
    ((DISJ1_TAC THEN REAL_FINITE_SUPPORT_TAC) ORELSE
      (DISJ2_TAC THEN REAL_FINITE_SUPPORT_TAC)))) gl;;

(* ------------------------------------------------------------------------- *)
(* Establish support containment, universalization and finite support.       *)
(* ------------------------------------------------------------------------- *)

let support_containment =
  let dummy = Miz3_inline.prove
   (`(!n k. ~(k IN s n) ==> f n k = &0)
     ==> !n. sum (s n) (f n) = sum (s n) (f n)`,
    ("@binding:WZ/wz.ml:1050:14:__miz3_local_50747:0", {miz|parameter s be ?2017689->?2017669->bool;
parameter f be ?2017689->?2017669->real;
(forall n k. ~(k IN s n) ==> f n k = &0)
==> (forall n. sum (s n) (f n) = sum (s n) (f n)) by REWRITE_TAC [];
|miz})) in
  fun ntm tm ->
    let th = PART_MATCH rand dummy (mk_forall(ntm,mk_eq(tm,tm))) in
    let tm' = lhand(concl th) in
    let th' = funpow 2 BINDER_CONV
       (RAND_CONV (LAND_CONV(TRY_CONV BETA_CONV))) tm' in
    rand(concl th');;

let finite_support =
  let dummy = Miz3_inline.prove
   (`(!n. FINITE {k | ~(f n k = &0)})
     ==> !n. sum (s n) (f n) = sum (s n) (f n)`,
    ("@binding:WZ/wz.ml:1062:14:__miz3_local_51132:0", {miz|parameter s be ?2017735->?2017707->bool;
parameter f be ?2017735->?2017707->real;
(forall n. FINITE {k | ~(f n k = &0)})
==> (forall n. sum (s n) (f n) = sum (s n) (f n)) by REWRITE_TAC [];
|miz})) in
  fun ntm tm ->
    let th = PART_MATCH rand dummy (mk_forall(ntm,mk_eq(tm,tm))) in
    let tm' = lhand(concl th) in
    let th' =
      BINDER_CONV (RAND_CONV (RAND_CONV (ABS_CONV (BINDER_CONV
        (LAND_CONV (RAND_CONV (LAND_CONV (TRY_CONV BETA_CONV)))))))) tm' in
    rand(concl th');;

let SUPPORT_CONTAINMENT_TAC =
  REWRITE_TAC[IN_NUMSEG; REAL_ENTIRE; REAL_DIV_EQ_0; REAL_OF_NUM_EQ;
              BINOM_EQ_0; SPOW_EQ_0; REAL_POW_EQ_0; ARITH_EQ; FACT_NZ;
              REAL_NEG_EQ_0; IN_UNIV; IN_ELIM_THM; NOT_IN_EMPTY] THEN
  ASM_ARITH_TAC;;

let SUPPORT_CONTAINMENT_IMP_UNIVERSALIZE = Miz3_inline.prove
 (`(!n k. ~(k IN s n) ==> f n k = &0)
   ==> !n:num. sum (s n) (f n) = sum (:num) (f n)`,
  ("@binding:WZ/wz.ml:1080:4:SUPPORT_CONTAINMENT_IMP_UNIVERSALIZE:0", {miz|parameter s be num->num->bool;
parameter f be num->num->real;
(forall n k. ~(k IN s n) ==> f n k = &0)
==> (forall n. sum (s n) (f n) = sum (:num) (f n))
proof
  assume forall n k. ~(k IN s n) ==> f n k = &0 [hyp];
  let n be num;
  s n SUBSET (:num) /\
  (forall x. x IN (:num) /\ ~(x IN s n) ==> f n x = &0) [sufficient2] by ASM SET_TAC [], hyp;
  sum (:num) (f n) = sum (s n) (f n) [sufficient] by MATCH_MP_TAC SUM_SUPERSET, sufficient2;
qed by CONV_TAC SYM_CONV, hyp, sufficient;
|miz}));;

let SUPPORT_CONTAINMENT_IMP_FINITE = Miz3_inline.prove
 (`(!n k. ~(k IN a n..b n) ==> f n k = &0)
   ==> !n:num. FINITE {k | ~(f n k = &0)}`,
  ("@binding:WZ/wz.ml:1086:4:SUPPORT_CONTAINMENT_IMP_FINITE:0", {miz|parameter a b be num->num;
parameter f be num->num->real;
(forall n k. ~(k IN a n..b n) ==> f n k = &0)
==> (forall n. FINITE {k | ~(f n k = &0)})
proof
  assume forall n k. ~(k IN a n..b n) ==> f n k = &0 [hyp];
  let n be num;
  exists t. FINITE t /\ {k | ~(f n k = &0)} SUBSET t [sufficient]
  proof
    take a n..b n;
  qed by (REWRITE_TAC [FINITE_NUMSEG] THEN ASM SET_TAC []), hyp;
qed by MATCH_MP_TAC FINITE_SUBSET, sufficient;
|miz}));;

let SUPPORT_RULE ntm tm =
  let cth = prove(support_containment ntm tm,SUPPORT_CONTAINMENT_TAC) in
  let eth =
   CONV_RULE (BINDER_CONV (BINOP_CONV (RAND_CONV (TRY_CONV BETA_CONV))))
             (MATCH_MP SUPPORT_CONTAINMENT_IMP_UNIVERSALIZE cth) in
  let fth =
    try MATCH_MP SUPPORT_CONTAINMENT_IMP_FINITE cth
    with Failure _ ->
      prove(finite_support ntm tm,GEN_TAC THEN REAL_FINITE_SUPPORT_TAC) in
  cth,eth,fth;;

(* ------------------------------------------------------------------------- *)
(* Convert core term into its limit variant.                                 *)
(* ------------------------------------------------------------------------- *)

let pats =
  [`&(binom(p,q))`,`rbinom(&p,&q)`;
   `&(FACT p)`,`rfact(&p)`;
   `&(p + q)`,`&p + &q`;
   `&(p - q)`,`&p - &q`;
   `&(p * q)`,`&p * &q`;
   `&(p EXP n)`,`&p pow n`];;

let repper tm =
  tryfind (fun (ptm,qtm) -> instantiate (term_match [] ptm tm) qtm)
          pats;;

let ron_tm = `(&):num->real`;;

let real_ty = `:real`;;

let rec limit_variant ktm ntm tm =
  let tm' =  try repper tm with Failure _ -> tm in
  if is_comb tm' then
     let ltm,rtm = dest_comb tm' in
     if ltm = ron_tm && (rtm = ktm || rtm = ntm)
     then mk_var(fst(dest_var rtm),real_ty)
     else mk_comb(limit_variant ktm ntm ltm,limit_variant ktm ntm rtm)
  else tm';;

(* ------------------------------------------------------------------------- *)
(* Convert the initial problem to the three key theorems.                    *)
(* ------------------------------------------------------------------------- *)

let add_tm = `(+):num->num->num`;;

let pth_mult = Miz3_inline.prove
 (`(!k. ~(k IN s) ==> f k = &0) /\
   sum s (\k. f k) = sum (:num) (\k. f k) /\
   FINITE {k | ~(f k = &0)}
   ==> !c. (!k. ~(k IN s) ==> c * f k = &0) /\
           c * sum s (\k. f k) = sum (:num) (\k. c * f k) /\
           FINITE {k | ~(c * f k = &0)}`,
  ("@binding:WZ/wz.ml:1140:4:pth_mult:0", {miz|parameter s be num->bool;
parameter f be num->real;
(forall k. ~(k IN s) ==> f k = &0) /\
sum s (\k. f k) = sum (:num) (\k. f k) /\
FINITE {k | ~(f k = &0)}
==> (forall c.
         (forall k. ~(k IN s) ==> c * f k = &0) /\
         c * sum s (\k. f k) = sum (:num) (\k. c * f k) /\
         FINITE {k | ~(c * f k = &0)})
proof
  (forall k. ~(k IN s) ==> f k = &0) /\
  sum s f = sum (:num) f /\
  FINITE {k | ~(f k = &0)}
  ==> (forall c.
           (forall k. ~(k IN s) ==> c * f k = &0) /\
           c * sum s f = sum (:num) (\k. c * f k) /\
           FINITE {k | ~(c * f k = &0)}) [sufficient]
  proof
    assume (forall k. ~(k IN s) ==> f k = &0) /\
    sum s f = sum (:num) f /\
    FINITE {k | ~(f k = &0)} [hyp];
    forall k. ~(k IN s) ==> f k = &0 [part] by MESON_TAC, hyp;
    sum s f = sum (:num) f [part2] by MESON_TAC, hyp;
    FINITE {k | ~(f k = &0)} [part3] by MESON_TAC, hyp;
    let c be real;
    forall k. ~(k IN s) ==> c * f k = &0 [branch] by ASM_SIMP_TAC [REAL_ENTIRE], part;
    c * sum s f = sum (:num) (\k. c * f k) [branch2] by ASM_REWRITE_TAC [SUM_LMUL], part2;
    FINITE {k | ~(c * f k = &0)} [branch3]
    proof
      {k | ~(c = &0 \/ f k = &0)} SUBSET {k | ~(f k = &0)} [sufficient3] by SIMP_TAC [SUBSET; IN_ELIM_THM; CONTRAPOS_THM];
      FINITE {k | ~(c = &0 \/ f k = &0)} [sufficient2] by FIRST_X_ASSUM
        ((o) MATCH_MP_TAC (MATCH_MP (REWRITE_RULE [IMP_CONJ] FINITE_SUBSET))), part, part2, part3, sufficient3;
    qed by ASM_SIMP_TAC [REAL_ENTIRE], part, part2, part3, sufficient2;
  qed by REPEAT CONJ_TAC, part, part2, part3, branch, branch2, branch3;
qed by REWRITE_TAC [ETA_AX], sufficient;
|miz}));;

let pth_add = Miz3_inline.prove
 (`((!k. ~(k IN s) ==> f' k = &0) /\
    f = sum (:num) (\k. f' k) /\
    FINITE {k | ~(f' k = &0)}) /\
   ((!k. ~(k IN t) ==> g' k = &0) /\
    g = sum (:num) (\k. g' k) /\
    FINITE {k | ~(g' k = &0)})
   ==> ((!k. ~(k IN s UNION t) ==> f' k + g' k = &0) /\
         f + g =
         sum (:num) (\k. f' k + g' k) /\
         FINITE {k | ~(f' k + g' k = &0)})`,
  ("@binding:WZ/wz.ml:1154:4:pth_add:0", {miz|parameter s t be num->bool;
parameter f g be real;
parameter f' g' be num->real;
((forall k. ~(k IN s) ==> f' k = &0) /\
 f = sum (:num) (\k. f' k) /\
 FINITE {k | ~(f' k = &0)}) /\
(forall k. ~(k IN t) ==> g' k = &0) /\
g = sum (:num) (\k. g' k) /\
FINITE {k | ~(g' k = &0)}
==> (forall k. ~(k IN s UNION t) ==> f' k + g' k = &0) /\
    f + g = sum (:num) (\k. f' k + g' k) /\
    FINITE {k | ~(f' k + g' k = &0)}
proof
  {k | ~(f' k + g' k = &0)} SUBSET
  {k | ~(g' k = &0)} UNION {k | ~(f' k = &0)} [sufficient5] by (REWRITE_TAC [SUBSET; IN_UNION; IN_ELIM_THM] THEN REAL_ARITH_TAC);
  FINITE ({k | ~(g' k = &0)} UNION {k | ~(f' k = &0)})
  ==> FINITE {k | ~(f' k + g' k = &0)} [sufficient4] by MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] FINITE_SUBSET), sufficient5;
  FINITE {k | ~(g' k = &0)}
  ==> FINITE {k | ~(f' k = &0)}
  ==> FINITE {k | ~(f' k + g' k = &0)} [sufficient3] by REWRITE_TAC [IMP_IMP; GSYM FINITE_UNION], sufficient4;
  ((forall k. ~(k IN s) ==> f' k = &0) /\
   f = sum (:num) f' /\
   FINITE {k | ~(f' k = &0)}) /\
  (forall k. ~(k IN t) ==> g' k = &0) /\
  g = sum (:num) g' /\
  FINITE {k | ~(g' k = &0)}
  ==> FINITE {k | ~(f' k + g' k = &0)} [sufficient2] by DISCH_THEN (CONJUNCTS_THEN ((o) ((o) MP_TAC last) CONJUNCTS)), sufficient3;
  ((forall k. ~(k IN s) ==> f' k = &0) /\
   f = sum (:num) (\k. f' k) /\
   FINITE {k | ~(f' k = &0)}) /\
  (forall k. ~(k IN t) ==> g' k = &0) /\
  g = sum (:num) (\k. g' k) /\
  FINITE {k | ~(g' k = &0)}
  ==> sum (:num) (\k. f' k) + sum (:num) (\k. g' k) =
      sum (:num) (\k. f' k + g' k) /\
      FINITE {k | ~(f' k + g' k = &0)} [sufficient] by SIMP_TAC [SUM_ADD_GEN; IN_UNIV; ETA_AX], sufficient2;
qed by SIMP_TAC [IN_UNION; DE_MORGAN_THM; REAL_ADD_LID], sufficient;
|miz}));;

let OUTPUT_SIMP_CONV =
  REWRITE_CONV[real_div; REAL_INV_MUL; REAL_INV_POW; REAL_INV_INV] THENC
  NUM_REDUCE_CONV THENC REWRITE_CONV[ADD_CLAUSES; MULT_CLAUSES] THENC
  REWRITE_CONV[CONJUNCT1 binom; BINOM_REFL] THENC
  REAL_RAT_REDUCE_CONV THENC
  REWRITE_CONV[REAL_MUL_LZERO; REAL_INV_0; REAL_MUL_RZERO] THENC
  REAL_RAT_REDUCE_CONV THENC
  REWRITE_CONV[REAL_MUL_LZERO; REAL_INV_0; REAL_MUL_RZERO] THENC
  REAL_RAT_REDUCE_CONV;;

let WZ_INITIAL_REDUCTIONS ntm stm rtm ctm atm =
  let ktm,bod = dest_abs (rand stm) in
  let parms =
    filter (fun t -> type_of t = `:real`)
           (map (fun t -> if type_of t = `:num` then mk_comb(`real_of_num`,t)
                          else t)
                (subtract (frees stm) [ntm])) in
  let nntm = mk_var(fst(dest_var ntm),real_ty)
  and kktm = mk_var(fst(dest_var ktm),real_ty) in

  let cth0,eth0,fth0 = SUPPORT_RULE ntm stm in
  let cmbth0 =
    GEN ntm (CONJ (SPEC ntm cth0) (CONJ  (SPEC ntm eth0) (SPEC ntm fth0))) in
  let cths =
    map (fun (c,i) ->
          let ntm' = if i = 0 then ntm
                     else mk_comb(mk_comb(add_tm,ntm),mk_small_numeral i) in
          SPEC c (MATCH_MP pth_mult (SPEC ntm' cmbth0)))
        (zip ctm (0--(length ctm-1))) in
  let efth1 =
    CONJUNCT2
     (end_itlist (fun th1 th2 -> MATCH_MP pth_add (CONJ th1 th2)) cths) in
  let eth1 = CONJUNCT1 efth1
  and fth1 = CONJUNCT2 efth1 in
  let eth = GEN ntm eth1
  and fth = GEN ntm fth1 in

  let hbod = body(rand(rand(concl eth1)))
  and rtm' = subst [nntm,mk_comb(ron_tm,ntm); kktm,mk_comb(ron_tm,ktm)]
                   rtm in
  let ptm = if atm = [] then concl TRUTH
            else list_mk_conj atm in
  let pth =
   (REWRITE_CONV[REAL_OF_NUM_EQ; REAL_OF_NUM_LT;
                 REAL_OF_NUM_LE; REAL_OF_NUM_GT;
                 REAL_OF_NUM_GE; REAL_OF_NUM_SUC;
                 REAL_OF_NUM_ADD; REAL_OF_NUM_MUL;
                 REAL_OF_NUM_POW] THENC
    REWRITE_CONV[GSYM LE_SUC_LT;
                 ARITH_RULE `~(m = n) <=> m + 1 <= n \/ n + 1 <= m`] THENC
    REWRITE_CONV[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_LT;
                 GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_GT;
                 GSYM REAL_OF_NUM_GE; GSYM REAL_OF_NUM_SUC;
                 GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL;
                 GSYM REAL_OF_NUM_POW]) ptm in

  let th0 =
    PURE_REWRITE_RULE[RE; IM]
     (CONV_RULE (TOP_DEPTH_CONV GEN_BETA_CONV)
    (SPECL [mk_abs(ntm,rand(concl pth));
            mk_setenum(parms,`:real`);
            list_mk_abs([ntm;ktm],bod);
            list_mk_abs([ntm;ktm],hbod);
            mk_abs(`z:complex`,
                   subst [`Re z`,nntm; `Im z`,kktm]
                         (limit_variant ktm ntm bod));
            mk_abs(`z:complex`,
                   subst [`Re z`,nntm; `Im z`,kktm]
                         (limit_variant ktm ntm hbod));
            mk_gabs(mk_pair(nntm,kktm),lhand rtm');
            mk_gabs(mk_pair(nntm,kktm),rand rtm')]
     ZEILBERGER)) in
  let th1 =
   MP (GEN_REWRITE_RULE I [IMP_CONJ] th0)
      (CONJ fth0 fth) in
  let th2 = GEN_REWRITE_RULE (RAND_CONV o BINDER_CONV o RAND_CONV o LAND_CONV)
   [GSYM eth] th1 in
  let th3 = GEN_REWRITE_RULE (RAND_CONV o BINDER_CONV o LAND_CONV)
                [SYM pth] th2 in
  let th4 = PURE_REWRITE_RULE[CONJUNCT1(SPEC_ALL IMP_CLAUSES)] th3 in

  let atms = filter (fun a -> not(free_in ntm a)) atm in

  atms,th4;;

(* ------------------------------------------------------------------------- *)
(* Normalize terms to separate out non-constant part (usually linear form).  *)
(* ------------------------------------------------------------------------- *)

let SEPARATE_CONSTANT_CONV =
  let pth = Miz3_inline.prove
   (`x + &(SUC n) = (x + &1) + &n /\
     x + -- &(SUC n) = (x - &1) + -- &n`,
    ("@binding:WZ/wz.ml:1262:12:__miz3_local_58890:0", {miz|parameter x be real;
parameter n be num;
x + &(SUC n) = (x + &1) + &n /\ x + -- &(SUC n) = x - &1 + -- &n by (REWRITE_TAC [GSYM REAL_OF_NUM_SUC] THEN REAL_ARITH_TAC);
|miz})) in
  let conv0 = GEN_REWRITE_CONV I [REAL_ADD_RID; REAL_ARITH `x + -- &0 = x`]
  and conv1 =
   (RAND_CONV(RAND_CONV num_CONV) THENC
    GEN_REWRITE_CONV I [CONJUNCT1 pth]) ORELSEC
   (RAND_CONV(RAND_CONV(RAND_CONV num_CONV)) THENC
    GEN_REWRITE_CONV I [CONJUNCT2 pth]) in
  REAL_POLY_CONV THENC
  PURE_REWRITE_CONV[REAL_ADD_ASSOC] THENC
  REPEATC conv1 THENC TRY_CONV conv0;;

(* ------------------------------------------------------------------------- *)
(* Apply conv to rbinom, rfact, RHS argument of spow.                        *)
(* ------------------------------------------------------------------------- *)

let pat_rfact = `rfact x`
and pat_rbinom = `rbinom(x,y)`
and pat_spow = `x spow y`;;

let APPLY_FBPOW_CONV conv tm =
  if can (term_match [] pat_rfact) tm ||
     can (term_match [] pat_spow) tm
  then RAND_CONV conv tm
  else if can (term_match [] pat_rbinom) tm
  then RAND_CONV(BINOP_CONV conv) tm
  else failwith "APPLY_FBPOW_CONV";;

(* ------------------------------------------------------------------------- *)
(* Expand `rfact(n + &1)` and `rfact(n - &1)`                                *)
(* ------------------------------------------------------------------------- *)

let pth_up = Miz3_inline.prove
 (`~ratty e (n,k)
   ==> ratpolyfun e (\(n,k). p n k) /\ ~(!n k. p n k + &1 = &0)
       ==> rfact(p n k + &1) = (p n k + &1) * rfact(p n k)`,
  ("@binding:WZ/wz.ml:1296:4:pth_up:0", {miz|parameter e be real->bool;
parameter p be real->real->real;
parameter n k be real;
~ratty e (n,k)
==> ratpolyfun e (\(n,k). p n k) /\
    ~(!n k. real_add (p n k) (real_of_num 1) = (real_of_num 0))
==> rfact (real_add (p n k) (real_of_num 1)) =
    real_mul (real_add (p n k) (real_of_num 1)) (rfact (p n k)) [1]
proof
  ~(!n k. real_add (p n k) (real_of_num 1) = (real_of_num 0))
  ==> ratpolyfun e (\(n,k). p n k)
  ==> ~ratty e (n,k)
  ==> rfact (real_add (p n k) (real_of_num 1)) =
      real_mul (real_add (p n k) (real_of_num 1)) (rfact (p n k)) [2]
  proof
    assume ~(!n k. real_add (p n k) (real_of_num 1) = (real_of_num 0)) [3];
    assume ratpolyfun e (\(n,k). p n k) [4];
    assume ~ratty e (n,k) [5];
    p n k = real_neg (real_of_num 1)
    ==> (real_of_num 1) =
    real_mul (real_add (p n k) (real_of_num 1)) (rfact (p n k)) [6]
    proof
      assume p n k = real_neg (real_of_num 1) [7];
      (!w.
           (\(n,k). real_add (p n k) (real_of_num 1)) w =
           (real_of_num 0))
      ==> (real_of_num 1) =
          real_mul (real_of_num 0) (rfact (real_neg (real_of_num 1))) [8]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [FORALL_PAIR_THM]),4,3,7;
      ~(ratpolyfun e (\(n,k). real_add (p n k) (real_of_num 1)) /\
        ~(!w.
              (\(n,k). real_add (p n k) (real_of_num 1)) w =
              (real_of_num 0)))
      ==> (real_of_num 1) =
          real_mul (real_of_num 0) (rfact (real_neg (real_of_num 1))) [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [RATPOLYFUN_ADD; RATPOLYFUN_CONST; RATIONAL_CLOSED]),4,3,7,8;
      ~(ratpolyfun e (\(n,k). real_add (p n k) (real_of_num 1)) /\
        (\(n,k). real_add (p n k) (real_of_num 1)) (n,k) =
        (real_of_num 0) /\
        ~(!w.
              (\(n,k). real_add (p n k) (real_of_num 1)) w =
              (real_of_num 0)))
      ==> (real_of_num 1) =
          real_mul (real_add (p n k) (real_of_num 1)) (rfact (p n k)) [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_ADD_LINV]),4,3,7,9;
      (!p.
           ~(ratpolyfun e p /\
             p (n,k) = (real_of_num 0) /\
             ~(!w. p w = (real_of_num 0))))
      ==> (real_of_num 1) =
          real_mul (real_add (p n k) (real_of_num 1)) (rfact (p n k)) [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC (SPEC (parse_term "(\\(n,k). p n k + &1):real#real->real")))),4,3,7,10;
      ~(?p.
            ratpolyfun e p /\
            p (n,k) = (real_of_num 0) /\
            ~(!w. p w = (real_of_num 0)))
      ==> (real_of_num 1) =
          real_mul (real_add (p n k) (real_of_num 1)) (rfact (p n k)) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [NOT_EXISTS_THM]),4,3,7,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [ratty]))),5,4,3,7,12;
    ~(p n k = real_neg (real_of_num 1))
    ==> real_mul (real_add (p n k) (real_of_num 1)) (rfact (p n k)) =
    real_mul (real_add (p n k) (real_of_num 1)) (rfact (p n k)) [13]
    proof
      assume ~(p n k = real_neg (real_of_num 1)) [14];
    qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC []),5,4,3,14;
    (if p n k = real_neg (real_of_num 1)
     then (real_of_num 1)
     else real_mul (real_add (p n k) (real_of_num 1)) (rfact (p n k))) =
    real_mul (real_add (p n k) (real_of_num 1)) (rfact (p n k)) [15]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),5,4,3,6,13;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [RFACT_STEP_UP]),5,4,3,15;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let pth_down = Miz3_inline.prove
 (`~ratty e (n,k) ==> rfact(p n k - &1) = rfact(p n k) / p n k`,
  ("@binding:WZ/wz.ml:1309:4:pth_down:0", {miz|parameter e be real->bool;
parameter p be real->real->real;
parameter n k be real;
~ratty e (n,k) ==> rfact (p n k - &1) = rfact (p n k) / p n k by REWRITE_TAC [RFACT_STEP_DOWN];
|miz}));;

let RFACT_STEP_CONV nrth =
  let pth_down' = MATCH_MP pth_down nrth
  and pth_up' = MATCH_MP pth_up nrth in
  fun tm ->
    try PART_MATCH lhs pth_down' tm with Failure _ ->
    let th = PART_MATCH (lhs o rand) pth_up' tm in
    let sth = prove(lhand(concl th),
     CONJ_TAC THENL [RATPOLYFUN_TAC; ALL_TAC] THEN
     DISCH_THEN(MP_TAC o SPECL [`&1 / &12345`; `&7 / &44`]) THEN
     CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC) in
    MP th sth;;

(* ------------------------------------------------------------------------- *)
(* Expand `rbinom(n +/- &1,k)`, `rbinom(n,k +/- &1)`                         *)
(* ------------------------------------------------------------------------- *)

let pth_top_down = Miz3_inline.prove
 (`~ratty e (n,k)
   ==> rbinom(p n k - &1,q n k) =
       (p n k - q n k) / p n k * rbinom(p n k,q n k)`,
  ("@binding:WZ/wz.ml:1329:4:pth_top_down:0", {miz|parameter e be real->bool;
parameter p q be real->real->real;
parameter n k be real;
~ratty e (n,k)
==> rbinom (p n k - &1,q n k) =
    (p n k - q n k) / p n k * rbinom (p n k,q n k) by REWRITE_TAC [RBINOM_TOP_STEP_DOWN];
|miz}));;

let pth_both_down = Miz3_inline.prove
 (`~ratty e (n,k)
   ==> rbinom(p n k - &1,q n k - &1) =
       q n k / p n k * rbinom(p n k,q n k)`,
  ("@binding:WZ/wz.ml:1335:4:pth_both_down:0", {miz|parameter e be real->bool;
parameter p q be real->real->real;
parameter n k be real;
~ratty e (n,k)
==> rbinom (p n k - &1,q n k - &1) =
    q n k / p n k * rbinom (p n k,q n k) by REWRITE_TAC [RBINOM_STEP_BOTH_DOWN];
|miz}));;

let pth_both_up,pth_top_up,pth_bottom_up,pth_bottom_down =
  ((Miz3_inline.theorem "@binding:WZ/wz.ml:1341:4:pth_both_up:0" {miz|parameter e be real->bool;
parameter p q be real->real->real;
parameter n k be real;
~ratty e (n,k)
==> (ratpolyfun e (\(n,k). p n k) /\ ratpolyfun e (\(n,k). q n k)) /\
    ~(forall n k. p n k + &1 = &0) /\
    ~(forall n k. q n k + &1 = &0)
==> rbinom (p n k + &1,q n k + &1) =
    (p n k + &1) / (q n k + &1) * rbinom (p n k,q n k)
proof
  now [branch]
    assume ~ratty e (n,k) [hyp];
    assume ratpolyfun e (\(n,k). p n k) [hyp2];
    assume ratpolyfun e (\(n,k). q n k) [hyp3];
    assume ~(forall n k. p n k + &1 = &0) [hyp4];
    assume ~(forall n k. q n k + &1 = &0) [hyp5];
    thus rbinom (p n k + &1,q n k + &1) =
    (p n k + &1) / (q n k + &1) * rbinom (p n k,q n k)
    proof
      ~(q n k + &1 = &0) /\ ~(p n k + &1 = &0) [sufficient2]
      proof
        thus ~(q n k + &1 = &0)
        proof
          ratpolyfun e (\(n,k). (q n k + &1) - &0) /\
          ~(forall p1 p2. (q p1 p2 + &1) - &0 = &0) [sufficient16] by ASM_SIMP_TAC
            [RATPOLYFUN_SUB;
            RATPOLYFUN_ADD;
            RATPOLYFUN_CONST;
            RATIONAL_CLOSED;
            REAL_SUB_RZERO], hyp3, hyp5;
          ratpolyfun e (\(n,k). (q n k + &1) - &0) /\
          ~(forall w. (\(n,k). (q n k + &1) - &0) w = &0) [sufficient15] by ASM_REWRITE_TAC [FORALL_PAIR_THM], hyp2, hyp3, hyp4, hyp5, sufficient16;
          ~(ratpolyfun e (\(n,k). (q n k + &1) - &0) /\
            (q n k + &1) - &0 = &0 /\
            ~(forall w. (\(n,k). (q n k + &1) - &0) w = &0))
          ==> ~((q n k + &1) - &0 = &0) [sufficient14] by MATCH_MP_TAC (TAUT (parse_term "p /\\ ~r ==> ~(p /\\ q /\\ ~r) ==> ~q")), sufficient15;
          ~(ratpolyfun e (\(n,k). (q n k + &1) - &0) /\
            (\(n,k). (q n k + &1) - &0) (n,k) = &0 /\
            ~(forall w. (\(n,k). (q n k + &1) - &0) w = &0))
          ==> ~((q n k + &1) - &0 = &0) [sufficient13] by REWRITE_TAC [], sufficient14;
          (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
          ==> ~((q n k + &1) - &0 = &0) [sufficient12] by DISCH_THEN
            (fun th ->
               W
                 (fun (asl, w) ->
                    MP_TAC
                      (SPEC
                         (mk_gabs ((parse_term "(n:real,k:real)"), (lhand (rand w))))
                         th))), hyp2, hyp3, hyp4, hyp5, sufficient13;
          (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
          ==> ~(q n k + &1 = &0) [sufficient11] by GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM REAL_SUB_0], hyp2, hyp3, hyp4, hyp5, sufficient12;
          ~(exists p. ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0))
          ==> ~(q n k + &1 = &0) [sufficient10] by REWRITE_TAC [NOT_EXISTS_THM], sufficient11;
        qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [ratty])), hyp, hyp2, hyp3, hyp4, hyp5, sufficient10;
        thus ~(p n k + &1 = &0)
        proof
          ratpolyfun e (\(n,k). (p n k + &1) - &0) /\
          ~(forall p1 p2. (p p1 p2 + &1) - &0 = &0) [sufficient9] by ASM_SIMP_TAC
            [RATPOLYFUN_SUB;
            RATPOLYFUN_ADD;
            RATPOLYFUN_CONST;
            RATIONAL_CLOSED;
            REAL_SUB_RZERO], hyp2, hyp4;
          ratpolyfun e (\(n,k). (p n k + &1) - &0) /\
          ~(forall w. (\(n,k). (p n k + &1) - &0) w = &0) [sufficient8] by ASM_REWRITE_TAC [FORALL_PAIR_THM], hyp2, hyp3, hyp4, hyp5, sufficient9;
          ~(ratpolyfun e (\(n,k). (p n k + &1) - &0) /\
            (p n k + &1) - &0 = &0 /\
            ~(forall w. (\(n,k). (p n k + &1) - &0) w = &0))
          ==> ~((p n k + &1) - &0 = &0) [sufficient7] by MATCH_MP_TAC (TAUT (parse_term "p /\\ ~r ==> ~(p /\\ q /\\ ~r) ==> ~q")), sufficient8;
          ~(ratpolyfun e (\(n,k). (p n k + &1) - &0) /\
            (\(n,k). (p n k + &1) - &0) (n,k) = &0 /\
            ~(forall w. (\(n,k). (p n k + &1) - &0) w = &0))
          ==> ~((p n k + &1) - &0 = &0) [sufficient6] by REWRITE_TAC [], sufficient7;
          (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
          ==> ~((p n k + &1) - &0 = &0) [sufficient5] by DISCH_THEN
            (fun th ->
               W
                 (fun (asl, w) ->
                    MP_TAC
                      (SPEC
                         (mk_gabs ((parse_term "(n:real,k:real)"), (lhand (rand w))))
                         th))), hyp2, hyp3, hyp4, hyp5, sufficient6;
          (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
          ==> ~(p n k + &1 = &0) [sufficient4] by GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM REAL_SUB_0], hyp2, hyp3, hyp4, hyp5, sufficient5;
          ~(exists p. ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0))
          ==> ~(p n k + &1 = &0) [sufficient3] by REWRITE_TAC [NOT_EXISTS_THM], sufficient4;
        qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [ratty])), hyp, hyp2, hyp3, hyp4, hyp5, sufficient3;
      end;
    qed by MATCH_MP_TAC RBINOM_STEP_BOTH_UP, sufficient2;
  end;
  now [branch2]
    assume ~ratty e (n,k) [hyp6];
    assume ratpolyfun e (\(n,k). p n k) [hyp7];
    assume ratpolyfun e (\(n,k). q n k) [hyp8];
    assume ~(forall n k. p n k + &1 = &0) [hyp9];
    assume ~(forall n k. p n k + &1 = q n k) [hyp10];
    thus rbinom (p n k + &1,q n k) =
    (p n k + &1) / (p n k - q n k + &1) * rbinom (p n k,q n k)
    proof
      ~(p n k + &1 = &0) /\ ~(p n k + &1 = q n k) [sufficient17]
      proof
        thus ~(p n k + &1 = &0)
        proof
          ratpolyfun e (\(n,k). (p n k + &1) - &0) /\
          ~(forall p1 p2. (p p1 p2 + &1) - &0 = &0) [sufficient32] by ASM_SIMP_TAC
            [RATPOLYFUN_SUB;
            RATPOLYFUN_ADD;
            RATPOLYFUN_CONST;
            RATIONAL_CLOSED;
            REAL_SUB_RZERO], hyp7, hyp9;
          ratpolyfun e (\(n,k). (p n k + &1) - &0) /\
          ~(forall w. (\(n,k). (p n k + &1) - &0) w = &0) [sufficient31] by ASM_REWRITE_TAC [FORALL_PAIR_THM], hyp7, hyp8, hyp9, hyp10, sufficient32;
          ~(ratpolyfun e (\(n,k). (p n k + &1) - &0) /\
            (p n k + &1) - &0 = &0 /\
            ~(forall w. (\(n,k). (p n k + &1) - &0) w = &0))
          ==> ~((p n k + &1) - &0 = &0) [sufficient30] by MATCH_MP_TAC (TAUT (parse_term "p /\\ ~r ==> ~(p /\\ q /\\ ~r) ==> ~q")), sufficient31;
          ~(ratpolyfun e (\(n,k). (p n k + &1) - &0) /\
            (\(n,k). (p n k + &1) - &0) (n,k) = &0 /\
            ~(forall w. (\(n,k). (p n k + &1) - &0) w = &0))
          ==> ~((p n k + &1) - &0 = &0) [sufficient29] by REWRITE_TAC [], sufficient30;
          (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
          ==> ~((p n k + &1) - &0 = &0) [sufficient28] by DISCH_THEN
            (fun th ->
               W
                 (fun (asl, w) ->
                    MP_TAC
                      (SPEC
                         (mk_gabs ((parse_term "(n:real,k:real)"), (lhand (rand w))))
                         th))), hyp7, hyp8, hyp9, hyp10, sufficient29;
          (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
          ==> ~(p n k + &1 = &0) [sufficient27] by GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM REAL_SUB_0], hyp7, hyp8, hyp9, hyp10, sufficient28;
          ~(exists p. ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0))
          ==> ~(p n k + &1 = &0) [sufficient26] by REWRITE_TAC [NOT_EXISTS_THM], sufficient27;
        qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [ratty])), hyp6, hyp7, hyp8, hyp9, hyp10, sufficient26;
        thus ~(p n k + &1 = q n k)
        proof
          ~(forall p1 p2. (p p1 p2 + &1) - q p1 p2 = &0) [sufficient25] by ASM_REWRITE_TAC [REAL_SUB_0], hyp10;
          ratpolyfun e (\(n,k). (p n k + &1) - q n k) /\
          ~(forall p1 p2. (p p1 p2 + &1) - q p1 p2 = &0) [sufficient24] by ASM_SIMP_TAC
            [RATPOLYFUN_SUB;
            RATPOLYFUN_ADD;
            RATPOLYFUN_CONST;
            RATIONAL_CLOSED;
            REAL_SUB_RZERO], hyp7, hyp8, hyp9, hyp10, sufficient25;
          ratpolyfun e (\(n,k). (p n k + &1) - q n k) /\
          ~(forall w. (\(n,k). (p n k + &1) - q n k) w = &0) [sufficient23] by ASM_REWRITE_TAC [FORALL_PAIR_THM], hyp7, hyp8, hyp9, hyp10, sufficient24;
          ~(ratpolyfun e (\(n,k). (p n k + &1) - q n k) /\
            (p n k + &1) - q n k = &0 /\
            ~(forall w. (\(n,k). (p n k + &1) - q n k) w = &0))
          ==> ~((p n k + &1) - q n k = &0) [sufficient22] by MATCH_MP_TAC (TAUT (parse_term "p /\\ ~r ==> ~(p /\\ q /\\ ~r) ==> ~q")), sufficient23;
          ~(ratpolyfun e (\(n,k). (p n k + &1) - q n k) /\
            (\(n,k). (p n k + &1) - q n k) (n,k) = &0 /\
            ~(forall w. (\(n,k). (p n k + &1) - q n k) w = &0))
          ==> ~((p n k + &1) - q n k = &0) [sufficient21] by REWRITE_TAC [], sufficient22;
          (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
          ==> ~((p n k + &1) - q n k = &0) [sufficient20] by DISCH_THEN
            (fun th ->
               W
                 (fun (asl, w) ->
                    MP_TAC
                      (SPEC
                         (mk_gabs ((parse_term "(n:real,k:real)"), (lhand (rand w))))
                         th))), hyp7, hyp8, hyp9, hyp10, sufficient21;
          (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
          ==> ~(p n k + &1 = q n k) [sufficient19] by GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM REAL_SUB_0], hyp7, hyp8, hyp9, hyp10, sufficient20;
          ~(exists p. ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0))
          ==> ~(p n k + &1 = q n k) [sufficient18] by REWRITE_TAC [NOT_EXISTS_THM], sufficient19;
        qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [ratty])), hyp6, hyp7, hyp8, hyp9, hyp10, sufficient18;
      end;
    qed by MATCH_MP_TAC RBINOM_TOP_STEP, sufficient17;
  end;
  now [branch3]
    assume ~ratty e (n,k) [hyp11];
    assume ratpolyfun e (\(n,k). p n k) [hyp12];
    assume ratpolyfun e (\(n,k). q n k) [hyp13];
    assume ~(forall n k. q n k + &1 = &0) [hyp14];
    thus rbinom (p n k,q n k + &1) =
    (p n k - q n k) / (q n k + &1) * rbinom (p n k,q n k)
    proof
      ratpolyfun e (\(n,k). (q n k + &1) - &0) /\
      ~(forall p1 p2. (q p1 p2 + &1) - &0 = &0) [sufficient40] by ASM_SIMP_TAC
        [RATPOLYFUN_SUB;
        RATPOLYFUN_ADD;
        RATPOLYFUN_CONST;
        RATIONAL_CLOSED;
        REAL_SUB_RZERO], hyp13, hyp14;
      ratpolyfun e (\(n,k). (q n k + &1) - &0) /\
      ~(forall w. (\(n,k). (q n k + &1) - &0) w = &0) [sufficient39] by ASM_REWRITE_TAC [FORALL_PAIR_THM], hyp12, hyp13, hyp14, sufficient40;
      ~(ratpolyfun e (\(n,k). (q n k + &1) - &0) /\
        (q n k + &1) - &0 = &0 /\
        ~(forall w. (\(n,k). (q n k + &1) - &0) w = &0))
      ==> ~((q n k + &1) - &0 = &0) [sufficient38] by MATCH_MP_TAC (TAUT (parse_term "p /\\ ~r ==> ~(p /\\ q /\\ ~r) ==> ~q")), sufficient39;
      ~(ratpolyfun e (\(n,k). (q n k + &1) - &0) /\
        (\(n,k). (q n k + &1) - &0) (n,k) = &0 /\
        ~(forall w. (\(n,k). (q n k + &1) - &0) w = &0))
      ==> ~((q n k + &1) - &0 = &0) [sufficient37] by REWRITE_TAC [], sufficient38;
      (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
      ==> ~((q n k + &1) - &0 = &0) [sufficient36] by DISCH_THEN
        (fun th ->
           W
             (fun (asl, w) ->
                MP_TAC
                  (SPEC
                     (mk_gabs ((parse_term "(n:real,k:real)"), (lhand (rand w))))
                     th))), hyp12, hyp13, hyp14, sufficient37;
      (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
      ==> ~(q n k + &1 = &0) [sufficient35] by GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM REAL_SUB_0], hyp12, hyp13, hyp14, sufficient36;
      ~(exists p. ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0))
      ==> ~(q n k + &1 = &0) [sufficient34] by REWRITE_TAC [NOT_EXISTS_THM], sufficient35;
      ~(q n k + &1 = &0) [sufficient33] by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [ratty])), hyp11, hyp12, hyp13, hyp14, sufficient34;
    qed by MATCH_MP_TAC RBINOM_BOTTOM_STEP, sufficient33;
  end;
  now [branch4]
    assume ~ratty e (n,k) [hyp15];
    assume ratpolyfun e (\(n,k). p n k) [hyp16];
    assume ratpolyfun e (\(n,k). q n k) [hyp17];
    assume ~(forall n k. p n k + &1 = q n k) [hyp18];
    thus rbinom (p n k,q n k - &1) =
    q n k / (p n k - q n k + &1) * rbinom (p n k,q n k)
    proof
      ~(forall p1 p2. (p p1 p2 + &1) - q p1 p2 = &0) [sufficient49] by ASM_REWRITE_TAC [REAL_SUB_0], hyp18;
      ratpolyfun e (\(n,k). (p n k + &1) - q n k) /\
      ~(forall p1 p2. (p p1 p2 + &1) - q p1 p2 = &0) [sufficient48] by ASM_SIMP_TAC
        [RATPOLYFUN_SUB;
        RATPOLYFUN_ADD;
        RATPOLYFUN_CONST;
        RATIONAL_CLOSED;
        REAL_SUB_RZERO], hyp16, hyp17, hyp18, sufficient49;
      ratpolyfun e (\(n,k). (p n k + &1) - q n k) /\
      ~(forall w. (\(n,k). (p n k + &1) - q n k) w = &0) [sufficient47] by ASM_REWRITE_TAC [FORALL_PAIR_THM], hyp16, hyp17, hyp18, sufficient48;
      ~(ratpolyfun e (\(n,k). (p n k + &1) - q n k) /\
        (p n k + &1) - q n k = &0 /\
        ~(forall w. (\(n,k). (p n k + &1) - q n k) w = &0))
      ==> ~((p n k + &1) - q n k = &0) [sufficient46] by MATCH_MP_TAC (TAUT (parse_term "p /\\ ~r ==> ~(p /\\ q /\\ ~r) ==> ~q")), sufficient47;
      ~(ratpolyfun e (\(n,k). (p n k + &1) - q n k) /\
        (\(n,k). (p n k + &1) - q n k) (n,k) = &0 /\
        ~(forall w. (\(n,k). (p n k + &1) - q n k) w = &0))
      ==> ~((p n k + &1) - q n k = &0) [sufficient45] by REWRITE_TAC [], sufficient46;
      (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
      ==> ~((p n k + &1) - q n k = &0) [sufficient44] by DISCH_THEN
        (fun th ->
           W
             (fun (asl, w) ->
                MP_TAC
                  (SPEC
                     (mk_gabs ((parse_term "(n:real,k:real)"), (lhand (rand w))))
                     th))), hyp16, hyp17, hyp18, sufficient45;
      (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
      ==> ~(p n k + &1 = q n k) [sufficient43] by GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM REAL_SUB_0], hyp16, hyp17, hyp18, sufficient44;
      ~(exists p. ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0))
      ==> ~(p n k + &1 = q n k) [sufficient42] by REWRITE_TAC [NOT_EXISTS_THM], sufficient43;
      ~(p n k + &1 = q n k) [sufficient41] by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [ratty])), hyp15, hyp16, hyp17, hyp18, sufficient42;
    qed by MATCH_MP_TAC RBINOM_BOTTOM_STEP_DOWN, sufficient41;
  end;
  (~ratty e (n,k)
   ==> (ratpolyfun e (\(n,k). p n k) /\ ratpolyfun e (\(n,k). q n k)) /\
       ~(forall n k. p n k + &1 = &0) /\
       ~(forall n k. q n k + &1 = &0)
   ==> rbinom (p n k + &1,q n k + &1) =
       (p n k + &1) / (q n k + &1) * rbinom (p n k,q n k)) /\
  (~ratty e (n,k)
   ==> (ratpolyfun e (\(n,k). p n k) /\ ratpolyfun e (\(n,k). q n k)) /\
       ~(forall n k. p n k + &1 = &0) /\
       ~(forall n k. p n k + &1 = q n k)
   ==> rbinom (p n k + &1,q n k) =
       (p n k + &1) / (p n k - q n k + &1) * rbinom (p n k,q n k)) /\
  (~ratty e (n,k)
   ==> (ratpolyfun e (\(n,k). p n k) /\ ratpolyfun e (\(n,k). q n k)) /\
       ~(forall n k. q n k + &1 = &0)
   ==> rbinom (p n k,q n k + &1) =
       (p n k - q n k) / (q n k + &1) * rbinom (p n k,q n k)) /\
  (~ratty e (n,k)
   ==> (ratpolyfun e (\(n,k). p n k) /\ ratpolyfun e (\(n,k). q n k)) /\
       ~(forall n k. p n k + &1 = q n k)
   ==> rbinom (p n k,q n k - &1) =
       q n k / (p n k - q n k + &1) * rbinom (p n k,q n k)) [sufficient] by REPEAT STRIP_TAC, branch, branch2, branch3, branch4;
qed by (fun th -> ACCEPT_TAC (List.nth (CONJUNCTS th) 0)), sufficient;
|miz}),(Miz3_inline.theorem "@binding:WZ/wz.ml:1341:16:pth_top_up:0" {miz|parameter e be real->bool;
parameter p q be real->real->real;
parameter n k be real;
~ratty e (n,k)
==> (ratpolyfun e (\(n,k). p n k) /\ ratpolyfun e (\(n,k). q n k)) /\
    ~(forall n k. p n k + &1 = &0) /\
    ~(forall n k. p n k + &1 = q n k)
==> rbinom (p n k + &1,q n k) =
    (p n k + &1) / (p n k - q n k + &1) * rbinom (p n k,q n k)
proof
  now [branch]
    assume ~ratty e (n,k) [hyp];
    assume ratpolyfun e (\(n,k). p n k) [hyp2];
    assume ratpolyfun e (\(n,k). q n k) [hyp3];
    assume ~(forall n k. p n k + &1 = &0) [hyp4];
    assume ~(forall n k. q n k + &1 = &0) [hyp5];
    thus rbinom (p n k + &1,q n k + &1) =
    (p n k + &1) / (q n k + &1) * rbinom (p n k,q n k)
    proof
      ~(q n k + &1 = &0) /\ ~(p n k + &1 = &0) [sufficient2]
      proof
        thus ~(q n k + &1 = &0)
        proof
          ratpolyfun e (\(n,k). (q n k + &1) - &0) /\
          ~(forall p1 p2. (q p1 p2 + &1) - &0 = &0) [sufficient16] by ASM_SIMP_TAC
            [RATPOLYFUN_SUB;
            RATPOLYFUN_ADD;
            RATPOLYFUN_CONST;
            RATIONAL_CLOSED;
            REAL_SUB_RZERO], hyp3, hyp5;
          ratpolyfun e (\(n,k). (q n k + &1) - &0) /\
          ~(forall w. (\(n,k). (q n k + &1) - &0) w = &0) [sufficient15] by ASM_REWRITE_TAC [FORALL_PAIR_THM], hyp2, hyp3, hyp4, hyp5, sufficient16;
          ~(ratpolyfun e (\(n,k). (q n k + &1) - &0) /\
            (q n k + &1) - &0 = &0 /\
            ~(forall w. (\(n,k). (q n k + &1) - &0) w = &0))
          ==> ~((q n k + &1) - &0 = &0) [sufficient14] by MATCH_MP_TAC (TAUT (parse_term "p /\\ ~r ==> ~(p /\\ q /\\ ~r) ==> ~q")), sufficient15;
          ~(ratpolyfun e (\(n,k). (q n k + &1) - &0) /\
            (\(n,k). (q n k + &1) - &0) (n,k) = &0 /\
            ~(forall w. (\(n,k). (q n k + &1) - &0) w = &0))
          ==> ~((q n k + &1) - &0 = &0) [sufficient13] by REWRITE_TAC [], sufficient14;
          (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
          ==> ~((q n k + &1) - &0 = &0) [sufficient12] by DISCH_THEN
            (fun th ->
               W
                 (fun (asl, w) ->
                    MP_TAC
                      (SPEC
                         (mk_gabs ((parse_term "(n:real,k:real)"), (lhand (rand w))))
                         th))), hyp2, hyp3, hyp4, hyp5, sufficient13;
          (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
          ==> ~(q n k + &1 = &0) [sufficient11] by GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM REAL_SUB_0], hyp2, hyp3, hyp4, hyp5, sufficient12;
          ~(exists p. ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0))
          ==> ~(q n k + &1 = &0) [sufficient10] by REWRITE_TAC [NOT_EXISTS_THM], sufficient11;
        qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [ratty])), hyp, hyp2, hyp3, hyp4, hyp5, sufficient10;
        thus ~(p n k + &1 = &0)
        proof
          ratpolyfun e (\(n,k). (p n k + &1) - &0) /\
          ~(forall p1 p2. (p p1 p2 + &1) - &0 = &0) [sufficient9] by ASM_SIMP_TAC
            [RATPOLYFUN_SUB;
            RATPOLYFUN_ADD;
            RATPOLYFUN_CONST;
            RATIONAL_CLOSED;
            REAL_SUB_RZERO], hyp2, hyp4;
          ratpolyfun e (\(n,k). (p n k + &1) - &0) /\
          ~(forall w. (\(n,k). (p n k + &1) - &0) w = &0) [sufficient8] by ASM_REWRITE_TAC [FORALL_PAIR_THM], hyp2, hyp3, hyp4, hyp5, sufficient9;
          ~(ratpolyfun e (\(n,k). (p n k + &1) - &0) /\
            (p n k + &1) - &0 = &0 /\
            ~(forall w. (\(n,k). (p n k + &1) - &0) w = &0))
          ==> ~((p n k + &1) - &0 = &0) [sufficient7] by MATCH_MP_TAC (TAUT (parse_term "p /\\ ~r ==> ~(p /\\ q /\\ ~r) ==> ~q")), sufficient8;
          ~(ratpolyfun e (\(n,k). (p n k + &1) - &0) /\
            (\(n,k). (p n k + &1) - &0) (n,k) = &0 /\
            ~(forall w. (\(n,k). (p n k + &1) - &0) w = &0))
          ==> ~((p n k + &1) - &0 = &0) [sufficient6] by REWRITE_TAC [], sufficient7;
          (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
          ==> ~((p n k + &1) - &0 = &0) [sufficient5] by DISCH_THEN
            (fun th ->
               W
                 (fun (asl, w) ->
                    MP_TAC
                      (SPEC
                         (mk_gabs ((parse_term "(n:real,k:real)"), (lhand (rand w))))
                         th))), hyp2, hyp3, hyp4, hyp5, sufficient6;
          (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
          ==> ~(p n k + &1 = &0) [sufficient4] by GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM REAL_SUB_0], hyp2, hyp3, hyp4, hyp5, sufficient5;
          ~(exists p. ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0))
          ==> ~(p n k + &1 = &0) [sufficient3] by REWRITE_TAC [NOT_EXISTS_THM], sufficient4;
        qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [ratty])), hyp, hyp2, hyp3, hyp4, hyp5, sufficient3;
      end;
    qed by MATCH_MP_TAC RBINOM_STEP_BOTH_UP, sufficient2;
  end;
  now [branch2]
    assume ~ratty e (n,k) [hyp6];
    assume ratpolyfun e (\(n,k). p n k) [hyp7];
    assume ratpolyfun e (\(n,k). q n k) [hyp8];
    assume ~(forall n k. p n k + &1 = &0) [hyp9];
    assume ~(forall n k. p n k + &1 = q n k) [hyp10];
    thus rbinom (p n k + &1,q n k) =
    (p n k + &1) / (p n k - q n k + &1) * rbinom (p n k,q n k)
    proof
      ~(p n k + &1 = &0) /\ ~(p n k + &1 = q n k) [sufficient17]
      proof
        thus ~(p n k + &1 = &0)
        proof
          ratpolyfun e (\(n,k). (p n k + &1) - &0) /\
          ~(forall p1 p2. (p p1 p2 + &1) - &0 = &0) [sufficient32] by ASM_SIMP_TAC
            [RATPOLYFUN_SUB;
            RATPOLYFUN_ADD;
            RATPOLYFUN_CONST;
            RATIONAL_CLOSED;
            REAL_SUB_RZERO], hyp7, hyp9;
          ratpolyfun e (\(n,k). (p n k + &1) - &0) /\
          ~(forall w. (\(n,k). (p n k + &1) - &0) w = &0) [sufficient31] by ASM_REWRITE_TAC [FORALL_PAIR_THM], hyp7, hyp8, hyp9, hyp10, sufficient32;
          ~(ratpolyfun e (\(n,k). (p n k + &1) - &0) /\
            (p n k + &1) - &0 = &0 /\
            ~(forall w. (\(n,k). (p n k + &1) - &0) w = &0))
          ==> ~((p n k + &1) - &0 = &0) [sufficient30] by MATCH_MP_TAC (TAUT (parse_term "p /\\ ~r ==> ~(p /\\ q /\\ ~r) ==> ~q")), sufficient31;
          ~(ratpolyfun e (\(n,k). (p n k + &1) - &0) /\
            (\(n,k). (p n k + &1) - &0) (n,k) = &0 /\
            ~(forall w. (\(n,k). (p n k + &1) - &0) w = &0))
          ==> ~((p n k + &1) - &0 = &0) [sufficient29] by REWRITE_TAC [], sufficient30;
          (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
          ==> ~((p n k + &1) - &0 = &0) [sufficient28] by DISCH_THEN
            (fun th ->
               W
                 (fun (asl, w) ->
                    MP_TAC
                      (SPEC
                         (mk_gabs ((parse_term "(n:real,k:real)"), (lhand (rand w))))
                         th))), hyp7, hyp8, hyp9, hyp10, sufficient29;
          (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
          ==> ~(p n k + &1 = &0) [sufficient27] by GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM REAL_SUB_0], hyp7, hyp8, hyp9, hyp10, sufficient28;
          ~(exists p. ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0))
          ==> ~(p n k + &1 = &0) [sufficient26] by REWRITE_TAC [NOT_EXISTS_THM], sufficient27;
        qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [ratty])), hyp6, hyp7, hyp8, hyp9, hyp10, sufficient26;
        thus ~(p n k + &1 = q n k)
        proof
          ~(forall p1 p2. (p p1 p2 + &1) - q p1 p2 = &0) [sufficient25] by ASM_REWRITE_TAC [REAL_SUB_0], hyp10;
          ratpolyfun e (\(n,k). (p n k + &1) - q n k) /\
          ~(forall p1 p2. (p p1 p2 + &1) - q p1 p2 = &0) [sufficient24] by ASM_SIMP_TAC
            [RATPOLYFUN_SUB;
            RATPOLYFUN_ADD;
            RATPOLYFUN_CONST;
            RATIONAL_CLOSED;
            REAL_SUB_RZERO], hyp7, hyp8, hyp9, hyp10, sufficient25;
          ratpolyfun e (\(n,k). (p n k + &1) - q n k) /\
          ~(forall w. (\(n,k). (p n k + &1) - q n k) w = &0) [sufficient23] by ASM_REWRITE_TAC [FORALL_PAIR_THM], hyp7, hyp8, hyp9, hyp10, sufficient24;
          ~(ratpolyfun e (\(n,k). (p n k + &1) - q n k) /\
            (p n k + &1) - q n k = &0 /\
            ~(forall w. (\(n,k). (p n k + &1) - q n k) w = &0))
          ==> ~((p n k + &1) - q n k = &0) [sufficient22] by MATCH_MP_TAC (TAUT (parse_term "p /\\ ~r ==> ~(p /\\ q /\\ ~r) ==> ~q")), sufficient23;
          ~(ratpolyfun e (\(n,k). (p n k + &1) - q n k) /\
            (\(n,k). (p n k + &1) - q n k) (n,k) = &0 /\
            ~(forall w. (\(n,k). (p n k + &1) - q n k) w = &0))
          ==> ~((p n k + &1) - q n k = &0) [sufficient21] by REWRITE_TAC [], sufficient22;
          (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
          ==> ~((p n k + &1) - q n k = &0) [sufficient20] by DISCH_THEN
            (fun th ->
               W
                 (fun (asl, w) ->
                    MP_TAC
                      (SPEC
                         (mk_gabs ((parse_term "(n:real,k:real)"), (lhand (rand w))))
                         th))), hyp7, hyp8, hyp9, hyp10, sufficient21;
          (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
          ==> ~(p n k + &1 = q n k) [sufficient19] by GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM REAL_SUB_0], hyp7, hyp8, hyp9, hyp10, sufficient20;
          ~(exists p. ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0))
          ==> ~(p n k + &1 = q n k) [sufficient18] by REWRITE_TAC [NOT_EXISTS_THM], sufficient19;
        qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [ratty])), hyp6, hyp7, hyp8, hyp9, hyp10, sufficient18;
      end;
    qed by MATCH_MP_TAC RBINOM_TOP_STEP, sufficient17;
  end;
  now [branch3]
    assume ~ratty e (n,k) [hyp11];
    assume ratpolyfun e (\(n,k). p n k) [hyp12];
    assume ratpolyfun e (\(n,k). q n k) [hyp13];
    assume ~(forall n k. q n k + &1 = &0) [hyp14];
    thus rbinom (p n k,q n k + &1) =
    (p n k - q n k) / (q n k + &1) * rbinom (p n k,q n k)
    proof
      ratpolyfun e (\(n,k). (q n k + &1) - &0) /\
      ~(forall p1 p2. (q p1 p2 + &1) - &0 = &0) [sufficient40] by ASM_SIMP_TAC
        [RATPOLYFUN_SUB;
        RATPOLYFUN_ADD;
        RATPOLYFUN_CONST;
        RATIONAL_CLOSED;
        REAL_SUB_RZERO], hyp13, hyp14;
      ratpolyfun e (\(n,k). (q n k + &1) - &0) /\
      ~(forall w. (\(n,k). (q n k + &1) - &0) w = &0) [sufficient39] by ASM_REWRITE_TAC [FORALL_PAIR_THM], hyp12, hyp13, hyp14, sufficient40;
      ~(ratpolyfun e (\(n,k). (q n k + &1) - &0) /\
        (q n k + &1) - &0 = &0 /\
        ~(forall w. (\(n,k). (q n k + &1) - &0) w = &0))
      ==> ~((q n k + &1) - &0 = &0) [sufficient38] by MATCH_MP_TAC (TAUT (parse_term "p /\\ ~r ==> ~(p /\\ q /\\ ~r) ==> ~q")), sufficient39;
      ~(ratpolyfun e (\(n,k). (q n k + &1) - &0) /\
        (\(n,k). (q n k + &1) - &0) (n,k) = &0 /\
        ~(forall w. (\(n,k). (q n k + &1) - &0) w = &0))
      ==> ~((q n k + &1) - &0 = &0) [sufficient37] by REWRITE_TAC [], sufficient38;
      (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
      ==> ~((q n k + &1) - &0 = &0) [sufficient36] by DISCH_THEN
        (fun th ->
           W
             (fun (asl, w) ->
                MP_TAC
                  (SPEC
                     (mk_gabs ((parse_term "(n:real,k:real)"), (lhand (rand w))))
                     th))), hyp12, hyp13, hyp14, sufficient37;
      (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
      ==> ~(q n k + &1 = &0) [sufficient35] by GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM REAL_SUB_0], hyp12, hyp13, hyp14, sufficient36;
      ~(exists p. ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0))
      ==> ~(q n k + &1 = &0) [sufficient34] by REWRITE_TAC [NOT_EXISTS_THM], sufficient35;
      ~(q n k + &1 = &0) [sufficient33] by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [ratty])), hyp11, hyp12, hyp13, hyp14, sufficient34;
    qed by MATCH_MP_TAC RBINOM_BOTTOM_STEP, sufficient33;
  end;
  now [branch4]
    assume ~ratty e (n,k) [hyp15];
    assume ratpolyfun e (\(n,k). p n k) [hyp16];
    assume ratpolyfun e (\(n,k). q n k) [hyp17];
    assume ~(forall n k. p n k + &1 = q n k) [hyp18];
    thus rbinom (p n k,q n k - &1) =
    q n k / (p n k - q n k + &1) * rbinom (p n k,q n k)
    proof
      ~(forall p1 p2. (p p1 p2 + &1) - q p1 p2 = &0) [sufficient49] by ASM_REWRITE_TAC [REAL_SUB_0], hyp18;
      ratpolyfun e (\(n,k). (p n k + &1) - q n k) /\
      ~(forall p1 p2. (p p1 p2 + &1) - q p1 p2 = &0) [sufficient48] by ASM_SIMP_TAC
        [RATPOLYFUN_SUB;
        RATPOLYFUN_ADD;
        RATPOLYFUN_CONST;
        RATIONAL_CLOSED;
        REAL_SUB_RZERO], hyp16, hyp17, hyp18, sufficient49;
      ratpolyfun e (\(n,k). (p n k + &1) - q n k) /\
      ~(forall w. (\(n,k). (p n k + &1) - q n k) w = &0) [sufficient47] by ASM_REWRITE_TAC [FORALL_PAIR_THM], hyp16, hyp17, hyp18, sufficient48;
      ~(ratpolyfun e (\(n,k). (p n k + &1) - q n k) /\
        (p n k + &1) - q n k = &0 /\
        ~(forall w. (\(n,k). (p n k + &1) - q n k) w = &0))
      ==> ~((p n k + &1) - q n k = &0) [sufficient46] by MATCH_MP_TAC (TAUT (parse_term "p /\\ ~r ==> ~(p /\\ q /\\ ~r) ==> ~q")), sufficient47;
      ~(ratpolyfun e (\(n,k). (p n k + &1) - q n k) /\
        (\(n,k). (p n k + &1) - q n k) (n,k) = &0 /\
        ~(forall w. (\(n,k). (p n k + &1) - q n k) w = &0))
      ==> ~((p n k + &1) - q n k = &0) [sufficient45] by REWRITE_TAC [], sufficient46;
      (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
      ==> ~((p n k + &1) - q n k = &0) [sufficient44] by DISCH_THEN
        (fun th ->
           W
             (fun (asl, w) ->
                MP_TAC
                  (SPEC
                     (mk_gabs ((parse_term "(n:real,k:real)"), (lhand (rand w))))
                     th))), hyp16, hyp17, hyp18, sufficient45;
      (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
      ==> ~(p n k + &1 = q n k) [sufficient43] by GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM REAL_SUB_0], hyp16, hyp17, hyp18, sufficient44;
      ~(exists p. ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0))
      ==> ~(p n k + &1 = q n k) [sufficient42] by REWRITE_TAC [NOT_EXISTS_THM], sufficient43;
      ~(p n k + &1 = q n k) [sufficient41] by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [ratty])), hyp15, hyp16, hyp17, hyp18, sufficient42;
    qed by MATCH_MP_TAC RBINOM_BOTTOM_STEP_DOWN, sufficient41;
  end;
  (~ratty e (n,k)
   ==> (ratpolyfun e (\(n,k). p n k) /\ ratpolyfun e (\(n,k). q n k)) /\
       ~(forall n k. p n k + &1 = &0) /\
       ~(forall n k. q n k + &1 = &0)
   ==> rbinom (p n k + &1,q n k + &1) =
       (p n k + &1) / (q n k + &1) * rbinom (p n k,q n k)) /\
  (~ratty e (n,k)
   ==> (ratpolyfun e (\(n,k). p n k) /\ ratpolyfun e (\(n,k). q n k)) /\
       ~(forall n k. p n k + &1 = &0) /\
       ~(forall n k. p n k + &1 = q n k)
   ==> rbinom (p n k + &1,q n k) =
       (p n k + &1) / (p n k - q n k + &1) * rbinom (p n k,q n k)) /\
  (~ratty e (n,k)
   ==> (ratpolyfun e (\(n,k). p n k) /\ ratpolyfun e (\(n,k). q n k)) /\
       ~(forall n k. q n k + &1 = &0)
   ==> rbinom (p n k,q n k + &1) =
       (p n k - q n k) / (q n k + &1) * rbinom (p n k,q n k)) /\
  (~ratty e (n,k)
   ==> (ratpolyfun e (\(n,k). p n k) /\ ratpolyfun e (\(n,k). q n k)) /\
       ~(forall n k. p n k + &1 = q n k)
   ==> rbinom (p n k,q n k - &1) =
       q n k / (p n k - q n k + &1) * rbinom (p n k,q n k)) [sufficient] by REPEAT STRIP_TAC, branch, branch2, branch3, branch4;
qed by (fun th -> ACCEPT_TAC (List.nth (CONJUNCTS th) 1)), sufficient;
|miz}),(Miz3_inline.theorem "@binding:WZ/wz.ml:1341:27:pth_bottom_up:0" {miz|parameter e be real->bool;
parameter p q be real->real->real;
parameter n k be real;
~ratty e (n,k)
==> (ratpolyfun e (\(n,k). p n k) /\ ratpolyfun e (\(n,k). q n k)) /\
    ~(forall n k. q n k + &1 = &0)
==> rbinom (p n k,q n k + &1) =
    (p n k - q n k) / (q n k + &1) * rbinom (p n k,q n k)
proof
  now [branch]
    assume ~ratty e (n,k) [hyp];
    assume ratpolyfun e (\(n,k). p n k) [hyp2];
    assume ratpolyfun e (\(n,k). q n k) [hyp3];
    assume ~(forall n k. p n k + &1 = &0) [hyp4];
    assume ~(forall n k. q n k + &1 = &0) [hyp5];
    thus rbinom (p n k + &1,q n k + &1) =
    (p n k + &1) / (q n k + &1) * rbinom (p n k,q n k)
    proof
      ~(q n k + &1 = &0) /\ ~(p n k + &1 = &0) [sufficient2]
      proof
        thus ~(q n k + &1 = &0)
        proof
          ratpolyfun e (\(n,k). (q n k + &1) - &0) /\
          ~(forall p1 p2. (q p1 p2 + &1) - &0 = &0) [sufficient16] by ASM_SIMP_TAC
            [RATPOLYFUN_SUB;
            RATPOLYFUN_ADD;
            RATPOLYFUN_CONST;
            RATIONAL_CLOSED;
            REAL_SUB_RZERO], hyp3, hyp5;
          ratpolyfun e (\(n,k). (q n k + &1) - &0) /\
          ~(forall w. (\(n,k). (q n k + &1) - &0) w = &0) [sufficient15] by ASM_REWRITE_TAC [FORALL_PAIR_THM], hyp2, hyp3, hyp4, hyp5, sufficient16;
          ~(ratpolyfun e (\(n,k). (q n k + &1) - &0) /\
            (q n k + &1) - &0 = &0 /\
            ~(forall w. (\(n,k). (q n k + &1) - &0) w = &0))
          ==> ~((q n k + &1) - &0 = &0) [sufficient14] by MATCH_MP_TAC (TAUT (parse_term "p /\\ ~r ==> ~(p /\\ q /\\ ~r) ==> ~q")), sufficient15;
          ~(ratpolyfun e (\(n,k). (q n k + &1) - &0) /\
            (\(n,k). (q n k + &1) - &0) (n,k) = &0 /\
            ~(forall w. (\(n,k). (q n k + &1) - &0) w = &0))
          ==> ~((q n k + &1) - &0 = &0) [sufficient13] by REWRITE_TAC [], sufficient14;
          (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
          ==> ~((q n k + &1) - &0 = &0) [sufficient12] by DISCH_THEN
            (fun th ->
               W
                 (fun (asl, w) ->
                    MP_TAC
                      (SPEC
                         (mk_gabs ((parse_term "(n:real,k:real)"), (lhand (rand w))))
                         th))), hyp2, hyp3, hyp4, hyp5, sufficient13;
          (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
          ==> ~(q n k + &1 = &0) [sufficient11] by GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM REAL_SUB_0], hyp2, hyp3, hyp4, hyp5, sufficient12;
          ~(exists p. ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0))
          ==> ~(q n k + &1 = &0) [sufficient10] by REWRITE_TAC [NOT_EXISTS_THM], sufficient11;
        qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [ratty])), hyp, hyp2, hyp3, hyp4, hyp5, sufficient10;
        thus ~(p n k + &1 = &0)
        proof
          ratpolyfun e (\(n,k). (p n k + &1) - &0) /\
          ~(forall p1 p2. (p p1 p2 + &1) - &0 = &0) [sufficient9] by ASM_SIMP_TAC
            [RATPOLYFUN_SUB;
            RATPOLYFUN_ADD;
            RATPOLYFUN_CONST;
            RATIONAL_CLOSED;
            REAL_SUB_RZERO], hyp2, hyp4;
          ratpolyfun e (\(n,k). (p n k + &1) - &0) /\
          ~(forall w. (\(n,k). (p n k + &1) - &0) w = &0) [sufficient8] by ASM_REWRITE_TAC [FORALL_PAIR_THM], hyp2, hyp3, hyp4, hyp5, sufficient9;
          ~(ratpolyfun e (\(n,k). (p n k + &1) - &0) /\
            (p n k + &1) - &0 = &0 /\
            ~(forall w. (\(n,k). (p n k + &1) - &0) w = &0))
          ==> ~((p n k + &1) - &0 = &0) [sufficient7] by MATCH_MP_TAC (TAUT (parse_term "p /\\ ~r ==> ~(p /\\ q /\\ ~r) ==> ~q")), sufficient8;
          ~(ratpolyfun e (\(n,k). (p n k + &1) - &0) /\
            (\(n,k). (p n k + &1) - &0) (n,k) = &0 /\
            ~(forall w. (\(n,k). (p n k + &1) - &0) w = &0))
          ==> ~((p n k + &1) - &0 = &0) [sufficient6] by REWRITE_TAC [], sufficient7;
          (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
          ==> ~((p n k + &1) - &0 = &0) [sufficient5] by DISCH_THEN
            (fun th ->
               W
                 (fun (asl, w) ->
                    MP_TAC
                      (SPEC
                         (mk_gabs ((parse_term "(n:real,k:real)"), (lhand (rand w))))
                         th))), hyp2, hyp3, hyp4, hyp5, sufficient6;
          (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
          ==> ~(p n k + &1 = &0) [sufficient4] by GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM REAL_SUB_0], hyp2, hyp3, hyp4, hyp5, sufficient5;
          ~(exists p. ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0))
          ==> ~(p n k + &1 = &0) [sufficient3] by REWRITE_TAC [NOT_EXISTS_THM], sufficient4;
        qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [ratty])), hyp, hyp2, hyp3, hyp4, hyp5, sufficient3;
      end;
    qed by MATCH_MP_TAC RBINOM_STEP_BOTH_UP, sufficient2;
  end;
  now [branch2]
    assume ~ratty e (n,k) [hyp6];
    assume ratpolyfun e (\(n,k). p n k) [hyp7];
    assume ratpolyfun e (\(n,k). q n k) [hyp8];
    assume ~(forall n k. p n k + &1 = &0) [hyp9];
    assume ~(forall n k. p n k + &1 = q n k) [hyp10];
    thus rbinom (p n k + &1,q n k) =
    (p n k + &1) / (p n k - q n k + &1) * rbinom (p n k,q n k)
    proof
      ~(p n k + &1 = &0) /\ ~(p n k + &1 = q n k) [sufficient17]
      proof
        thus ~(p n k + &1 = &0)
        proof
          ratpolyfun e (\(n,k). (p n k + &1) - &0) /\
          ~(forall p1 p2. (p p1 p2 + &1) - &0 = &0) [sufficient32] by ASM_SIMP_TAC
            [RATPOLYFUN_SUB;
            RATPOLYFUN_ADD;
            RATPOLYFUN_CONST;
            RATIONAL_CLOSED;
            REAL_SUB_RZERO], hyp7, hyp9;
          ratpolyfun e (\(n,k). (p n k + &1) - &0) /\
          ~(forall w. (\(n,k). (p n k + &1) - &0) w = &0) [sufficient31] by ASM_REWRITE_TAC [FORALL_PAIR_THM], hyp7, hyp8, hyp9, hyp10, sufficient32;
          ~(ratpolyfun e (\(n,k). (p n k + &1) - &0) /\
            (p n k + &1) - &0 = &0 /\
            ~(forall w. (\(n,k). (p n k + &1) - &0) w = &0))
          ==> ~((p n k + &1) - &0 = &0) [sufficient30] by MATCH_MP_TAC (TAUT (parse_term "p /\\ ~r ==> ~(p /\\ q /\\ ~r) ==> ~q")), sufficient31;
          ~(ratpolyfun e (\(n,k). (p n k + &1) - &0) /\
            (\(n,k). (p n k + &1) - &0) (n,k) = &0 /\
            ~(forall w. (\(n,k). (p n k + &1) - &0) w = &0))
          ==> ~((p n k + &1) - &0 = &0) [sufficient29] by REWRITE_TAC [], sufficient30;
          (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
          ==> ~((p n k + &1) - &0 = &0) [sufficient28] by DISCH_THEN
            (fun th ->
               W
                 (fun (asl, w) ->
                    MP_TAC
                      (SPEC
                         (mk_gabs ((parse_term "(n:real,k:real)"), (lhand (rand w))))
                         th))), hyp7, hyp8, hyp9, hyp10, sufficient29;
          (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
          ==> ~(p n k + &1 = &0) [sufficient27] by GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM REAL_SUB_0], hyp7, hyp8, hyp9, hyp10, sufficient28;
          ~(exists p. ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0))
          ==> ~(p n k + &1 = &0) [sufficient26] by REWRITE_TAC [NOT_EXISTS_THM], sufficient27;
        qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [ratty])), hyp6, hyp7, hyp8, hyp9, hyp10, sufficient26;
        thus ~(p n k + &1 = q n k)
        proof
          ~(forall p1 p2. (p p1 p2 + &1) - q p1 p2 = &0) [sufficient25] by ASM_REWRITE_TAC [REAL_SUB_0], hyp10;
          ratpolyfun e (\(n,k). (p n k + &1) - q n k) /\
          ~(forall p1 p2. (p p1 p2 + &1) - q p1 p2 = &0) [sufficient24] by ASM_SIMP_TAC
            [RATPOLYFUN_SUB;
            RATPOLYFUN_ADD;
            RATPOLYFUN_CONST;
            RATIONAL_CLOSED;
            REAL_SUB_RZERO], hyp7, hyp8, hyp9, hyp10, sufficient25;
          ratpolyfun e (\(n,k). (p n k + &1) - q n k) /\
          ~(forall w. (\(n,k). (p n k + &1) - q n k) w = &0) [sufficient23] by ASM_REWRITE_TAC [FORALL_PAIR_THM], hyp7, hyp8, hyp9, hyp10, sufficient24;
          ~(ratpolyfun e (\(n,k). (p n k + &1) - q n k) /\
            (p n k + &1) - q n k = &0 /\
            ~(forall w. (\(n,k). (p n k + &1) - q n k) w = &0))
          ==> ~((p n k + &1) - q n k = &0) [sufficient22] by MATCH_MP_TAC (TAUT (parse_term "p /\\ ~r ==> ~(p /\\ q /\\ ~r) ==> ~q")), sufficient23;
          ~(ratpolyfun e (\(n,k). (p n k + &1) - q n k) /\
            (\(n,k). (p n k + &1) - q n k) (n,k) = &0 /\
            ~(forall w. (\(n,k). (p n k + &1) - q n k) w = &0))
          ==> ~((p n k + &1) - q n k = &0) [sufficient21] by REWRITE_TAC [], sufficient22;
          (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
          ==> ~((p n k + &1) - q n k = &0) [sufficient20] by DISCH_THEN
            (fun th ->
               W
                 (fun (asl, w) ->
                    MP_TAC
                      (SPEC
                         (mk_gabs ((parse_term "(n:real,k:real)"), (lhand (rand w))))
                         th))), hyp7, hyp8, hyp9, hyp10, sufficient21;
          (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
          ==> ~(p n k + &1 = q n k) [sufficient19] by GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM REAL_SUB_0], hyp7, hyp8, hyp9, hyp10, sufficient20;
          ~(exists p. ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0))
          ==> ~(p n k + &1 = q n k) [sufficient18] by REWRITE_TAC [NOT_EXISTS_THM], sufficient19;
        qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [ratty])), hyp6, hyp7, hyp8, hyp9, hyp10, sufficient18;
      end;
    qed by MATCH_MP_TAC RBINOM_TOP_STEP, sufficient17;
  end;
  now [branch3]
    assume ~ratty e (n,k) [hyp11];
    assume ratpolyfun e (\(n,k). p n k) [hyp12];
    assume ratpolyfun e (\(n,k). q n k) [hyp13];
    assume ~(forall n k. q n k + &1 = &0) [hyp14];
    thus rbinom (p n k,q n k + &1) =
    (p n k - q n k) / (q n k + &1) * rbinom (p n k,q n k)
    proof
      ratpolyfun e (\(n,k). (q n k + &1) - &0) /\
      ~(forall p1 p2. (q p1 p2 + &1) - &0 = &0) [sufficient40] by ASM_SIMP_TAC
        [RATPOLYFUN_SUB;
        RATPOLYFUN_ADD;
        RATPOLYFUN_CONST;
        RATIONAL_CLOSED;
        REAL_SUB_RZERO], hyp13, hyp14;
      ratpolyfun e (\(n,k). (q n k + &1) - &0) /\
      ~(forall w. (\(n,k). (q n k + &1) - &0) w = &0) [sufficient39] by ASM_REWRITE_TAC [FORALL_PAIR_THM], hyp12, hyp13, hyp14, sufficient40;
      ~(ratpolyfun e (\(n,k). (q n k + &1) - &0) /\
        (q n k + &1) - &0 = &0 /\
        ~(forall w. (\(n,k). (q n k + &1) - &0) w = &0))
      ==> ~((q n k + &1) - &0 = &0) [sufficient38] by MATCH_MP_TAC (TAUT (parse_term "p /\\ ~r ==> ~(p /\\ q /\\ ~r) ==> ~q")), sufficient39;
      ~(ratpolyfun e (\(n,k). (q n k + &1) - &0) /\
        (\(n,k). (q n k + &1) - &0) (n,k) = &0 /\
        ~(forall w. (\(n,k). (q n k + &1) - &0) w = &0))
      ==> ~((q n k + &1) - &0 = &0) [sufficient37] by REWRITE_TAC [], sufficient38;
      (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
      ==> ~((q n k + &1) - &0 = &0) [sufficient36] by DISCH_THEN
        (fun th ->
           W
             (fun (asl, w) ->
                MP_TAC
                  (SPEC
                     (mk_gabs ((parse_term "(n:real,k:real)"), (lhand (rand w))))
                     th))), hyp12, hyp13, hyp14, sufficient37;
      (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
      ==> ~(q n k + &1 = &0) [sufficient35] by GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM REAL_SUB_0], hyp12, hyp13, hyp14, sufficient36;
      ~(exists p. ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0))
      ==> ~(q n k + &1 = &0) [sufficient34] by REWRITE_TAC [NOT_EXISTS_THM], sufficient35;
      ~(q n k + &1 = &0) [sufficient33] by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [ratty])), hyp11, hyp12, hyp13, hyp14, sufficient34;
    qed by MATCH_MP_TAC RBINOM_BOTTOM_STEP, sufficient33;
  end;
  now [branch4]
    assume ~ratty e (n,k) [hyp15];
    assume ratpolyfun e (\(n,k). p n k) [hyp16];
    assume ratpolyfun e (\(n,k). q n k) [hyp17];
    assume ~(forall n k. p n k + &1 = q n k) [hyp18];
    thus rbinom (p n k,q n k - &1) =
    q n k / (p n k - q n k + &1) * rbinom (p n k,q n k)
    proof
      ~(forall p1 p2. (p p1 p2 + &1) - q p1 p2 = &0) [sufficient49] by ASM_REWRITE_TAC [REAL_SUB_0], hyp18;
      ratpolyfun e (\(n,k). (p n k + &1) - q n k) /\
      ~(forall p1 p2. (p p1 p2 + &1) - q p1 p2 = &0) [sufficient48] by ASM_SIMP_TAC
        [RATPOLYFUN_SUB;
        RATPOLYFUN_ADD;
        RATPOLYFUN_CONST;
        RATIONAL_CLOSED;
        REAL_SUB_RZERO], hyp16, hyp17, hyp18, sufficient49;
      ratpolyfun e (\(n,k). (p n k + &1) - q n k) /\
      ~(forall w. (\(n,k). (p n k + &1) - q n k) w = &0) [sufficient47] by ASM_REWRITE_TAC [FORALL_PAIR_THM], hyp16, hyp17, hyp18, sufficient48;
      ~(ratpolyfun e (\(n,k). (p n k + &1) - q n k) /\
        (p n k + &1) - q n k = &0 /\
        ~(forall w. (\(n,k). (p n k + &1) - q n k) w = &0))
      ==> ~((p n k + &1) - q n k = &0) [sufficient46] by MATCH_MP_TAC (TAUT (parse_term "p /\\ ~r ==> ~(p /\\ q /\\ ~r) ==> ~q")), sufficient47;
      ~(ratpolyfun e (\(n,k). (p n k + &1) - q n k) /\
        (\(n,k). (p n k + &1) - q n k) (n,k) = &0 /\
        ~(forall w. (\(n,k). (p n k + &1) - q n k) w = &0))
      ==> ~((p n k + &1) - q n k = &0) [sufficient45] by REWRITE_TAC [], sufficient46;
      (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
      ==> ~((p n k + &1) - q n k = &0) [sufficient44] by DISCH_THEN
        (fun th ->
           W
             (fun (asl, w) ->
                MP_TAC
                  (SPEC
                     (mk_gabs ((parse_term "(n:real,k:real)"), (lhand (rand w))))
                     th))), hyp16, hyp17, hyp18, sufficient45;
      (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
      ==> ~(p n k + &1 = q n k) [sufficient43] by GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM REAL_SUB_0], hyp16, hyp17, hyp18, sufficient44;
      ~(exists p. ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0))
      ==> ~(p n k + &1 = q n k) [sufficient42] by REWRITE_TAC [NOT_EXISTS_THM], sufficient43;
      ~(p n k + &1 = q n k) [sufficient41] by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [ratty])), hyp15, hyp16, hyp17, hyp18, sufficient42;
    qed by MATCH_MP_TAC RBINOM_BOTTOM_STEP_DOWN, sufficient41;
  end;
  (~ratty e (n,k)
   ==> (ratpolyfun e (\(n,k). p n k) /\ ratpolyfun e (\(n,k). q n k)) /\
       ~(forall n k. p n k + &1 = &0) /\
       ~(forall n k. q n k + &1 = &0)
   ==> rbinom (p n k + &1,q n k + &1) =
       (p n k + &1) / (q n k + &1) * rbinom (p n k,q n k)) /\
  (~ratty e (n,k)
   ==> (ratpolyfun e (\(n,k). p n k) /\ ratpolyfun e (\(n,k). q n k)) /\
       ~(forall n k. p n k + &1 = &0) /\
       ~(forall n k. p n k + &1 = q n k)
   ==> rbinom (p n k + &1,q n k) =
       (p n k + &1) / (p n k - q n k + &1) * rbinom (p n k,q n k)) /\
  (~ratty e (n,k)
   ==> (ratpolyfun e (\(n,k). p n k) /\ ratpolyfun e (\(n,k). q n k)) /\
       ~(forall n k. q n k + &1 = &0)
   ==> rbinom (p n k,q n k + &1) =
       (p n k - q n k) / (q n k + &1) * rbinom (p n k,q n k)) /\
  (~ratty e (n,k)
   ==> (ratpolyfun e (\(n,k). p n k) /\ ratpolyfun e (\(n,k). q n k)) /\
       ~(forall n k. p n k + &1 = q n k)
   ==> rbinom (p n k,q n k - &1) =
       q n k / (p n k - q n k + &1) * rbinom (p n k,q n k)) [sufficient] by REPEAT STRIP_TAC, branch, branch2, branch3, branch4;
qed by (fun th -> ACCEPT_TAC (List.nth (CONJUNCTS th) 2)), sufficient;
|miz}),(Miz3_inline.theorem "@binding:WZ/wz.ml:1341:41:pth_bottom_down:0" {miz|parameter e be real->bool;
parameter p q be real->real->real;
parameter n k be real;
~ratty e (n,k)
==> (ratpolyfun e (\(n,k). p n k) /\ ratpolyfun e (\(n,k). q n k)) /\
    ~(forall n k. p n k + &1 = q n k)
==> rbinom (p n k,q n k - &1) =
    q n k / (p n k - q n k + &1) * rbinom (p n k,q n k)
proof
  now [branch]
    assume ~ratty e (n,k) [hyp];
    assume ratpolyfun e (\(n,k). p n k) [hyp2];
    assume ratpolyfun e (\(n,k). q n k) [hyp3];
    assume ~(forall n k. p n k + &1 = &0) [hyp4];
    assume ~(forall n k. q n k + &1 = &0) [hyp5];
    thus rbinom (p n k + &1,q n k + &1) =
    (p n k + &1) / (q n k + &1) * rbinom (p n k,q n k)
    proof
      ~(q n k + &1 = &0) /\ ~(p n k + &1 = &0) [sufficient2]
      proof
        thus ~(q n k + &1 = &0)
        proof
          ratpolyfun e (\(n,k). (q n k + &1) - &0) /\
          ~(forall p1 p2. (q p1 p2 + &1) - &0 = &0) [sufficient16] by ASM_SIMP_TAC
            [RATPOLYFUN_SUB;
            RATPOLYFUN_ADD;
            RATPOLYFUN_CONST;
            RATIONAL_CLOSED;
            REAL_SUB_RZERO], hyp3, hyp5;
          ratpolyfun e (\(n,k). (q n k + &1) - &0) /\
          ~(forall w. (\(n,k). (q n k + &1) - &0) w = &0) [sufficient15] by ASM_REWRITE_TAC [FORALL_PAIR_THM], hyp2, hyp3, hyp4, hyp5, sufficient16;
          ~(ratpolyfun e (\(n,k). (q n k + &1) - &0) /\
            (q n k + &1) - &0 = &0 /\
            ~(forall w. (\(n,k). (q n k + &1) - &0) w = &0))
          ==> ~((q n k + &1) - &0 = &0) [sufficient14] by MATCH_MP_TAC (TAUT (parse_term "p /\\ ~r ==> ~(p /\\ q /\\ ~r) ==> ~q")), sufficient15;
          ~(ratpolyfun e (\(n,k). (q n k + &1) - &0) /\
            (\(n,k). (q n k + &1) - &0) (n,k) = &0 /\
            ~(forall w. (\(n,k). (q n k + &1) - &0) w = &0))
          ==> ~((q n k + &1) - &0 = &0) [sufficient13] by REWRITE_TAC [], sufficient14;
          (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
          ==> ~((q n k + &1) - &0 = &0) [sufficient12] by DISCH_THEN
            (fun th ->
               W
                 (fun (asl, w) ->
                    MP_TAC
                      (SPEC
                         (mk_gabs ((parse_term "(n:real,k:real)"), (lhand (rand w))))
                         th))), hyp2, hyp3, hyp4, hyp5, sufficient13;
          (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
          ==> ~(q n k + &1 = &0) [sufficient11] by GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM REAL_SUB_0], hyp2, hyp3, hyp4, hyp5, sufficient12;
          ~(exists p. ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0))
          ==> ~(q n k + &1 = &0) [sufficient10] by REWRITE_TAC [NOT_EXISTS_THM], sufficient11;
        qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [ratty])), hyp, hyp2, hyp3, hyp4, hyp5, sufficient10;
        thus ~(p n k + &1 = &0)
        proof
          ratpolyfun e (\(n,k). (p n k + &1) - &0) /\
          ~(forall p1 p2. (p p1 p2 + &1) - &0 = &0) [sufficient9] by ASM_SIMP_TAC
            [RATPOLYFUN_SUB;
            RATPOLYFUN_ADD;
            RATPOLYFUN_CONST;
            RATIONAL_CLOSED;
            REAL_SUB_RZERO], hyp2, hyp4;
          ratpolyfun e (\(n,k). (p n k + &1) - &0) /\
          ~(forall w. (\(n,k). (p n k + &1) - &0) w = &0) [sufficient8] by ASM_REWRITE_TAC [FORALL_PAIR_THM], hyp2, hyp3, hyp4, hyp5, sufficient9;
          ~(ratpolyfun e (\(n,k). (p n k + &1) - &0) /\
            (p n k + &1) - &0 = &0 /\
            ~(forall w. (\(n,k). (p n k + &1) - &0) w = &0))
          ==> ~((p n k + &1) - &0 = &0) [sufficient7] by MATCH_MP_TAC (TAUT (parse_term "p /\\ ~r ==> ~(p /\\ q /\\ ~r) ==> ~q")), sufficient8;
          ~(ratpolyfun e (\(n,k). (p n k + &1) - &0) /\
            (\(n,k). (p n k + &1) - &0) (n,k) = &0 /\
            ~(forall w. (\(n,k). (p n k + &1) - &0) w = &0))
          ==> ~((p n k + &1) - &0 = &0) [sufficient6] by REWRITE_TAC [], sufficient7;
          (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
          ==> ~((p n k + &1) - &0 = &0) [sufficient5] by DISCH_THEN
            (fun th ->
               W
                 (fun (asl, w) ->
                    MP_TAC
                      (SPEC
                         (mk_gabs ((parse_term "(n:real,k:real)"), (lhand (rand w))))
                         th))), hyp2, hyp3, hyp4, hyp5, sufficient6;
          (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
          ==> ~(p n k + &1 = &0) [sufficient4] by GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM REAL_SUB_0], hyp2, hyp3, hyp4, hyp5, sufficient5;
          ~(exists p. ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0))
          ==> ~(p n k + &1 = &0) [sufficient3] by REWRITE_TAC [NOT_EXISTS_THM], sufficient4;
        qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [ratty])), hyp, hyp2, hyp3, hyp4, hyp5, sufficient3;
      end;
    qed by MATCH_MP_TAC RBINOM_STEP_BOTH_UP, sufficient2;
  end;
  now [branch2]
    assume ~ratty e (n,k) [hyp6];
    assume ratpolyfun e (\(n,k). p n k) [hyp7];
    assume ratpolyfun e (\(n,k). q n k) [hyp8];
    assume ~(forall n k. p n k + &1 = &0) [hyp9];
    assume ~(forall n k. p n k + &1 = q n k) [hyp10];
    thus rbinom (p n k + &1,q n k) =
    (p n k + &1) / (p n k - q n k + &1) * rbinom (p n k,q n k)
    proof
      ~(p n k + &1 = &0) /\ ~(p n k + &1 = q n k) [sufficient17]
      proof
        thus ~(p n k + &1 = &0)
        proof
          ratpolyfun e (\(n,k). (p n k + &1) - &0) /\
          ~(forall p1 p2. (p p1 p2 + &1) - &0 = &0) [sufficient32] by ASM_SIMP_TAC
            [RATPOLYFUN_SUB;
            RATPOLYFUN_ADD;
            RATPOLYFUN_CONST;
            RATIONAL_CLOSED;
            REAL_SUB_RZERO], hyp7, hyp9;
          ratpolyfun e (\(n,k). (p n k + &1) - &0) /\
          ~(forall w. (\(n,k). (p n k + &1) - &0) w = &0) [sufficient31] by ASM_REWRITE_TAC [FORALL_PAIR_THM], hyp7, hyp8, hyp9, hyp10, sufficient32;
          ~(ratpolyfun e (\(n,k). (p n k + &1) - &0) /\
            (p n k + &1) - &0 = &0 /\
            ~(forall w. (\(n,k). (p n k + &1) - &0) w = &0))
          ==> ~((p n k + &1) - &0 = &0) [sufficient30] by MATCH_MP_TAC (TAUT (parse_term "p /\\ ~r ==> ~(p /\\ q /\\ ~r) ==> ~q")), sufficient31;
          ~(ratpolyfun e (\(n,k). (p n k + &1) - &0) /\
            (\(n,k). (p n k + &1) - &0) (n,k) = &0 /\
            ~(forall w. (\(n,k). (p n k + &1) - &0) w = &0))
          ==> ~((p n k + &1) - &0 = &0) [sufficient29] by REWRITE_TAC [], sufficient30;
          (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
          ==> ~((p n k + &1) - &0 = &0) [sufficient28] by DISCH_THEN
            (fun th ->
               W
                 (fun (asl, w) ->
                    MP_TAC
                      (SPEC
                         (mk_gabs ((parse_term "(n:real,k:real)"), (lhand (rand w))))
                         th))), hyp7, hyp8, hyp9, hyp10, sufficient29;
          (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
          ==> ~(p n k + &1 = &0) [sufficient27] by GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM REAL_SUB_0], hyp7, hyp8, hyp9, hyp10, sufficient28;
          ~(exists p. ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0))
          ==> ~(p n k + &1 = &0) [sufficient26] by REWRITE_TAC [NOT_EXISTS_THM], sufficient27;
        qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [ratty])), hyp6, hyp7, hyp8, hyp9, hyp10, sufficient26;
        thus ~(p n k + &1 = q n k)
        proof
          ~(forall p1 p2. (p p1 p2 + &1) - q p1 p2 = &0) [sufficient25] by ASM_REWRITE_TAC [REAL_SUB_0], hyp10;
          ratpolyfun e (\(n,k). (p n k + &1) - q n k) /\
          ~(forall p1 p2. (p p1 p2 + &1) - q p1 p2 = &0) [sufficient24] by ASM_SIMP_TAC
            [RATPOLYFUN_SUB;
            RATPOLYFUN_ADD;
            RATPOLYFUN_CONST;
            RATIONAL_CLOSED;
            REAL_SUB_RZERO], hyp7, hyp8, hyp9, hyp10, sufficient25;
          ratpolyfun e (\(n,k). (p n k + &1) - q n k) /\
          ~(forall w. (\(n,k). (p n k + &1) - q n k) w = &0) [sufficient23] by ASM_REWRITE_TAC [FORALL_PAIR_THM], hyp7, hyp8, hyp9, hyp10, sufficient24;
          ~(ratpolyfun e (\(n,k). (p n k + &1) - q n k) /\
            (p n k + &1) - q n k = &0 /\
            ~(forall w. (\(n,k). (p n k + &1) - q n k) w = &0))
          ==> ~((p n k + &1) - q n k = &0) [sufficient22] by MATCH_MP_TAC (TAUT (parse_term "p /\\ ~r ==> ~(p /\\ q /\\ ~r) ==> ~q")), sufficient23;
          ~(ratpolyfun e (\(n,k). (p n k + &1) - q n k) /\
            (\(n,k). (p n k + &1) - q n k) (n,k) = &0 /\
            ~(forall w. (\(n,k). (p n k + &1) - q n k) w = &0))
          ==> ~((p n k + &1) - q n k = &0) [sufficient21] by REWRITE_TAC [], sufficient22;
          (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
          ==> ~((p n k + &1) - q n k = &0) [sufficient20] by DISCH_THEN
            (fun th ->
               W
                 (fun (asl, w) ->
                    MP_TAC
                      (SPEC
                         (mk_gabs ((parse_term "(n:real,k:real)"), (lhand (rand w))))
                         th))), hyp7, hyp8, hyp9, hyp10, sufficient21;
          (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
          ==> ~(p n k + &1 = q n k) [sufficient19] by GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM REAL_SUB_0], hyp7, hyp8, hyp9, hyp10, sufficient20;
          ~(exists p. ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0))
          ==> ~(p n k + &1 = q n k) [sufficient18] by REWRITE_TAC [NOT_EXISTS_THM], sufficient19;
        qed by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [ratty])), hyp6, hyp7, hyp8, hyp9, hyp10, sufficient18;
      end;
    qed by MATCH_MP_TAC RBINOM_TOP_STEP, sufficient17;
  end;
  now [branch3]
    assume ~ratty e (n,k) [hyp11];
    assume ratpolyfun e (\(n,k). p n k) [hyp12];
    assume ratpolyfun e (\(n,k). q n k) [hyp13];
    assume ~(forall n k. q n k + &1 = &0) [hyp14];
    thus rbinom (p n k,q n k + &1) =
    (p n k - q n k) / (q n k + &1) * rbinom (p n k,q n k)
    proof
      ratpolyfun e (\(n,k). (q n k + &1) - &0) /\
      ~(forall p1 p2. (q p1 p2 + &1) - &0 = &0) [sufficient40] by ASM_SIMP_TAC
        [RATPOLYFUN_SUB;
        RATPOLYFUN_ADD;
        RATPOLYFUN_CONST;
        RATIONAL_CLOSED;
        REAL_SUB_RZERO], hyp13, hyp14;
      ratpolyfun e (\(n,k). (q n k + &1) - &0) /\
      ~(forall w. (\(n,k). (q n k + &1) - &0) w = &0) [sufficient39] by ASM_REWRITE_TAC [FORALL_PAIR_THM], hyp12, hyp13, hyp14, sufficient40;
      ~(ratpolyfun e (\(n,k). (q n k + &1) - &0) /\
        (q n k + &1) - &0 = &0 /\
        ~(forall w. (\(n,k). (q n k + &1) - &0) w = &0))
      ==> ~((q n k + &1) - &0 = &0) [sufficient38] by MATCH_MP_TAC (TAUT (parse_term "p /\\ ~r ==> ~(p /\\ q /\\ ~r) ==> ~q")), sufficient39;
      ~(ratpolyfun e (\(n,k). (q n k + &1) - &0) /\
        (\(n,k). (q n k + &1) - &0) (n,k) = &0 /\
        ~(forall w. (\(n,k). (q n k + &1) - &0) w = &0))
      ==> ~((q n k + &1) - &0 = &0) [sufficient37] by REWRITE_TAC [], sufficient38;
      (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
      ==> ~((q n k + &1) - &0 = &0) [sufficient36] by DISCH_THEN
        (fun th ->
           W
             (fun (asl, w) ->
                MP_TAC
                  (SPEC
                     (mk_gabs ((parse_term "(n:real,k:real)"), (lhand (rand w))))
                     th))), hyp12, hyp13, hyp14, sufficient37;
      (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
      ==> ~(q n k + &1 = &0) [sufficient35] by GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM REAL_SUB_0], hyp12, hyp13, hyp14, sufficient36;
      ~(exists p. ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0))
      ==> ~(q n k + &1 = &0) [sufficient34] by REWRITE_TAC [NOT_EXISTS_THM], sufficient35;
      ~(q n k + &1 = &0) [sufficient33] by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [ratty])), hyp11, hyp12, hyp13, hyp14, sufficient34;
    qed by MATCH_MP_TAC RBINOM_BOTTOM_STEP, sufficient33;
  end;
  now [branch4]
    assume ~ratty e (n,k) [hyp15];
    assume ratpolyfun e (\(n,k). p n k) [hyp16];
    assume ratpolyfun e (\(n,k). q n k) [hyp17];
    assume ~(forall n k. p n k + &1 = q n k) [hyp18];
    thus rbinom (p n k,q n k - &1) =
    q n k / (p n k - q n k + &1) * rbinom (p n k,q n k)
    proof
      ~(forall p1 p2. (p p1 p2 + &1) - q p1 p2 = &0) [sufficient49] by ASM_REWRITE_TAC [REAL_SUB_0], hyp18;
      ratpolyfun e (\(n,k). (p n k + &1) - q n k) /\
      ~(forall p1 p2. (p p1 p2 + &1) - q p1 p2 = &0) [sufficient48] by ASM_SIMP_TAC
        [RATPOLYFUN_SUB;
        RATPOLYFUN_ADD;
        RATPOLYFUN_CONST;
        RATIONAL_CLOSED;
        REAL_SUB_RZERO], hyp16, hyp17, hyp18, sufficient49;
      ratpolyfun e (\(n,k). (p n k + &1) - q n k) /\
      ~(forall w. (\(n,k). (p n k + &1) - q n k) w = &0) [sufficient47] by ASM_REWRITE_TAC [FORALL_PAIR_THM], hyp16, hyp17, hyp18, sufficient48;
      ~(ratpolyfun e (\(n,k). (p n k + &1) - q n k) /\
        (p n k + &1) - q n k = &0 /\
        ~(forall w. (\(n,k). (p n k + &1) - q n k) w = &0))
      ==> ~((p n k + &1) - q n k = &0) [sufficient46] by MATCH_MP_TAC (TAUT (parse_term "p /\\ ~r ==> ~(p /\\ q /\\ ~r) ==> ~q")), sufficient47;
      ~(ratpolyfun e (\(n,k). (p n k + &1) - q n k) /\
        (\(n,k). (p n k + &1) - q n k) (n,k) = &0 /\
        ~(forall w. (\(n,k). (p n k + &1) - q n k) w = &0))
      ==> ~((p n k + &1) - q n k = &0) [sufficient45] by REWRITE_TAC [], sufficient46;
      (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
      ==> ~((p n k + &1) - q n k = &0) [sufficient44] by DISCH_THEN
        (fun th ->
           W
             (fun (asl, w) ->
                MP_TAC
                  (SPEC
                     (mk_gabs ((parse_term "(n:real,k:real)"), (lhand (rand w))))
                     th))), hyp16, hyp17, hyp18, sufficient45;
      (forall p. ~(ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0)))
      ==> ~(p n k + &1 = q n k) [sufficient43] by GEN_REWRITE_TAC ((o) RAND_CONV RAND_CONV) [GSYM REAL_SUB_0], hyp16, hyp17, hyp18, sufficient44;
      ~(exists p. ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0))
      ==> ~(p n k + &1 = q n k) [sufficient42] by REWRITE_TAC [NOT_EXISTS_THM], sufficient43;
      ~(p n k + &1 = q n k) [sufficient41] by FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [ratty])), hyp15, hyp16, hyp17, hyp18, sufficient42;
    qed by MATCH_MP_TAC RBINOM_BOTTOM_STEP_DOWN, sufficient41;
  end;
  (~ratty e (n,k)
   ==> (ratpolyfun e (\(n,k). p n k) /\ ratpolyfun e (\(n,k). q n k)) /\
       ~(forall n k. p n k + &1 = &0) /\
       ~(forall n k. q n k + &1 = &0)
   ==> rbinom (p n k + &1,q n k + &1) =
       (p n k + &1) / (q n k + &1) * rbinom (p n k,q n k)) /\
  (~ratty e (n,k)
   ==> (ratpolyfun e (\(n,k). p n k) /\ ratpolyfun e (\(n,k). q n k)) /\
       ~(forall n k. p n k + &1 = &0) /\
       ~(forall n k. p n k + &1 = q n k)
   ==> rbinom (p n k + &1,q n k) =
       (p n k + &1) / (p n k - q n k + &1) * rbinom (p n k,q n k)) /\
  (~ratty e (n,k)
   ==> (ratpolyfun e (\(n,k). p n k) /\ ratpolyfun e (\(n,k). q n k)) /\
       ~(forall n k. q n k + &1 = &0)
   ==> rbinom (p n k,q n k + &1) =
       (p n k - q n k) / (q n k + &1) * rbinom (p n k,q n k)) /\
  (~ratty e (n,k)
   ==> (ratpolyfun e (\(n,k). p n k) /\ ratpolyfun e (\(n,k). q n k)) /\
       ~(forall n k. p n k + &1 = q n k)
   ==> rbinom (p n k,q n k - &1) =
       q n k / (p n k - q n k + &1) * rbinom (p n k,q n k)) [sufficient] by REPEAT STRIP_TAC, branch, branch2, branch3, branch4;
qed by (fun th -> ACCEPT_TAC (List.nth (CONJUNCTS th) 3)), sufficient;
|miz}));;

let RBINOM_STEP_CONV nrth =
  let ths =
    map (C MATCH_MP nrth)
        [pth_top_down; pth_both_down; pth_both_up;
         pth_top_up; pth_bottom_up; pth_bottom_down] in
  let pth_top_down' = el 0 ths
  and pth_both_down' = el 1 ths
  and pth_both_up' = el 2 ths
  and pth_top_up' = el 3 ths
  and pth_bottom_up' = el 4 ths
  and pth_bottom_down' = el 5 ths in
  fun tm ->
    try PART_MATCH lhs pth_both_down' tm with Failure _ ->
    try PART_MATCH lhs pth_top_down' tm with Failure _ ->
    let th = try PART_MATCH (lhs o rand) pth_both_up' tm with Failure _ ->
             try PART_MATCH (lhs o rand) pth_top_up' tm with Failure _ ->
             try PART_MATCH (lhs o rand) pth_bottom_up' tm with Failure _ ->
             PART_MATCH (lhs o rand) pth_bottom_down' tm in
    let sth = prove(lhand(concl th),
     CONJ_TAC THENL [REPEAT CONJ_TAC THEN RATPOLYFUN_TAC; ALL_TAC] THEN
     REPEAT CONJ_TAC THEN TRY REAL_ARITH_TAC THEN DISCH_THEN(fun th ->
       MP_TAC( SPECL [`&1 / &12345`; `&7 / &44`] th) THEN
       MP_TAC( SPECL [`-- &99 / &12`; `&3 / &4`] th) THEN
       MP_TAC( SPECL [`&0`; `&55`] th)) THEN CONV_TAC REAL_RING) in
    MP th sth;;

(* ------------------------------------------------------------------------- *)
(* And the trivial thing for spow.                                           *)
(* ------------------------------------------------------------------------- *)

let SPOW_STEP_CONV =
  GEN_REWRITE_CONV I [SPOW_STEP_UP; SPOW_STEP_DOWN];;

(* ------------------------------------------------------------------------- *)
(* Discharge nonzeroness conditions away from rational varieties.            *)
(* ------------------------------------------------------------------------- *)

let pth_zero = Miz3_inline.prove
 (`!x. ~rational x ==> ~(x = &0)`,
  ("@binding:WZ/wz.ml:1419:4:pth_zero:0", {miz|forall x. ~rational x ==> ~(x = &0) by MESON_TAC [RATIONAL_CLOSED];
|miz}));;

let pth_rfact = Miz3_inline.prove
 (`!x. ~(rational x /\ x <= -- &1) ==> ~(rfact x = &0)`,
  ("@binding:WZ/wz.ml:1423:4:pth_rfact:0", {miz|!x.
    ~(rational x /\ real_le x (real_neg (real_of_num 1)))
    ==> ~(rfact x = (real_of_num 0)) [1]
proof
  let x be real;
  integer x
  ==> ~(rational x /\ real_le x (real_neg (real_of_num 1)))
  ==> ~(integer x /\ real_lt x (real_of_num 0)) [2]
  proof
    assume integer x [3];
    ~real_le x (real_neg (real_of_num 1))
    ==> ~real_le (real_add x (real_of_num 1)) (real_of_num 0) [4]
      by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),3;
    ~real_le x (real_neg (real_of_num 1)) ==> ~real_lt x (real_of_num 0) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [INTEGER_CLOSED; REAL_LT_INTEGERS]),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [RATIONAL_CLOSED]),3,5;
  ~integer x
  ==> ~(rational x /\ real_le x (real_neg (real_of_num 1)))
  ==> ~(integer x /\ real_lt x (real_of_num 0)) [6]
  proof
    assume ~integer x [7];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [RATIONAL_CLOSED]),7;
  ~(rational x /\ real_le x (real_neg (real_of_num 1)))
  ==> ~(integer x /\ real_lt x (real_of_num 0)) [8]
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "integer x")),2,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RFACT_EQ_0]),8;
|miz}));;

let pth_rbinom = Miz3_inline.prove
 (`!x y. ~(rational x /\ x <= -- &1) /\
         ~(rational y /\ y <= -- &1) /\
         ~(rational(x - y) /\ x - y <= -- &1)
         ==> ~(rbinom(x,y) = &0)`,
  ("@binding:WZ/wz.ml:1429:4:pth_rbinom:0", {miz|!x y. (~(rational x /\ x <= -- &1) /\
~(rational y /\ y <= -- &1) /\
~(rational (x - y) /\ x - y <= -- &1)
==> ~(rbinom (x,y) = &0)) by SIMP_TAC [rbinom; REAL_DIV_EQ_0; REAL_ENTIRE; pth_rfact];
|miz}));;

let pth_spow = Miz3_inline.prove
 (`~(x = &0) /\ ~rational y ==> ~(x spow y = &0)`,
  ("@binding:WZ/wz.ml:1436:4:pth_spow:0", {miz|parameter x y be real;
~(x = &0) /\ ~rational y ==> ~(x spow y = &0)
proof
  assume ~(x = &0) /\ ~rational y [hyp];
  ~(x < &0 /\ (exists n. integer n /\ y * pi = (n + &1 / &2) * pi)) [sufficient] by (REWRITE_TAC [REAL_EQ_MUL_RCANCEL; PI_NZ] THEN ASM_MESON_TAC [RATIONAL_CLOSED]), hyp;
qed by ASM_REWRITE_TAC [SPOW_EQ_0; COS_EQ_0], hyp, sufficient;
|miz}));;

let pth_main = Miz3_inline.prove
 (`~ratty e (n,k)
   ==> ratpolyfun e (\(n,k). p n k) /\ ~(?c. !n k. p n k = c)
       ==> ~rational(p n k)`,
  ("@binding:WZ/wz.ml:1442:4:pth_main:0", {miz|parameter e be real->bool;
parameter p be real->real->real;
parameter n k be real;
~ratty e (n,k)
==> ratpolyfun e (\(n,k). p n k) /\ ~(exists c. forall n k. p n k = c)
==> ~rational (p n k)
proof
  (ratpolyfun e (\(n,k). p n k) /\ ~(exists c. forall n k. p n k = c)) /\
  rational (p n k)
  ==> ratty e (n,k) [sufficient2]
  proof
    assume (ratpolyfun e (\(n,k). p n k) /\ ~(exists c. forall n k. p n k = c)) /\
    rational (p n k) [hyp];
    exists p. ratpolyfun e p /\ p (n,k) = &0 /\ ~(forall w. p w = &0) [sufficient3]
    proof
      take \(x,y). p x y - p n k;
      ~(forall w. (\(x,y). p x y - p n k) w = &0) [sufficient4] by (REWRITE_TAC [FORALL_PAIR_THM; REAL_SUB_0] THEN ASM_MESON_TAC []), hyp;
    qed by ASM_SIMP_TAC [RATPOLYFUN_SUB; RATPOLYFUN_CONST; REAL_SUB_REFL], hyp, sufficient4;
  qed by REWRITE_TAC [ratty], sufficient3;
  ~(ratpolyfun e (\(n,k). p n k) /\ ~(exists c. forall n k. p n k = c)
    ==> ~rational (p n k))
  ==> ~ ~ratty e (n,k) [sufficient] by REWRITE_TAC [NOT_IMP], sufficient2;
qed by GEN_REWRITE_TAC I [GSYM CONTRAPOS_THM], sufficient;
|miz}));;

let NONZERO_RATTY_TAC =
  REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
  REWRITE_TAC[REAL_POW_EQ_0; REAL_NEG_EQ_0] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  TRY(GEN_REWRITE_TAC RAND_CONV [SPOW_EQ_0] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1)) THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  (MATCH_MP_TAC pth_rfact ORELSE
   (MATCH_MP_TAC pth_spow THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) ORELSE
   (MATCH_MP_TAC pth_rbinom THEN
    CONJ_TAC THENL [ALL_TAC; CONJ_TAC]) ORELSE
   MATCH_MP_TAC pth_zero) THEN
  TRY(DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_REAL_ARITH_TAC) THEN
  TRY(DISCH_THEN(MP_TAC o CONJUNCT1)) THEN REWRITE_TAC[] THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP pth_main) THEN
  (CONJ_TAC THENL [RATPOLYFUN_TAC; ALL_TAC]) THEN
  DISCH_THEN(CHOOSE_THEN (fun th ->
    MP_TAC (SPECL [`&1 / &12345`; `&7 / &44`] th) THEN
     MP_TAC (SPECL [`-- &99 / &12`; `&3 / &4`] th) THEN
     MP_TAC (SPECL [`&0`; `&55`] th))) THEN
  CONV_TAC REAL_RING;;

let TACTIC_4 (asl,w) =
  let nrth =
    snd(find (can (term_match [] `~ratty e (n,k)` o concl o snd)) asl) in
 (CONV_TAC(ONCE_DEPTH_CONV(APPLY_FBPOW_CONV SEPARATE_CONSTANT_CONV)) THEN
  CONV_TAC(TOP_DEPTH_CONV
    (RFACT_STEP_CONV nrth ORELSEC RBINOM_STEP_CONV nrth ORELSEC
     SPOW_STEP_CONV)) THEN
  CONV_TAC(ONCE_DEPTH_CONV(APPLY_FBPOW_CONV REAL_POLY_CONV)) THEN
  REWRITE_TAC[real_div; REAL_INV_MUL; REAL_INV_INV; REAL_INV_POW] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  W(fun (asl,w) ->
     let itms = find_terms
       (fun t -> is_comb t && rator t = `real_inv`) w in
     SUBGOAL_THEN
      (list_mk_conj (map (fun t -> mk_neg(mk_eq(rand t,`&0`))) itms))
     MP_TAC)
  THENL [NONZERO_RATTY_TAC; SPECIAL_REAL_FIELD_TAC]) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* Arithmetic side conditions.                                               *)
(* ------------------------------------------------------------------------- *)

let pth = (Miz3_inline.theorem "@binding:WZ/wz.ml:1498:4:pth:0" {miz|parameter x y be real;
(&0 <= x /\ &0 <= y) /\ (~(x = &0) \/ ~(y = &0)) ==> ~(x + y = &0) by REAL_ARITH;
|miz})
and real_add_tm = `real_add`
and real_mul_tm = `real_mul`;;

let NONZERO_DIVIS_TAC =
  CONV_TAC(RAND_CONV(LAND_CONV REAL_POLY_CONV)) THEN
  REWRITE_TAC[REAL_ADD_ASSOC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REAL_FIELD
   `a + b = &0 ==> --(inv(b) * a) = inv(b) * b`)) THEN
  REWRITE_TAC[] THEN
  CONV_TAC(RAND_CONV
   (COMB2_CONV (RAND_CONV REAL_POLY_CONV) REAL_RAT_REDUCE_CONV)) THEN
  W(fun (asl,w) ->
    let ts = map lhand (striplist (dest_binop real_add_tm) (lhand(rand w))) in
    let cc = abs_num(num_1 // end_itlist gcd_num (map rat_of_term ts)) in
    DISCH_THEN(MP_TAC o AP_TERM (mk_comb(real_mul_tm,term_of_rat cc)))) THEN
  REWRITE_TAC[] THEN
  CONV_TAC(RAND_CONV
   (COMB2_CONV (RAND_CONV REAL_POLY_CONV) REAL_RAT_REDUCE_CONV)) THEN
  MATCH_MP_TAC(MESON[] `integer a /\ ~(integer b) ==> ~(a = b)`) THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[INTEGER_CLOSED]; ALL_TAC] THEN
  REWRITE_TAC[INTEGER_DIV] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[divides] THEN
  GEN_REWRITE_TAC (RAND_CONV o BINDER_CONV) [EQ_SYM_EQ] THEN
  REWRITE_TAC[MULT_EQ_1] THEN CONV_TAC NUM_REDUCE_CONV;;

let rec NONZERO_INEQ_TAC gl =
 (REWRITE_TAC[REAL_POW_EQ_0; REAL_ENTIRE; DE_MORGAN_THM; ARITH_EQ] THEN
  REPEAT CONJ_TAC THEN
  TRY ASM_REAL_ARITH_TAC THEN
  TRY NONZERO_DIVIS_TAC THEN
  TRY (MATCH_MP_TAC pth THEN CONJ_TAC THENL
        [CONJ_TAC THEN
         REPEAT(ASM_ARITH_TAC ORELSE
                (MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC) ORELSE
                (MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) ORELSE
                (MATCH_MP_TAC REAL_POW_LE THEN CONV_TAC NUM_REDUCE_CONV)) THEN
         NO_TAC;
         ((DISJ1_TAC THEN NONZERO_INEQ_TAC) ORELSE
          (DISJ2_TAC THEN NONZERO_INEQ_TAC))]) THEN
  NONZERO_DIVIS_TAC) gl;;

let NONZERO_ADHOC_TAC =
  REWRITE_TAC[REAL_POW_EQ_0; REAL_ENTIRE; DE_MORGAN_THM; ARITH_EQ] THEN
  REPEAT CONJ_TAC THEN
  CONV_TAC(RAND_CONV(LAND_CONV REAL_POLY_CONV)) THEN
  TRY NONZERO_INEQ_TAC;;

let REAL_CONTINUOUS_ADHOC_TAC =
  REPEAT
   (MATCH_MP_TAC REAL_CONTINUOUS_POW ORELSE
    MATCH_MP_TAC REAL_CONTINUOUS_NEG ORELSE
    (MATCH_MP_TAC REAL_CONTINUOUS_ADD THEN CONJ_TAC) ORELSE
    (MATCH_MP_TAC REAL_CONTINUOUS_SUB THEN CONJ_TAC) ORELSE
    (MATCH_MP_TAC REAL_CONTINUOUS_MUL THEN CONJ_TAC)) THEN
  REWRITE_TAC[REAL_CONTINUOUS_COMPLEX_COMPONENTS_AT;
              REAL_CONTINUOUS_COMPLEX_COMPONENTS_WITHIN] THEN
  REWRITE_TAC[REAL_CONTINUOUS_CONST];;

let REALLIM_NONZERO_TAC =
  REWRITE_TAC[RE; IM] THEN
  REWRITE_TAC[rbinom; RFACT_EQ_0; REAL_ENTIRE; REAL_DIV_EQ_0;
              SPOW_EQ_0; REAL_POW_EQ_0] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  ASM_REAL_ARITH_TAC;;

let REALLIM_INEQ_TAC =
  REWRITE_TAC[RE; IM] THEN ASM_REAL_ARITH_TAC;;

let REALLIM_CONTINUOUS_TAC =
  REPEAT
  (MATCH_MP_TAC REAL_CONTINUOUS_INV_RFACT_COMPOSE_WITHIN ORELSE
   (MATCH_MP_TAC REAL_CONTINUOUS_INV_WITHIN THEN CONJ_TAC THENL
     [ALL_TAC; REALLIM_NONZERO_TAC]) ORELSE
   (MATCH_MP_TAC(REWRITE_RULE[CONJ_ASSOC]
     REAL_CONTINUOUS_RPOW_COMPOSE_WITHIN) THEN
    CONJ_TAC THENL [CONJ_TAC; REALLIM_NONZERO_TAC]) ORELSE
   (MATCH_MP_TAC REAL_CONTINUOUS_MUL THEN CONJ_TAC) ORELSE
   (MATCH_MP_TAC REAL_CONTINUOUS_ADD THEN CONJ_TAC) ORELSE
   (MATCH_MP_TAC REAL_CONTINUOUS_SUB THEN CONJ_TAC) ORELSE
   (MATCH_MP_TAC REAL_CONTINUOUS_NEG) ORELSE
   (MATCH_MP_TAC REAL_CONTINUOUS_POW) ORELSE
   (MATCH_MP_TAC REAL_CONTINUOUS_RFACT_COMPOSE_WITHIN THEN CONJ_TAC THENL
     [ALL_TAC;
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      REALLIM_INEQ_TAC]) ORELSE
   (MATCH_MP_TAC
     (REWRITE_RULE[CONJ_ASSOC] REAL_CONTINUOUS_RBINOM_COMPOSE_WITHIN) THEN
    CONJ_TAC THENL
     [CONJ_TAC;
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      REALLIM_INEQ_TAC])
  ) THEN
  REWRITE_TAC[REAL_CONTINUOUS_COMPLEX_COMPONENTS_WITHIN;
              REAL_CONTINUOUS_CONST] THEN
  NO_TAC;;

let TACTIC_1 =
  REPEAT STRIP_TAC THEN
  REPEAT
   (MATCH_MP_TAC REALLIM_POW ORELSE
    (MATCH_MP_TAC REALLIM_MUL THEN CONJ_TAC) ORELSE
    (MATCH_MP_TAC REALLIM_ADD THEN CONJ_TAC) ORELSE
    (MATCH_MP_TAC REALLIM_SUB THEN CONJ_TAC) ORELSE
    (MATCH_MP_TAC REALLIM_SPOW) ORELSE
    ((MATCH_MP_TAC REALLIM_DIV ORELSE
      MATCH_MP_TAC REALLIM_SPOW_COMPOSE) THEN
     GEN_REWRITE_TAC I [CONJ_ASSOC] THEN CONJ_TAC THENL
      [CONJ_TAC;
       REWRITE_TAC[REAL_OF_NUM_ADD] THEN
       REWRITE_TAC[SPOW_EQ_0; REAL_POW_EQ_0; REAL_ENTIRE; REAL_DIV_EQ_0;
                   COS_NPI; REAL_POW_EQ_0; REAL_NEG_EQ_0] THEN
       CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
       REWRITE_TAC[REAL_OF_NUM_EQ; BINOM_EQ_0; FACT_NZ] THEN
       REWRITE_TAC[GSYM REAL_OF_NUM_LT; GSYM REAL_OF_NUM_LT;
                   GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD;
                   GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
       TRY ASM_REAL_ARITH_TAC THEN
       NONZERO_ADHOC_TAC]) ORELSE
      (MATCH_MP_TAC REALLIM_SPOW_COMPOSE THEN
       ONCE_REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THENL
        [CONJ_TAC;
         REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_ADD] THEN
         ASM_REAL_ARITH_TAC]) ORELSE
    ((MATCH_MP_TAC LIM_RBINOM THEN CONJ_TAC) ORELSE
     (MATCH_MP_TAC LIM_RFACT) ORELSE
     (MATCH_MP_TAC REALLIM_SPOW_COMPOSE THEN REPEAT CONJ_TAC THENL
       [ALL_TAC; ALL_TAC;
        REWRITE_TAC[RE; IM] THEN NONZERO_ADHOC_TAC]) THEN
     REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL])) THEN
  REWRITE_TAC[REALLIM_CONST] THEN
   MATCH_MP_TAC(MESON[REAL_CONTINUOUS_AT]
       `f x = y /\ f real_continuous at x ==> (f ---> y) (at x)`) THEN
  REWRITE_TAC[REAL_CONTINUOUS_COMPLEX_COMPONENTS_AT; RE; IM] THEN
  TRY(GEN_REWRITE_TAC RAND_CONV [GSYM WITHIN_UNIV] THEN
      REALLIM_CONTINUOUS_TAC);;

(* ------------------------------------------------------------------------- *)
(* Assemble the side conditions for ZEILBERGER.                              *)
(* ------------------------------------------------------------------------- *)

let SIDECOND_TAC =
  CONJ_TAC THENL
   [CONJ_TAC THEN REPEAT GEN_TAC THEN TRY DISCH_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
      REPEAT(MATCH_MP_TAC REALLIM_ADD THEN CONJ_TAC) THEN
      MATCH_MP_TAC REALLIM_MUL THEN
      (CONJ_TAC THENL
        [MATCH_MP_TAC(MESON[REAL_CONTINUOUS_AT]
          `f x = y /\ f real_continuous at x ==> (f ---> y) (at x)`) THEN
         (CONJ_TAC THENL [REWRITE_TAC[RE; IM] THEN REFL_TAC; ALL_TAC]) THEN
         REAL_CONTINUOUS_ADHOC_TAC;
         ALL_TAC])] THEN
    TRY TACTIC_1;

    CONJ_TAC THENL
     [CONJ_TAC THEN RATPOLYFUN_TAC;
      CONJ_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(X_GEN_TAC `n:num`) THEN
        REWRITE_TAC[REAL_ENTIRE; REAL_POW_EQ_0; REAL_ENTIRE; REAL_DIV_EQ_0;
                    REAL_OF_NUM_EQ; FACT_NZ; BINOM_EQ_0] THEN
        CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
        REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_LT] THEN
        REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL] THEN
        TRY(DISCH_TAC o check (is_imp o snd)) THEN
        TRY NONZERO_ADHOC_TAC;

        TRY(REPEAT STRIP_TAC THEN TACTIC_4)]]];;

(* ------------------------------------------------------------------------- *)
(* Prove a WZ recurrence from an explicit rational certificate.              *)
(* ------------------------------------------------------------------------- *)

let WZ_PROVE ntm stm rtm ctm atm =
  if ctm = [] then failwith "WZ_PROVE: empty coefficient list";
  let atms,th = WZ_INITIAL_REDUCTIONS ntm stm rtm ctm atm in
  let th' =
    prove
     (rand(concl th),
      MAP_EVERY
       (fun a ->
          ASM_CASES_TAC a THENL
           [ALL_TAC; ASM_REWRITE_TAC[] THEN NO_TAC])
       atms THEN
      MATCH_MP_TAC th THEN
      SIDECOND_TAC) in
  CONV_RULE
   (ONCE_DEPTH_CONV(BINDER_CONV(RAND_CONV OUTPUT_SIMP_CONV))) th';;

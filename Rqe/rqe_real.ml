(* ---------------------------------------------------------------------- *)
(*  Reals                                                                 *)
(* ---------------------------------------------------------------------- *)
let real_ty = `:real`;;
let rx = `x:real`;;
let ry = `y:real`;;
let rz = `z:real`;;
let rzero = `&0`;;
let req = `(=):real->real->bool`;;
let rneq = `(<>):real->real->bool`;;
let rlt = `(<):real->real->bool`;;
let rgt = `(>):real->real->bool`;;
let rle = `(<=):real->real->bool`;;
let rge = `(>=):real->real->bool`;;
let rm = `( * ):real->real->real`;;
let rs = `(-):real->real->real`;;
let rn = `(--):real->real`;;
let rd = `(/):real->real->real`;;
let rp = `(+):real->real->real`;;
let rzero = `&0`;;
let rone = `&1`;;
let rlast = `LAST:(real) list -> real`;;
let rappend = `APPEND:(real) list -> real list -> real list`;;
let mk_rlist l = mk_list (l,real_ty);;

let diffl_tm = `(diffl)`;;
let dest_diffl tm =
  try
    let l,var = dest_comb tm in
    let dp,p' = dest_comb l in
    let d,p = dest_comb dp in
    if not (d = diffl_tm) then failwith "dest_diffl: not a diffl" else
    let _,bod = dest_abs p in
      bod,p'
  with _ -> failwith "dest_diffl";;

let dest_mult =
  try
    dest_binop rm
  with _ -> failwith "dest_mult";;

let mk_mult = mk_binop rm;;

let pow_tm = `(pow)`;;
let dest_pow =
  try
    dest_binop pow_tm
  with _ -> failwith "dest_pow";;

let mk_plus = mk_binop rp;;
let mk_negative = curry mk_comb rn;;

let dest_plus =
  try
    dest_binop rp
  with _ -> failwith "dest_plus";;

let REAL_DENSE = Miz3_inline.prove(
  `!x y. x < y ==> ?z. x < z /\ z < y`,
(* {{{ Proof *)
  ("@binding:Rqe/rqe_real.ml:58:4:REAL_DENSE:0", {miz|!(x:real) (y:real).
    (real_lt:real->real->bool) (x:real) (y:real)
    ==> (?(z:real).
             (real_lt:real->real->bool) (x:real) (z:real) /\
             (real_lt:real->real->bool) (z:real) (y:real)) [1]
proof
  let x y be real;
  assume (real_lt:real->real->bool) (x:real) (y:real) [2];
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_sub:real->real->real) (y:real) (x:real)) [3]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_LT_SUB_LADD; REAL_ADD_LID]),2,2;
  (?(e:real).
       (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real) /\
       (real_lt:real->real->bool) (e:real)
       ((real_sub:real->real->real) (y:real) (x:real)))
  ==> (?(z:real).
           (real_lt:real->real->bool) (x:real) (z:real) /\
           (real_lt:real->real->bool) (z:real) (y:real)) [4]
  proof
    assume ?(e:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (e:real) /\
               (real_lt:real->real->bool) (e:real)
               ((real_sub:real->real->real) (y:real) (x:real)) [5];
    !(e:real).
        (real_lt:real->real->bool) (e:real)
        ((real_sub:real->real->real) (y:real) (x:real))
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (e:real)
        ==> (?(z:real).
                 (real_lt:real->real->bool) (x:real) (z:real) /\
                 (real_lt:real->real->bool) (z:real) (y:real)) [6]
    proof
      let e be real;
      assume (real_lt:real->real->bool) (e:real)
             ((real_sub:real->real->real) (y:real) (x:real)) [7];
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (e:real) [8];
      (real_le:real->real->bool) (x:real) (x:real) [9]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (MATCH_ACCEPT_TAC REAL_LE_REFL),2,8,7;
      (real_le:real->real->bool) (x:real) (x:real) /\
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real) [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (STRIP_TAC),2,8,7,9,8;
      (real_lt:real->real->bool)
      ((real_add:real->real->real) (x:real) ((real_of_num:num->real)0))
      ((real_add:real->real->real) (x:real) (e:real)) [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LET_ADD2),2,8,7,10;
      (real_lt:real->real->bool) (x:real)
      ((real_add:real->real->real) (x:real) (e:real)) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [GSYM REAL_ADD_RID]))),2,8,7,11;
      (real_lt:real->real->bool) (x:real)
      ((real_add:real->real->real) (e:real) (x:real)) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_ADD_SYM]),2,8,7,12;
      (real_lt:real->real->bool) (e:real)
      ((real_add:real->real->real) (y:real)
      ((real_neg:real->real) (x:real))) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM real_sub]),2,8,7,7;
      (real_lt:real->real->bool)
      ((real_add:real->real->real)
       ((real_add:real->real->real) (e:real) (x:real))
      ((real_neg:real->real) (x:real)))
      ((real_add:real->real->real) (y:real)
      ((real_neg:real->real) (x:real))) [15]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_ADD_ASSOC; REAL_ADD_RINV; REAL_ADD_RID]),2,8,7,14;
      (real_lt:real->real->bool)
      ((real_add:real->real->real) (e:real) (x:real))
      (y:real) [16] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_EQ_MP_TAC
  (GEN (parse_term "y:real")
     (GEN (parse_term "z:real")
        (ISPECL [parse_term "y:real"; parse_term "z:real"; parse_term "-- x"]
           REAL_LT_RADD)))),2,8,7,15;
      (real_lt:real->real->bool) (x:real)
      ((real_add:real->real->real) (e:real) (x:real)) /\
      (real_lt:real->real->bool)
      ((real_add:real->real->real) (e:real) (x:real))
      (y:real) [17]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (STRIP_TAC),2,8,7,13,16;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "e + x")),2,8,7,17;
    (?(e:real).
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real) /\
         (real_lt:real->real->bool) (e:real)
         ((real_sub:real->real->real) (y:real) (x:real)))
    ==> (?(z:real).
             (real_lt:real->real->bool) (x:real) (z:real) /\
             (real_lt:real->real->bool) (z:real) (y:real)) [18]
      by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),2,6;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM MP_TAC),2,5,18;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_sub:real->real->real) (y:real) (x:real))
  ==> (?(z:real).
           (real_lt:real->real->bool) (x:real) (z:real) /\
           (real_lt:real->real->bool) (z:real) (y:real)) [19]
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) ASSUME_TAC (MATCH_MP REAL_DOWN))),2,4;
qed by MIZ3_HOL_BRANCHES [""] 2 (CLAIM (parse_term "&0 < y - x")),2,3,19;
|miz}));;
(* }}} *)

let REAL_LT_EXISTS = Miz3_inline.prove(
  `!x. ?y. x < y`,
(* {{{ Proof *)
  ("@binding:Rqe/rqe_real.ml:81:4:REAL_LT_EXISTS:0", {miz|forall x. exists y. x < y
proof
  let x be real;
  take x + &1;
qed by REAL_ARITH_TAC;
|miz}));;
(* }}} *)

let REAL_GT_EXISTS = Miz3_inline.prove(
  `!x. ?y. y < x`,
(* {{{ Proof *)
  ("@binding:Rqe/rqe_real.ml:89:4:REAL_GT_EXISTS:0", {miz|forall x. exists y. y < x
proof
  let x be real;
  take x - &1;
qed by REAL_ARITH_TAC;
|miz}));;
(* }}} *)

let REAL_DIV_DISTRIB_L = prove_by_refinement(
  `!x y z. x / (y * z) = (x / y) * (&1 / z)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/rqe_real.ml:97:4:REAL_DIV_DISTRIB_L:0", {miz|forall x y z. x / (y * z) = x / y * &1 / z by (REWRITE_TAC [real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC);
|miz}))]);;
(* }}} *)

let REAL_DIV_DISTRIB_R = prove_by_refinement(
  `!x y z. x / (y * z) = (&1 / y) * (x / z)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/rqe_real.ml:106:4:REAL_DIV_DISTRIB_R:0", {miz|forall x y z. x / (y * z) = &1 / y * x / z by (REWRITE_TAC [real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC);
|miz}))]);;
(* }}} *)

let REAL_DIV_DISTRIB_2 = prove_by_refinement(
  `!x y z. (x * w) / (y * z) = (x / y) * (w / z)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/rqe_real.ml:115:4:REAL_DIV_DISTRIB_2:0", {miz|parameter w be real;
forall x y z. (x * w) / (y * z) = x / y * w / z by (REWRITE_TAC [real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC);
|miz}))]);;
(* }}} *)

let REAL_DIV_ADD_DISTRIB = prove_by_refinement(
  `!x y z. (x + y) / z = (x / z) + (y / z)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/rqe_real.ml:124:4:REAL_DIV_ADD_DISTRIB:0", {miz|forall x y z. (x + y) / z = x / z + y / z by (REWRITE_TAC [real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC);
|miz}))]);;
(* }}} *)

let DIV_ID = prove_by_refinement(
 `!x. ~(x = &0) ==> (x / x = &1)`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/rqe_real.ml:133:4:DIV_ID:0", {miz|forall x. ~(x = &0) ==> x / x = &1
proof
  let x be real;
  assume ~(x = &0) [hyp];
qed by (REWRITE_TAC [real_div] THEN ASM_MESON_TAC [REAL_MUL_LINV; REAL_MUL_SYM]), hyp;
|miz}))]);;

(* }}} *)

let POS_POW = prove_by_refinement(
 `!c x. &0 < c /\ &0 < x ==> &0 < c * x pow k`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/rqe_real.ml:145:4:POS_POW:0", {miz|parameter k be num;
forall c x. &0 < c /\ &0 < x ==> &0 < c * x pow k by MESON_TAC [REAL_POW_LT; REAL_LT_MUL];
|miz}))]);;

(* }}} *)

let POS_NAT_POW = prove_by_refinement(
 `!c n. 0 < n /\ &0 < c ==> &0 < c * &n pow k`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/rqe_real.ml:155:4:POS_NAT_POW:0", {miz|parameter k be num;
forall c n. 0 < n /\ &0 < c ==> &0 < c * &n pow k by MESON_TAC [REAL_POW_LT; REAL_LT_MUL; REAL_LT];
|miz}))]);;

(* }}} *)

let REAL_NUM_LE_0 = prove_by_refinement(
  `!n. &0 <= (&n)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/rqe_real.ml:165:4:REAL_NUM_LE_0:0", {miz|forall n. &0 <= &n
proof
  &0 <= &0 [base] by REAL_ARITH_TAC;
  now [step]
    let n be num;
    assume &0 <= &n [hyp];
    thus &0 <= &(SUC n) by (REWRITE_TAC [REAL] THEN REAL_ARITH_TAC), hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}))]);;
(* }}} *)

let REAL_ARCH_SIMPLE_LT = prove_by_refinement(
  `!x. ?n. x < &n`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/rqe_real.ml:176:4:REAL_ARCH_SIMPLE_LT:0", {miz|!(x:real).
    ?(n:num).
        (real_lt:real->real->bool) (x:real)
        ((real_of_num:num->real)(n:num)) [1]
proof
  let x be real;
  !(n:num).
      (real_le:real->real->bool) (x:real)
      ((real_of_num:num->real)(n:num))
      ==> (?(n:num).
               (real_lt:real->real->bool) (x:real)
               ((real_of_num:num->real)(n:num))) [2]
  proof
    let n be num;
    assume (real_le:real->real->bool) (x:real)
           ((real_of_num:num->real)(n:num)) [3];
    (real_le:real->real->bool) (x:real)
    ((real_of_num:num->real)(n:num))
    ==> (real_lt:real->real->bool) (x:real)
        ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)1)) [4] from REAL_ARITH_TAC;
    (real_lt:real->real->bool) (x:real)
    ((real_add:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_of_num:num->real)1)) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),3,4;
    (real_lt:real->real->bool) (x:real)
    ((real_of_num:num->real)((SUC:num->num) (n:num))) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL]),3,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "SUC n")),3,6;
qed
  by MIZ3_HOL_BRANCHES [] 1 (CHOOSE_THEN ASSUME_TAC (ISPEC (parse_term "x:real") REAL_ARCH_SIMPLE)),2;
|miz}))]);;
(* }}} *)

let BINOMIAL_LEMMA_LT = prove_by_refinement(
   `!x y. &0 < x /\ &0 < y
           ==> !n. 0 < n ==> x pow n + y pow n <= (x + y) pow n`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/rqe_real.ml:188:4:BINOMIAL_LEMMA_LT:0", {miz|!(x:real) (y:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real)
    ==> (!(n:num).
             0 < (n:num)
             ==> (real_le:real->real->bool)
                 ((real_add:real->real->real)
                  ((real_pow:real->num->real) (x:real) (n:num))
                 ((real_pow:real->num->real) (y:real) (n:num)))
                 ((real_pow:real->num->real)
                  ((real_add:real->real->real) (x:real) (y:real))
                 (n:num))) [1]
proof
  let x y be real;
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real)
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
  ==> (!(n:num).
           0 < (n:num)
           ==> (real_le:real->real->bool)
               ((real_add:real->real->real)
                ((real_pow:real->num->real) (x:real) (n:num))
               ((real_pow:real->num->real) (y:real) (n:num)))
               ((real_pow:real->num->real)
                ((real_add:real->real->real) (x:real) (y:real))
               (n:num))) [2]
  proof
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (y:real) [3];
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real) [4];
    0 < 0
    ==> (real_le:real->real->bool)
        ((real_add:real->real->real)
         ((real_pow:real->num->real) (x:real) 0)
        ((real_pow:real->num->real) (y:real) 0))
        ((real_pow:real->num->real)
         ((real_add:real->real->real) (x:real) (y:real))
        0) [5] by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),4,3;
    !(n:num).
        (0 < (n:num)
         ==> (real_le:real->real->bool)
             ((real_add:real->real->real)
              ((real_pow:real->num->real) (x:real) (n:num))
             ((real_pow:real->num->real) (y:real) (n:num)))
             ((real_pow:real->num->real)
              ((real_add:real->real->real) (x:real) (y:real))
             (n:num)))
        ==> 0 < (SUC:num->num) (n:num)
        ==> (real_le:real->real->bool)
            ((real_add:real->real->real)
             ((real_pow:real->num->real) (x:real)
             ((SUC:num->num) (n:num)))
            ((real_pow:real->num->real) (y:real)
            ((SUC:num->num) (n:num))))
            ((real_pow:real->num->real)
             ((real_add:real->real->real) (x:real) (y:real))
            ((SUC:num->num) (n:num))) [6]
    proof
      let n be num;
      assume 0 < (n:num)
             ==> (real_le:real->real->bool)
                 ((real_add:real->real->real)
                  ((real_pow:real->num->real) (x:real) (n:num))
                 ((real_pow:real->num->real) (y:real) (n:num)))
                 ((real_pow:real->num->real)
                  ((real_add:real->real->real) (x:real) (y:real))
                 (n:num)) [7];
      0 < (SUC:num->num) (n:num)
      ==> (real_le:real->real->bool)
          ((real_add:real->real->real)
           ((real_mul:real->real->real) (x:real)
           ((real_pow:real->num->real) (x:real) (n:num)))
          ((real_mul:real->real->real) (y:real)
          ((real_pow:real->num->real) (y:real) (n:num))))
          ((real_mul:real->real->real)
           ((real_add:real->real->real) (x:real) (y:real))
          ((real_pow:real->num->real)
           ((real_add:real->real->real) (x:real) (y:real))
          (n:num))) [8]
      proof
        assume 0 < (SUC:num->num) (n:num) [9];
        (n:num) = 0
        ==> (real_le:real->real->bool)
            ((real_add:real->real->real)
             ((real_mul:real->real->real) (x:real)
             ((real_pow:real->num->real) (x:real) (n:num)))
            ((real_mul:real->real->real) (y:real)
            ((real_pow:real->num->real) (y:real) (n:num))))
            ((real_mul:real->real->real)
             ((real_add:real->real->real) (x:real) (y:real))
            ((real_pow:real->num->real)
             ((real_add:real->real->real) (x:real) (y:real))
            (n:num))) [10]
        proof
          assume (n:num) = 0 [11];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [real_pow; REAL_MUL_RID; REAL_LE_REFL]),4,3,7,9,11;
        ~((n:num) = 0)
        ==> (real_le:real->real->bool)
            ((real_add:real->real->real)
             ((real_mul:real->real->real) (x:real)
             ((real_pow:real->num->real) (x:real) (n:num)))
            ((real_mul:real->real->real) (y:real)
            ((real_pow:real->num->real) (y:real) (n:num))))
            ((real_mul:real->real->real)
             ((real_add:real->real->real) (x:real) (y:real))
            ((real_pow:real->num->real)
             ((real_add:real->real->real) (x:real) (y:real))
            (n:num))) [12]
        proof
          assume ~((n:num) = 0) [13];
          ~((n:num) = 0) ==> 0 < (n:num) [14]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ARITH_TAC),4,3,7,9;
          0 < (n:num) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),4,3,7,9,13,14;
          (real_le:real->real->bool)
          ((real_add:real->real->real)
           ((real_pow:real->num->real) (x:real) (n:num))
          ((real_pow:real->num->real) (y:real) (n:num)))
          ((real_pow:real->num->real)
           ((real_add:real->real->real) (x:real) (y:real))
          (n:num))
          ==> (real_le:real->real->bool)
              ((real_add:real->real->real)
               ((real_mul:real->real->real) (x:real)
               ((real_pow:real->num->real) (x:real) (n:num)))
              ((real_mul:real->real->real) (y:real)
              ((real_pow:real->num->real) (y:real) (n:num))))
              ((real_mul:real->real->real)
               ((real_add:real->real->real) (x:real) (y:real))
              ((real_pow:real->num->real)
               ((real_add:real->real->real) (x:real) (y:real))
              (n:num))) [16]
          proof
            assume (real_le:real->real->bool)
                   ((real_add:real->real->real)
                   ((real_pow:real->num->real) (x:real) (n:num))
                   ((real_pow:real->num->real) (y:real) (n:num)))
                   ((real_pow:real->num->real)
                   ((real_add:real->real->real) (x:real) (y:real))
                   (n:num)) [17];
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            (x:real) [18]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (FIRST_ASSUM (fun x -> then_ (MP_TAC x) ARITH_TAC)),4,3,7,9,13,17;
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            (y:real) [19]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (FIRST_ASSUM (fun x -> then_ (MP_TAC x) ARITH_TAC)),4,3,7,9,13,17;
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            ((real_pow:real->num->real) (y:real) (n:num)) [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_POW_LE),4,3,7,9,13,17,19;
            (real_le:real->real->bool)
            ((real_pow:real->num->real) (x:real) (n:num))
            ((real_add:real->real->real)
             ((real_pow:real->num->real) (x:real) (n:num))
            ((real_pow:real->num->real) (y:real) (n:num))) [21]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "&0 <= y ==> x <= x + y"))),4,3,7,9,13,17,20;
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            (x:real) /\
            (real_le:real->real->bool)
            ((real_pow:real->num->real) (x:real) (n:num))
            ((real_add:real->real->real)
             ((real_pow:real->num->real) (x:real) (n:num))
            ((real_pow:real->num->real) (y:real) (n:num))) [22]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),4,3,7,9,13,17,18,21;
            (real_le:real->real->bool)
            ((real_mul:real->real->real) (x:real)
            ((real_pow:real->num->real) (x:real) (n:num)))
            ((real_mul:real->real->real) (x:real)
            ((real_add:real->real->real)
             ((real_pow:real->num->real) (x:real) (n:num))
            ((real_pow:real->num->real) (y:real) (n:num)))) [23]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_LMUL),4,3,7,9,13,17,22;
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_pow:real->num->real) (x:real) (n:num)) [24]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_POW_LT),4,3,7,9,13,17,4;
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            ((real_pow:real->num->real) (x:real) (n:num)) [25]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "x < y ==> x <= y"))),4,3,7,9,13,17,24;
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            (y:real) /\
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            ((real_pow:real->num->real) (x:real) (n:num)) [26]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,7,9,13,17,19,25;
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            ((real_mul:real->real->real) (y:real)
            ((real_pow:real->num->real) (x:real) (n:num))) [27]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL),4,3,7,9,13,17,26;
            (real_le:real->real->bool)
            ((real_mul:real->real->real) (y:real)
            ((real_pow:real->num->real) (y:real) (n:num)))
            ((real_add:real->real->real)
             ((real_mul:real->real->real) (y:real)
             ((real_pow:real->num->real) (x:real) (n:num)))
            ((real_mul:real->real->real) (y:real)
            ((real_pow:real->num->real) (y:real) (n:num)))) [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "&0 <= y ==> x <= y + x"))),4,3,7,9,13,17,27;
            (real_le:real->real->bool)
            ((real_mul:real->real->real) (y:real)
            ((real_pow:real->num->real) (y:real) (n:num)))
            ((real_mul:real->real->real) (y:real)
            ((real_add:real->real->real)
             ((real_pow:real->num->real) (x:real) (n:num))
            ((real_pow:real->num->real) (y:real) (n:num)))) [29]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ADD_LDISTRIB]),4,3,7,9,13,17,28;
            (real_le:real->real->bool)
            ((real_mul:real->real->real) (x:real)
            ((real_pow:real->num->real) (x:real) (n:num)))
            ((real_mul:real->real->real) (x:real)
            ((real_add:real->real->real)
             ((real_pow:real->num->real) (x:real) (n:num))
            ((real_pow:real->num->real) (y:real) (n:num)))) /\
            (real_le:real->real->bool)
            ((real_mul:real->real->real) (y:real)
            ((real_pow:real->num->real) (y:real) (n:num)))
            ((real_mul:real->real->real) (y:real)
            ((real_add:real->real->real)
             ((real_pow:real->num->real) (x:real) (n:num))
            ((real_pow:real->num->real) (y:real) (n:num)))) [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,7,9,13,17,23,29;
            (real_le:real->real->bool)
            ((real_add:real->real->real)
             ((real_mul:real->real->real) (x:real)
             ((real_pow:real->num->real) (x:real) (n:num)))
            ((real_mul:real->real->real) (y:real)
            ((real_pow:real->num->real) (y:real) (n:num))))
            ((real_add:real->real->real)
             ((real_mul:real->real->real) (x:real)
             ((real_add:real->real->real)
              ((real_pow:real->num->real) (x:real) (n:num))
             ((real_pow:real->num->real) (y:real) (n:num))))
            ((real_mul:real->real->real) (y:real)
            ((real_add:real->real->real)
             ((real_pow:real->num->real) (x:real) (n:num))
            ((real_pow:real->num->real) (y:real) (n:num))))) [31]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_ADD2),4,3,7,9,13,17,30;
            (real_le:real->real->bool)
            ((real_add:real->real->real)
             ((real_mul:real->real->real) (x:real)
             ((real_pow:real->num->real) (x:real) (n:num)))
            ((real_mul:real->real->real) (y:real)
            ((real_pow:real->num->real) (y:real) (n:num))))
            ((real_mul:real->real->real)
             ((real_add:real->real->real) (x:real) (y:real))
            ((real_add:real->real->real)
             ((real_pow:real->num->real) (x:real) (n:num))
            ((real_pow:real->num->real) (y:real) (n:num)))) [32]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ADD_RDISTRIB]),4,3,7,9,13,17,31;
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (x:real)
            ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                (y:real)
            ==> (0 < (n:num)
                 ==> (real_le:real->real->bool)
                     ((real_add:real->real->real)
                      ((real_pow:real->num->real) (x:real) (n:num))
                     ((real_pow:real->num->real) (y:real) (n:num)))
                     ((real_pow:real->num->real)
                      ((real_add:real->real->real) (x:real) (y:real))
                     (n:num)))
            ==> 0 < (SUC:num->num) (n:num)
            ==> ~((n:num) = 0)
            ==> (real_le:real->real->bool)
                ((real_add:real->real->real)
                 ((real_pow:real->num->real) (x:real) (n:num))
                ((real_pow:real->num->real) (y:real) (n:num)))
                ((real_pow:real->num->real)
                 ((real_add:real->real->real) (x:real) (y:real))
                (n:num))
            ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
                ((real_add:real->real->real) (x:real) (y:real)) [33]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),4,3,7,9,13,17;
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            ((real_add:real->real->real) (x:real) (y:real)) [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EVERY_ASSUM MP_TAC),4,3,7,9,13,17,33;
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            ((real_add:real->real->real) (x:real) (y:real)) /\
            (real_le:real->real->bool)
            ((real_add:real->real->real)
             ((real_pow:real->num->real) (x:real) (n:num))
            ((real_pow:real->num->real) (y:real) (n:num)))
            ((real_pow:real->num->real)
             ((real_add:real->real->real) (x:real) (y:real))
            (n:num)) [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,7,9,13,17,34,17;
            (real_le:real->real->bool)
            ((real_mul:real->real->real)
             ((real_add:real->real->real) (x:real) (y:real))
            ((real_add:real->real->real)
             ((real_pow:real->num->real) (x:real) (n:num))
            ((real_pow:real->num->real) (y:real) (n:num))))
            ((real_mul:real->real->real)
             ((real_add:real->real->real) (x:real) (y:real))
            ((real_pow:real->num->real)
             ((real_add:real->real->real) (x:real) (y:real))
            (n:num))) [36]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_LMUL),4,3,7,9,13,17,35;
            (real_le:real->real->bool)
            ((real_add:real->real->real)
             ((real_mul:real->real->real) (x:real)
             ((real_pow:real->num->real) (x:real) (n:num)))
            ((real_mul:real->real->real) (y:real)
            ((real_pow:real->num->real) (y:real) (n:num))))
            ((real_mul:real->real->real)
             ((real_add:real->real->real) (x:real) (y:real))
            ((real_add:real->real->real)
             ((real_pow:real->num->real) (x:real) (n:num))
            ((real_pow:real->num->real) (y:real) (n:num)))) /\
            (real_le:real->real->bool)
            ((real_mul:real->real->real)
             ((real_add:real->real->real) (x:real) (y:real))
            ((real_add:real->real->real)
             ((real_pow:real->num->real) (x:real) (n:num))
            ((real_pow:real->num->real) (y:real) (n:num))))
            ((real_mul:real->real->real)
             ((real_add:real->real->real) (x:real) (y:real))
            ((real_pow:real->num->real)
             ((real_add:real->real->real) (x:real) (y:real))
            (n:num))) [37]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),4,3,7,9,13,17,32,36;
            ?(y':real).
                (real_le:real->real->bool)
                ((real_add:real->real->real)
                 ((real_mul:real->real->real) (x:real)
                 ((real_pow:real->num->real) (x:real) (n:num)))
                ((real_mul:real->real->real) (y:real)
                ((real_pow:real->num->real) (y:real) (n:num))))
                (y':real) /\
                (real_le:real->real->bool) (y':real)
                ((real_mul:real->real->real)
                 ((real_add:real->real->real) (x:real) (y:real))
                ((real_pow:real->num->real)
                 ((real_add:real->real->real) (x:real) (y:real))
                (n:num))) [38]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(x + y) * (x pow n + y pow n)")),4,3,7,9,13,17,37;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),4,3,7,9,13,17,38;
          0 < (n:num)
          ==> (real_le:real->real->bool)
              ((real_add:real->real->real)
               ((real_mul:real->real->real) (x:real)
               ((real_pow:real->num->real) (x:real) (n:num)))
              ((real_mul:real->real->real) (y:real)
              ((real_pow:real->num->real) (y:real) (n:num))))
              ((real_mul:real->real->real)
               ((real_add:real->real->real) (x:real) (y:real))
              ((real_pow:real->num->real)
               ((real_add:real->real->real) (x:real) (y:real))
              (n:num))) [39]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (fun x -> FIRST_ASSUM (fun y -> ASSUME_TAC (MATCH_MP y x)))),4,3,7,9,13,16;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CLAIM (parse_term "0 < n")),4,3,7,9,13,15,39;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CASES_ON (parse_term "n = 0")),4,3,7,9,10,12;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [real_pow]),4,3,7,8;
  qed by MIZ3_HOL_BRANCHES [""; ""] 2 (INDUCT_TAC),4,3,5,6;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}))]);;

(* }}} *)

let BINOMIAL_LEMMA = prove_by_refinement(
   `!x y. &0 <= x /\ &0 <= y
           ==> !n. 0 < n ==> x pow n + y pow n <= (x + y) pow n`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/rqe_real.ml:233:4:BINOMIAL_LEMMA:0", {miz|!(x:real) (y:real).
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real)
    ==> (!(n:num).
             0 < (n:num)
             ==> (real_le:real->real->bool)
                 ((real_add:real->real->real)
                  ((real_pow:real->num->real) (x:real) (n:num))
                 ((real_pow:real->num->real) (y:real) (n:num)))
                 ((real_pow:real->num->real)
                  ((real_add:real->real->real) (x:real) (y:real))
                 (n:num))) [1]
proof
  let x y be real;
  (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real)
  ==> (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
  ==> (!(n:num).
           0 < (n:num)
           ==> (real_le:real->real->bool)
               ((real_add:real->real->real)
                ((real_pow:real->num->real) (x:real) (n:num))
               ((real_pow:real->num->real) (y:real) (n:num)))
               ((real_pow:real->num->real)
                ((real_add:real->real->real) (x:real) (y:real))
               (n:num))) [2]
  proof
    assume (real_le:real->real->bool) ((real_of_num:num->real)0)
           (y:real) [3];
    assume (real_le:real->real->bool) ((real_of_num:num->real)0)
           (x:real) [4];
    (x:real) = (real_of_num:num->real)0 \/
    (y:real) = (real_of_num:num->real)0
    ==> (!(n:num).
             0 < (n:num)
             ==> (real_le:real->real->bool)
                 ((real_add:real->real->real)
                  ((real_pow:real->num->real) (x:real) (n:num))
                 ((real_pow:real->num->real) (y:real) (n:num)))
                 ((real_pow:real->num->real)
                  ((real_add:real->real->real) (x:real) (y:real))
                 (n:num))) [5]
    proof
      assume (x:real) = (real_of_num:num->real)0 \/
             (y:real) = (real_of_num:num->real)0 [6];
      (x:real) = (real_of_num:num->real)0
      ==> (!(n:num).
               0 < (n:num)
               ==> (real_le:real->real->bool)
                   ((real_add:real->real->real)
                    ((real_pow:real->num->real) (x:real) (n:num))
                   ((real_pow:real->num->real) (y:real) (n:num)))
                   ((real_pow:real->num->real)
                    ((real_add:real->real->real) (x:real) (y:real))
                   (n:num))) [7]
      proof
        assume (x:real) = (real_of_num:num->real)0 [8];
        !(n:num).
            0 < (n:num)
            ==> (real_le:real->real->bool)
                ((real_add:real->real->real)
                 ((real_pow:real->num->real) ((real_of_num:num->real)0)
                 (n:num))
                ((real_pow:real->num->real) (y:real) (n:num)))
                ((real_pow:real->num->real) (y:real) (n:num)) [9]
        proof
          let n be num;
          assume 0 < (n:num) [10];
          0 < (n:num)
          ==> (n:num) = (SUC:num->num) ((PRE:num->num) (n:num)) [11]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),4,3,8;
          (n:num) = (SUC:num->num) ((PRE:num->num) (n:num)) [12]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),4,3,8,10,11;
          (n:num) = (SUC:num->num) ((PRE:num->num) (n:num))
          ==> (real_le:real->real->bool)
              ((real_add:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)0)
               (n:num))
              ((real_pow:real->num->real) (y:real) (n:num)))
              ((real_pow:real->num->real) (y:real) (n:num)) [13]
          proof
            assume (n:num) = (SUC:num->num) ((PRE:num->num) (n:num)) [14];
            (real_le:real->real->bool)
            ((real_add:real->real->real)
             ((real_pow:real->num->real) ((real_of_num:num->real)0)
             ((SUC:num->num) ((PRE:num->num) (n:num))))
            ((real_pow:real->num->real) (y:real)
            ((SUC:num->num) ((PRE:num->num) (n:num)))))
            ((real_pow:real->num->real) (y:real)
            ((SUC:num->num) ((PRE:num->num) (n:num)))) [15]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [POW_0; REAL_ADD_LID; real_pow; REAL_LE_REFL]),4,3,8,10,14;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_ASM_REWRITE_TAC []),4,3,8,10,14,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CLAIM (parse_term "n = SUC (PRE n)")),4,3,8,10,12,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [real_pow; REAL_ADD_LID; POW_0]),4,3,8,9;
      (y:real) = (real_of_num:num->real)0
      ==> (!(n:num).
               0 < (n:num)
               ==> (real_le:real->real->bool)
                   ((real_add:real->real->real)
                    ((real_pow:real->num->real) (x:real) (n:num))
                   ((real_pow:real->num->real) (y:real) (n:num)))
                   ((real_pow:real->num->real)
                    ((real_add:real->real->real) (x:real) (y:real))
                   (n:num))) [16]
      proof
        assume (y:real) = (real_of_num:num->real)0 [17];
        !(n:num).
            0 < (n:num)
            ==> (real_le:real->real->bool)
                ((real_add:real->real->real)
                 ((real_pow:real->num->real) (x:real) (n:num))
                ((real_pow:real->num->real) (y:real) (n:num)))
                ((real_pow:real->num->real)
                 ((real_add:real->real->real) (x:real) (y:real))
                (n:num)) [18]
        proof
          let n be num;
          assume 0 < (n:num) [19];
          0 < (n:num)
          ==> (n:num) = (SUC:num->num) ((PRE:num->num) (n:num)) [20]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),4,3,17;
          (n:num) = (SUC:num->num) ((PRE:num->num) (n:num)) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),4,3,17,19,20;
          (n:num) = (SUC:num->num) ((PRE:num->num) (n:num))
          ==> (real_le:real->real->bool)
              ((real_add:real->real->real)
               ((real_pow:real->num->real) (x:real) (n:num))
              ((real_pow:real->num->real) (y:real) (n:num)))
              ((real_pow:real->num->real)
               ((real_add:real->real->real) (x:real) (y:real))
              (n:num)) [22]
          proof
            assume (n:num) = (SUC:num->num) ((PRE:num->num) (n:num)) [23];
            (real_le:real->real->bool)
            ((real_add:real->real->real)
             ((real_pow:real->num->real) (x:real)
             ((SUC:num->num) ((PRE:num->num) (n:num))))
            ((real_pow:real->num->real) ((real_of_num:num->real)0)
            ((SUC:num->num) ((PRE:num->num) (n:num)))))
            ((real_pow:real->num->real)
             ((real_add:real->real->real) (x:real)
             ((real_of_num:num->real)0))
            ((SUC:num->num) ((PRE:num->num) (n:num)))) [24]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [POW_0; REAL_ADD_LID; REAL_ADD_RID; real_pow; REAL_LE_REFL]),4,3,17,19,23;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_ASM_REWRITE_TAC []),4,3,17,19,23,24;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CLAIM (parse_term "n = SUC (PRE n)")),4,3,17,19,21,22;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),4,3,17,18;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (POP_ASSUM DISJ_CASES_TAC),4,3,6,7,16;
    ~((x:real) = (real_of_num:num->real)0 \/
      (y:real) = (real_of_num:num->real)0)
    ==> (!(n:num).
             0 < (n:num)
             ==> (real_le:real->real->bool)
                 ((real_add:real->real->real)
                  ((real_pow:real->num->real) (x:real) (n:num))
                 ((real_pow:real->num->real) (y:real) (n:num)))
                 ((real_pow:real->num->real)
                  ((real_add:real->real->real) (x:real) (y:real))
                 (n:num))) [25]
    proof
      assume ~((x:real) = (real_of_num:num->real)0 \/
               (y:real) = (real_of_num:num->real)0) [26];
      ~((y:real) = (real_of_num:num->real)0)
      ==> ~((x:real) = (real_of_num:num->real)0)
      ==> (!(n:num).
               0 < (n:num)
               ==> (real_le:real->real->bool)
                   ((real_add:real->real->real)
                    ((real_pow:real->num->real) (x:real) (n:num))
                   ((real_pow:real->num->real) (y:real) (n:num)))
                   ((real_pow:real->num->real)
                    ((real_add:real->real->real) (x:real) (y:real))
                   (n:num))) [27]
      proof
        assume ~((y:real) = (real_of_num:num->real)0) [28];
        assume ~((x:real) = (real_of_num:num->real)0) [29];
        (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real)
        ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
            (y:real)
        ==> ~((x:real) = (real_of_num:num->real)0)
        ==> ~((y:real) = (real_of_num:num->real)0)
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (x:real) /\
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (y:real) [30]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REAL_ARITH_TAC),4,3,29,28;
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) [31]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EVERY_ASSUM MP_TAC),4,3,29,28,30;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC BINOMIAL_LEMMA_LT),4,3,29,28,31;
      ~((x:real) = (real_of_num:num->real)0) /\
      ~((y:real) = (real_of_num:num->real)0)
      ==> (!(n:num).
               0 < (n:num)
               ==> (real_le:real->real->bool)
                   ((real_add:real->real->real)
                    ((real_pow:real->num->real) (x:real) (n:num))
                   ((real_pow:real->num->real) (y:real) (n:num)))
                   ((real_pow:real->num->real)
                    ((real_add:real->real->real) (x:real) (y:real))
                   (n:num))) [32]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),4,3,27;
      ~((x:real) = (real_of_num:num->real)0 \/
        (y:real) = (real_of_num:num->real)0)
      ==> (!(n:num).
               0 < (n:num)
               ==> (real_le:real->real->bool)
                   ((real_add:real->real->real)
                    ((real_pow:real->num->real) (x:real) (n:num))
                   ((real_pow:real->num->real) (y:real) (n:num)))
                   ((real_pow:real->num->real)
                    ((real_add:real->real->real) (x:real) (y:real))
                   (n:num))) [33]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [DE_MORGAN_THM]),4,3,32;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (POP_ASSUM MP_TAC),4,3,26,33;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 2 (CASES_ON (parse_term "(x = &0) \\/ (y = &0)")),4,3,5,25;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}))]);;

(* }}} *)

let NEG_ABS = prove_by_refinement(
  `!x. -- (abs x) <= &0`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/rqe_real.ml:263:4:NEG_ABS:0", {miz|forall x. --abs x <= &0 by REAL_ARITH_TAC;
|miz}))]);;
(* }}} *)

let REAL_MUL_LT = prove_by_refinement(
  `!x y. x * y < &0 <=> (x < &0 /\ &0 < y) \/ (&0 < x /\ y < &0)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/rqe_real.ml:271:4:REAL_MUL_LT:0", {miz|!(x:real) (y:real).
    (real_lt:real->real->bool)
    ((real_mul:real->real->real) (x:real) (y:real))
    ((real_of_num:num->real)0) =
    ((real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
     (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
     (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
     (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)) [1]
proof
  let x y be real;
  (real_lt:real->real->bool)
  ((real_mul:real->real->real) (x:real) (y:real))
  ((real_of_num:num->real)0)
  ==> (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
      (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0) [2]
  proof
    assume (real_lt:real->real->bool)
           ((real_mul:real->real->real) (x:real) (y:real))
           ((real_of_num:num->real)0) [3];
    ~((real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
      (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0))
    ==> (F:bool) [4]
    proof
      assume ~((real_lt:real->real->bool) (x:real)
               ((real_of_num:num->real)0) /\
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (y:real) \/
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (x:real) /\
               (real_lt:real->real->bool) (y:real)
               ((real_of_num:num->real)0)) [5];
      ((real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) \/
       (real_le:real->real->bool) (y:real) ((real_of_num:num->real)0)) /\
      ((real_le:real->real->bool) (x:real) ((real_of_num:num->real)0) \/
       (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real))
      ==> (F:bool) [6]
      proof
        assume ((real_le:real->real->bool) ((real_of_num:num->real)0)
               (x:real) \/
               (real_le:real->real->bool) (y:real)
               ((real_of_num:num->real)0)) /\
               ((real_le:real->real->bool) (x:real)
               ((real_of_num:num->real)0) \/
               (real_le:real->real->bool) ((real_of_num:num->real)0)
               (y:real)) [7];
        (real_le:real->real->bool) (x:real) ((real_of_num:num->real)0)
        ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
            (x:real)
        ==> (F:bool) [8]
        proof
          assume (real_le:real->real->bool) (x:real)
                 ((real_of_num:num->real)0) [9];
          assume (real_le:real->real->bool) ((real_of_num:num->real)0)
                 (x:real) [10];
          (real_lt:real->real->bool)
          ((real_mul:real->real->real) (x:real) (y:real))
          ((real_of_num:num->real)0)
          ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
              (x:real)
          ==> (real_le:real->real->bool) (x:real)
              ((real_of_num:num->real)0)
          ==> (x:real) = (real_of_num:num->real)0 [11]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (REAL_ARITH_TAC),3,10,9;
          (x:real) = (real_of_num:num->real)0 [12]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EVERY_ASSUM MP_TAC),3,10,9,11;
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_of_num:num->real)0)
          ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_of_num:num->real)0)
          ==> (real_lt:real->real->bool)
              ((real_mul:real->real->real) ((real_of_num:num->real)0)
              (y:real))
              ((real_of_num:num->real)0)
          ==> (F:bool) [13]
          proof
            assume (real_le:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((real_of_num:num->real)0) [14];
            assume (real_le:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((real_of_num:num->real)0) [15];
            assume (real_lt:real->real->bool)
                   ((real_mul:real->real->real) ((real_of_num:num->real)0)
                   (y:real))
                   ((real_of_num:num->real)0) [16];
            (T:bool) ==> (T:bool) ==> 0 < 0 ==> (F:bool) [17]
            proof
              assume (T:bool) [18];
              assume (T:bool) [19];
              assume 0 < 0 [20];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC (!REAL_REWRITES)),20,19,19;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_ASSUMS (!REAL_REWRITES)),16,15,15,17;
          (x:real) = (real_of_num:num->real)0 ==> (F:bool) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) REWRITE_ASSUMS list)),3,10,9,13;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CLAIM (parse_term "x = &0")),3,10,9,12,21;
        (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real)
        ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
            (x:real)
        ==> (F:bool) [22]
        proof
          assume (real_le:real->real->bool) ((real_of_num:num->real)0)
                 (y:real) [23];
          assume (real_le:real->real->bool) ((real_of_num:num->real)0)
                 (x:real) [24];
          (real_lt:real->real->bool)
          ((real_mul:real->real->real) (x:real) (y:real))
          ((real_of_num:num->real)0)
          ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
              (x:real)
          ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
              (y:real)
          ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_of_num:num->real)0) /\
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              (x:real) /\
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_of_num:num->real)0) /\
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              (y:real) [25]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (REAL_ARITH_TAC),3,24,23;
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_of_num:num->real)0) /\
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          (x:real) /\
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_of_num:num->real)0) /\
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          (y:real) [26]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EVERY_ASSUM MP_TAC),3,24,23,25;
          (real_le:real->real->bool)
          ((real_mul:real->real->real) ((real_of_num:num->real)0)
          ((real_of_num:num->real)0))
          ((real_mul:real->real->real) (x:real) (y:real)) [27]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL2),3,24,23,26;
          (real_le:real->real->bool)
          ((real_mul:real->real->real) ((real_of_num:num->real)0)
          ((real_of_num:num->real)0))
          ((real_mul:real->real->real) (x:real) (y:real))
          ==> (F:bool) [28]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REAL_SIMP_TAC),3,24,23,3;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CLAIM (parse_term "&0 * &0 <= x * y")),3,24,23,27,28;
        (real_le:real->real->bool) (x:real) ((real_of_num:num->real)0)
        ==> (real_le:real->real->bool) (y:real)
            ((real_of_num:num->real)0)
        ==> (F:bool) [29]
        proof
          assume (real_le:real->real->bool) (x:real)
                 ((real_of_num:num->real)0) [30];
          assume (real_le:real->real->bool) (y:real)
                 ((real_of_num:num->real)0) [31];
          (real_lt:real->real->bool)
          ((real_mul:real->real->real) (x:real) (y:real))
          ((real_of_num:num->real)0)
          ==> (real_le:real->real->bool) (y:real)
              ((real_of_num:num->real)0)
          ==> (real_le:real->real->bool) (x:real)
              ((real_of_num:num->real)0)
          ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_neg:real->real) (x:real)) /\
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_neg:real->real) (y:real)) [32]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (REAL_ARITH_TAC),3,31,30;
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_neg:real->real) (x:real)) /\
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_neg:real->real) (y:real)) [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EVERY_ASSUM MP_TAC),3,31,30,32;
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_of_num:num->real)0) /\
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_neg:real->real) (x:real)) /\
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_of_num:num->real)0) /\
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_neg:real->real) (y:real)) [34]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REAL_SIMP_TAC),3,31,30,33;
          (real_le:real->real->bool)
          ((real_mul:real->real->real) ((real_of_num:num->real)0)
          ((real_of_num:num->real)0))
          ((real_mul:real->real->real) ((real_neg:real->real) (x:real))
          ((real_neg:real->real) (y:real))) [35]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL2),3,31,30,34;
          (real_le:real->real->bool)
          ((real_mul:real->real->real) ((real_of_num:num->real)0)
          ((real_of_num:num->real)0))
          ((real_mul:real->real->real) ((real_neg:real->real) (x:real))
          ((real_neg:real->real) (y:real)))
          ==> (F:bool) [36]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REAL_SIMP_TAC),3,31,30,3;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CLAIM (parse_term "&0 * &0 <= --x * --y")),3,31,30,35,36;
        (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real)
        ==> (real_le:real->real->bool) (y:real)
            ((real_of_num:num->real)0)
        ==> (F:bool) [37]
        proof
          assume (real_le:real->real->bool) ((real_of_num:num->real)0)
                 (y:real) [38];
          assume (real_le:real->real->bool) (y:real)
                 ((real_of_num:num->real)0) [39];
          (real_lt:real->real->bool)
          ((real_mul:real->real->real) (x:real) (y:real))
          ((real_of_num:num->real)0)
          ==> (real_le:real->real->bool) (y:real)
              ((real_of_num:num->real)0)
          ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
              (y:real)
          ==> (y:real) = (real_of_num:num->real)0 [40]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (REAL_ARITH_TAC),3,39,38;
          (y:real) = (real_of_num:num->real)0 [41]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EVERY_ASSUM MP_TAC),3,39,38,40;
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_of_num:num->real)0)
          ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_of_num:num->real)0)
          ==> (real_lt:real->real->bool)
              ((real_mul:real->real->real) (x:real)
              ((real_of_num:num->real)0))
              ((real_of_num:num->real)0)
          ==> (F:bool) [42]
          proof
            assume (real_le:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((real_of_num:num->real)0) [43];
            assume (real_le:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((real_of_num:num->real)0) [44];
            assume (real_lt:real->real->bool)
                   ((real_mul:real->real->real) (x:real)
                   ((real_of_num:num->real)0))
                   ((real_of_num:num->real)0) [45];
            (T:bool) ==> (T:bool) ==> 0 < 0 ==> (F:bool) [46]
            proof
              assume (T:bool) [47];
              assume (T:bool) [48];
              assume 0 < 0 [49];
              0 < 0 ==> (T:bool) ==> (T:bool) ==> (F:bool) [50]
                by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),49,48,48;
              (F:bool) [51]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EVERY_ASSUM MP_TAC),49,48,48,50;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),49,48,48,51;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_ASSUMS (!REAL_REWRITES)),45,44,44,46;
          (y:real) = (real_of_num:num->real)0 ==> (F:bool) [52]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) REWRITE_ASSUMS list)),3,39,38,42;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CLAIM (parse_term "y = &0")),3,39,38,41,52;
        ((real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) \/
         (real_le:real->real->bool) (y:real) ((real_of_num:num->real)0)) /\
        ((real_le:real->real->bool) (x:real) ((real_of_num:num->real)0) \/
         (real_le:real->real->bool) ((real_of_num:num->real)0) (y:real))
        ==> (F:bool) [53]
          by MIZ3_HOL_BRANCHES [""] 4 (STRIP_TAC),3,8,22,29,37;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM MP_TAC),3,7,53;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_ASSUMS ([REAL_NOT_LT; DE_MORGAN_THM] @ (!REAL_REWRITES))),3,5,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (CCONTR_TAC),3,4;
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real)
  ==> (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0)
  ==> (real_lt:real->real->bool)
      ((real_mul:real->real->real) (x:real) (y:real))
      ((real_of_num:num->real)0) [54]
  proof
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (y:real) [55];
    assume (real_lt:real->real->bool) (x:real)
           ((real_of_num:num->real)0) [56];
    (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0)
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real)
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_neg:real->real) (x:real)) [57]
      by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),56,55;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_neg:real->real) (x:real)) [58]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EVERY_ASSUM MP_TAC),56,55,57;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_neg:real->real) (x:real))
    ==> (real_lt:real->real->bool)
        ((real_mul:real->real->real) (x:real) (y:real))
        ((real_of_num:num->real)0) [59]
    proof
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             ((real_neg:real->real) (x:real)) [60];
      (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (y:real)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_neg:real->real) (x:real))
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_neg:real->real) (x:real)) /\
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (y:real) [61]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (REAL_ARITH_TAC),56,55,60;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real) (x:real)) /\
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) [62]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EVERY_ASSUM MP_TAC),56,55,60,61;
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_of_num:num->real)0) /\
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real) (x:real)) /\
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_of_num:num->real)0) /\
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) [63]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REAL_SIMP_TAC),56,55,60,62;
      (real_lt:real->real->bool)
      ((real_mul:real->real->real) ((real_of_num:num->real)0)
      ((real_of_num:num->real)0))
      ((real_mul:real->real->real) ((real_neg:real->real) (x:real))
      (y:real)) [64]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_MUL2),56,55,60,63;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real)
      ((real_mul:real->real->real) (x:real) (y:real)))
      ==> (real_lt:real->real->bool)
          ((real_mul:real->real->real) (x:real) (y:real))
          ((real_of_num:num->real)0) [65]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (REAL_ARITH_TAC),56,55,60;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) ((real_neg:real->real) (x:real))
      (y:real))
      ==> (real_lt:real->real->bool)
          ((real_mul:real->real->real) (x:real) (y:real))
          ((real_of_num:num->real)0) [66]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "--y * x = --(y * x)")]),56,55,60,65;
      (real_lt:real->real->bool)
      ((real_mul:real->real->real) ((real_of_num:num->real)0)
      ((real_of_num:num->real)0))
      ((real_mul:real->real->real) ((real_neg:real->real) (x:real))
      (y:real))
      ==> (real_lt:real->real->bool)
          ((real_mul:real->real->real) (x:real) (y:real))
          ((real_of_num:num->real)0) [67]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REAL_SIMP_TAC),56,55,60,66;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CLAIM (parse_term "&0 * &0 < --x * y")),56,55,60,64,67;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 2 (CLAIM (parse_term "&0 < --x")),56,55,58,59;
  (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
  ==> (real_lt:real->real->bool)
      ((real_mul:real->real->real) (x:real) (y:real))
      ((real_of_num:num->real)0) [68]
  proof
    assume (real_lt:real->real->bool) (y:real)
           ((real_of_num:num->real)0) [69];
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real) [70];
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_neg:real->real) (y:real)) [71]
      by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),70,69;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_neg:real->real) (y:real)) [72]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EVERY_ASSUM MP_TAC),70,69,71;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_neg:real->real) (y:real))
    ==> (real_lt:real->real->bool)
        ((real_mul:real->real->real) (x:real) (y:real))
        ((real_of_num:num->real)0) [73]
    proof
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             ((real_neg:real->real) (y:real)) [74];
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real) (y:real)) [75]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),70,69,74;
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_of_num:num->real)0) /\
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_of_num:num->real)0) /\
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real) (y:real)) [76]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REAL_SIMP_TAC),70,69,74,75;
      (real_lt:real->real->bool)
      ((real_mul:real->real->real) ((real_of_num:num->real)0)
      ((real_of_num:num->real)0))
      ((real_mul:real->real->real) (x:real)
      ((real_neg:real->real) (y:real))) [77]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_MUL2),70,69,74,76;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real)
      ((real_mul:real->real->real) (x:real) (y:real)))
      ==> (real_lt:real->real->bool)
          ((real_mul:real->real->real) (x:real) (y:real))
          ((real_of_num:num->real)0) [78]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (REAL_ARITH_TAC),70,69,74;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (x:real)
      ((real_neg:real->real) (y:real)))
      ==> (real_lt:real->real->bool)
          ((real_mul:real->real->real) (x:real) (y:real))
          ((real_of_num:num->real)0) [79]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "x * --y = --(x * y)")]),70,69,74,78;
      (real_lt:real->real->bool)
      ((real_mul:real->real->real) ((real_of_num:num->real)0)
      ((real_of_num:num->real)0))
      ((real_mul:real->real->real) (x:real)
      ((real_neg:real->real) (y:real)))
      ==> (real_lt:real->real->bool)
          ((real_mul:real->real->real) (x:real) (y:real))
          ((real_of_num:num->real)0) [80]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REAL_SIMP_TAC),70,69,74,79;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CLAIM (parse_term "&0 * &0 < x * --y")),70,69,74,77,80;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 2 (CLAIM (parse_term "&0 < --y")),70,69,72,73;
  (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) \/
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
  (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)
  ==> (real_lt:real->real->bool)
      ((real_mul:real->real->real) (x:real) (y:real))
      ((real_of_num:num->real)0) [81]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),54,68;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,81;
|miz}))]);;
(* }}} *)

let REAL_MUL_GT = prove_by_refinement(
  `!x y. &0 < x * y <=> (x < &0 /\ y < &0) \/ (&0 < x /\ &0 < y)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/rqe_real.ml:328:4:REAL_MUL_GT:0", {miz|!(x:real) (y:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real) (x:real) (y:real)) =
    ((real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
     (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0) \/
     (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
     (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real)) [1]
proof
  let x y be real;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_mul:real->real->real) (x:real) (y:real))
  ==> (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
      (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0) \/
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) [2]
  proof
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           ((real_mul:real->real->real) (x:real) (y:real)) [3];
    (real_lt:real->real->bool)
    ((real_neg:real->real)
    ((real_mul:real->real->real) (x:real) (y:real)))
    ((real_neg:real->real) ((real_of_num:num->real)0))
    ==> (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
        (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0) \/
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) [4]
    proof
      assume (real_lt:real->real->bool)
             ((real_neg:real->real)
             ((real_mul:real->real->real) (x:real) (y:real)))
             ((real_neg:real->real) ((real_of_num:num->real)0)) [5];
      (real_lt:real->real->bool)
      ((real_mul:real->real->real) (x:real)
      ((real_neg:real->real) (y:real)))
      ((real_neg:real->real) ((real_of_num:num->real)0))
      ==> (real_lt:real->real->bool) (x:real)
          ((real_of_num:num->real)0) /\
          (real_lt:real->real->bool) (y:real)
          ((real_of_num:num->real)0) \/
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (x:real) /\
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (y:real) [6]
      proof
        assume (real_lt:real->real->bool)
               ((real_mul:real->real->real) (x:real)
               ((real_neg:real->real) (y:real)))
               ((real_neg:real->real) ((real_of_num:num->real)0)) [7];
        (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_neg:real->real) (y:real)) \/
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
        (real_lt:real->real->bool) ((real_neg:real->real) (y:real))
        ((real_of_num:num->real)0)
        ==> (real_lt:real->real->bool) (x:real)
            ((real_of_num:num->real)0) /\
            (real_lt:real->real->bool) (y:real)
            ((real_of_num:num->real)0) \/
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (x:real) /\
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (y:real) [8]
        proof
          assume (real_lt:real->real->bool) (x:real)
                 ((real_of_num:num->real)0) /\
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((real_neg:real->real) (y:real)) \/
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 (x:real) /\
                 (real_lt:real->real->bool)
                 ((real_neg:real->real) (y:real))
                 ((real_of_num:num->real)0) [9];
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_neg:real->real) (y:real))
          ==> (real_lt:real->real->bool) (x:real)
              ((real_of_num:num->real)0)
          ==> (real_lt:real->real->bool) (x:real)
              ((real_of_num:num->real)0) /\
              (real_lt:real->real->bool) (y:real)
              ((real_of_num:num->real)0) \/
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              (x:real) /\
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              (y:real) [10]
          proof
            assume (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((real_neg:real->real) (y:real)) [11];
            assume (real_lt:real->real->bool) (x:real)
                   ((real_of_num:num->real)0) [12];
            (real_lt:real->real->bool) (x:real)
            ((real_of_num:num->real)0)
            ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_neg:real->real) (y:real))
            ==> (real_lt:real->real->bool) (x:real)
                ((real_of_num:num->real)0) /\
                (real_lt:real->real->bool) (y:real)
                ((real_of_num:num->real)0) [13]
              by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),12,11;
            (real_lt:real->real->bool) (x:real)
            ((real_of_num:num->real)0) /\
            (real_lt:real->real->bool) (y:real)
            ((real_of_num:num->real)0) [14]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (EVERY_ASSUM MP_TAC),12,11,13;
          qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISJ1_TAC),12,11,14;
          (real_lt:real->real->bool) ((real_neg:real->real) (y:real))
          ((real_of_num:num->real)0)
          ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
              (x:real)
          ==> (real_lt:real->real->bool) (x:real)
              ((real_of_num:num->real)0) /\
              (real_lt:real->real->bool) (y:real)
              ((real_of_num:num->real)0) \/
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              (x:real) /\
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              (y:real) [15]
          proof
            assume (real_lt:real->real->bool)
                   ((real_neg:real->real) (y:real))
                   ((real_of_num:num->real)0) [16];
            assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
                   (x:real) [17];
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (x:real)
            ==> (real_lt:real->real->bool)
                ((real_neg:real->real) (y:real))
                ((real_of_num:num->real)0)
            ==> (real_lt:real->real->bool) (x:real)
                ((real_of_num:num->real)0) /\
                (real_lt:real->real->bool) (y:real)
                ((real_of_num:num->real)0) \/
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                (x:real) /\
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                (y:real) [18]
              by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),17,16;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (EVERY_ASSUM MP_TAC),17,16,18;
          (real_lt:real->real->bool) (x:real)
          ((real_of_num:num->real)0) /\
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_neg:real->real) (y:real)) \/
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (x:real) /\
          (real_lt:real->real->bool) ((real_neg:real->real) (y:real))
          ((real_of_num:num->real)0)
          ==> (real_lt:real->real->bool) (x:real)
              ((real_of_num:num->real)0) /\
              (real_lt:real->real->bool) (y:real)
              ((real_of_num:num->real)0) \/
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              (x:real) /\
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              (y:real) [19]
            by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),10,15;
        qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),9,19;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_ASSUMS [REAL_ARITH (parse_term "-- &0 = &0"); REAL_MUL_LT]),7,8;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_ASSUMS [GSYM REAL_MUL_RNEG]),5,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_ASSUMS [ARITH_RULE (parse_term "x < y <=> -- y < -- x")]),3,4;
  (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)
  ==> (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0)
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (x:real) (y:real)) [20]
  proof
    assume (real_lt:real->real->bool) (y:real)
           ((real_of_num:num->real)0) [21];
    assume (real_lt:real->real->bool) (x:real)
           ((real_of_num:num->real)0) [22];
    (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0)
    ==> (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_of_num:num->real)0) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_neg:real->real) (x:real)) /\
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_of_num:num->real)0) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_neg:real->real) (y:real)) [23]
      by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),22,21;
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_of_num:num->real)0) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_neg:real->real) (x:real)) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_of_num:num->real)0) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_neg:real->real) (y:real)) [24]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EVERY_ASSUM MP_TAC),22,21,23;
    (real_lt:real->real->bool)
    ((real_mul:real->real->real) ((real_of_num:num->real)0)
    ((real_of_num:num->real)0))
    ((real_mul:real->real->real) ((real_neg:real->real) (x:real))
    ((real_neg:real->real) (y:real))) [25]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_LT_MUL2),22,21,24;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_mul:real->real->real) ((real_neg:real->real) (x:real))
    ((real_neg:real->real) (y:real))) [26]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [ARITH_RULE (parse_term "&0 = &0 * &0")]),22,21,25;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [ARITH_RULE (parse_term "x * y = --x * --y")]),22,21,26;
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real)
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (x:real) (y:real)) [27]
  proof
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (y:real) [28];
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real) [29];
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_of_num:num->real)0) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
        (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_of_num:num->real)0) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) [30]
      by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),29,28;
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_of_num:num->real)0) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_of_num:num->real)0) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real) [31]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EVERY_ASSUM MP_TAC),29,28,30;
    (real_lt:real->real->bool)
    ((real_mul:real->real->real) ((real_of_num:num->real)0)
    ((real_of_num:num->real)0))
    ((real_mul:real->real->real) (x:real) (y:real)) [32]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_LT_MUL2),29,28,31;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [ARITH_RULE (parse_term "&0 = &0 * &0")]),29,28,32;
  (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0) /\
  (real_lt:real->real->bool) (y:real) ((real_of_num:num->real)0) \/
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (y:real)
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (x:real) (y:real)) [33]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),20,27;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,33;
|miz}))]);;
(* }}} *)

let REAL_DIV_INV = prove_by_refinement(
  `!y z. &0 < y /\ y < z ==> &1 / z < &1 / y`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/rqe_real.ml:353:4:REAL_DIV_INV:0", {miz|forall y z. &0 < y /\ y < z ==> &1 / z < &1 / y
proof
  let y z be real;
  assume &0 < y /\ y < z [hyp];
  &0 < y [part] by MESON_TAC, hyp;
  y < z [part2] by MESON_TAC, hyp;
  &1 * inv z < &1 * inv y [sufficient]
  proof
    inv z < inv y [sufficient2] by MATCH_MP_TAC REAL_LT_INV2, hyp;
  qed by REAL_SIMP_TAC, part, part2, sufficient2;
qed by REWRITE_TAC [real_div], sufficient;
|miz}))]);;
(* }}} *)

let REAL_DIV_DENOM_LT = prove_by_refinement(
  `!x y z. &0 < x /\ &0 < y /\ y < z ==> x / z < x / y`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/rqe_real.ml:365:4:REAL_DIV_DENOM_LT:0", {miz|forall x y z. &0 < x /\ &0 < y /\ y < z ==> x / z < x / y
proof
  let x y z be real;
  assume &0 < x /\ &0 < y /\ y < z [hyp];
  &0 < x [part] by MESON_TAC, hyp;
  &0 < y [part2] by MESON_TAC, hyp;
  y < z [part3] by MESON_TAC, hyp;
  exists x'. &0 < x' /\ x' * x / z < x' * x / y [sufficient]
  proof
    take inv x;
    thus &0 < inv x by REAL_SOLVE_TAC, part, part2, part3;
    thus inv x * x / z < inv x * x / y
    proof
      inv x * x * inv z < inv x * x * inv y [sufficient2]
      proof
        &1 * inv z < &1 * inv y [sufficient3]
        proof
          inv z < inv y [sufficient4]
          proof
            &0 < y /\ y < z [sufficient5] by ASM_MESON_TAC [], part, part2, part3;
          qed by MATCH_MP_TAC (REWRITE_RULE [REAL_MUL_LID; real_div] REAL_DIV_INV), sufficient5;
        qed by REAL_SIMP_TAC, part, part2, part3, sufficient4;
      qed by ASM_SIMP_TAC [REAL_LT_IMP_NZ; REAL_MUL_ASSOC; REAL_MUL_LINV], part, part2, part3, sufficient3;
    qed by REWRITE_TAC [real_div], sufficient2;
  end;
qed by MATCH_MP_TAC REAL_LT_LCANCEL_IMP, sufficient;
|miz}))]);;
(* }}} *)

let REAL_DIV_DENOM_LE = prove_by_refinement(
  `!x y z. &0 <= x /\ &0 < y /\ y <= z ==> x / z <= x / y`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/rqe_real.ml:382:4:REAL_DIV_DENOM_LE:0", {miz|forall x y z. &0 <= x /\ &0 < y /\ y <= z ==> x / z <= x / y
proof
  let x y z be real;
  assume &0 <= x /\ &0 < y /\ y <= z [hyp];
  &0 <= x [part] by MESON_TAC, hyp;
  &0 < y [part2] by MESON_TAC, hyp;
  y <= z [part3] by MESON_TAC, hyp;
  cases;
  suppose x = &0 [case_hyp];
  qed by (ASM_REWRITE_TAC [] THEN REWRITE_TAC [real_div; REAL_MUL_LZERO; REAL_LE_REFL]), part, part2, part3, case_hyp;
  suppose ~(x = &0) [case_hyp2];
    exists x'. &0 < x' /\ x' * x / z <= x' * x / y [sufficient]
    proof
      take inv x;
      thus &0 < inv x
      proof
        &0 < x [sufficient6] by ASM_MESON_TAC [REAL_LT_LE], part, part2, part3, case_hyp2;
      qed by MATCH_MP_TAC REAL_LT_INV, sufficient6;
      thus inv x * x / z <= inv x * x / y
      proof
        inv x * x * inv z <= inv x * x * inv y [sufficient2]
        proof
          &1 * inv z <= &1 * inv y [sufficient3]
          proof
            inv z <= inv y [sufficient4]
            proof
              &0 < y /\ y <= z [sufficient5] by ASM_REWRITE_TAC [], part2, part3;
            qed by MATCH_MP_TAC REAL_LE_INV2, sufficient5;
          qed by REAL_SIMP_TAC, part, part2, part3, case_hyp2, sufficient4;
        qed by ASM_SIMP_TAC [REAL_LT_IMP_NZ; REAL_MUL_ASSOC; REAL_MUL_LINV], part, part2, part3, case_hyp2, sufficient3;
      qed by REWRITE_TAC [real_div], sufficient2;
    end;
  qed by MATCH_MP_TAC REAL_LE_LCANCEL_IMP, sufficient;
end;
|miz}))]);;
(* }}} *)

let REAL_NEG_DIV = prove_by_refinement(
  `!x y. -- x / -- y = x / y`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/rqe_real.ml:403:4:REAL_NEG_DIV:0", {miz|forall x y. --x / --y = x / y
proof
  forall x y. --x * inv (--y) = x * inv y [sufficient] by (REWRITE_TAC [REAL_INV_NEG] THEN REAL_ARITH_TAC);
qed by REWRITE_TAC [real_div], sufficient;
|miz}))]);;
(* }}} *)

let REAL_GT_IMP_NZ = Miz3_inline.prove(
  `!x. x < &0 ==> ~(x = &0)`,
(* {{{ Proof *)
 ("@binding:Rqe/rqe_real.ml:413:4:REAL_GT_IMP_NZ:0", {miz|forall x. x < &0 ==> ~(x = &0) by REAL_ARITH_TAC;
|miz}));;
(* }}} *)

let REAL_NEG_NZ = Miz3_inline.prove(
  `!x. x < &0 ==> ~(x = &0)`,
(* {{{ Proof *)
  ("@binding:Rqe/rqe_real.ml:419:4:REAL_NEG_NZ:0", {miz|forall x. x < &0 ==> ~(x = &0) by REAL_ARITH_TAC;
|miz}));;
(* }}} *)

let PARITY_POW_LT = prove_by_refinement(
  `!a n. a < &0 ==> (EVEN n ==> a pow n > &0) /\ (ODD n ==> a pow n < &0)`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/rqe_real.ml:425:4:PARITY_POW_LT:0", {miz|!(a:real) (n:num).
    (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0)
    ==> ((EVEN:num->bool) (n:num)
         ==> (real_gt:real->real->bool)
             ((real_pow:real->num->real) (a:real) (n:num))
             ((real_of_num:num->real)0)) /\
        ((ODD:num->bool) (n:num)
         ==> (real_lt:real->real->bool)
             ((real_pow:real->num->real) (a:real) (n:num))
             ((real_of_num:num->real)0)) [1]
proof
  let a be real;
  (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0)
  ==> (real_gt:real->real->bool) ((real_of_num:num->real)1)
      ((real_of_num:num->real)0) [2] by REAL_ARITH_TAC;
  (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0)
  ==> ((EVEN:num->bool) 0
       ==> (real_gt:real->real->bool)
           ((real_pow:real->num->real) (a:real) 0)
           ((real_of_num:num->real)0)) /\
      ((ODD:num->bool) 0
       ==> (real_lt:real->real->bool)
           ((real_pow:real->num->real) (a:real) 0)
           ((real_of_num:num->real)0)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EVEN; ODD; real_pow]),2;
  !(n:num).
      ((real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0)
       ==> ((EVEN:num->bool) (n:num)
            ==> (real_gt:real->real->bool)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((real_of_num:num->real)0)) /\
           ((ODD:num->bool) (n:num)
            ==> (real_lt:real->real->bool)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((real_of_num:num->real)0)))
      ==> (real_lt:real->real->bool) (a:real)
          ((real_of_num:num->real)0)
      ==> ((EVEN:num->bool) ((SUC:num->num) (n:num))
           ==> (real_gt:real->real->bool)
               ((real_pow:real->num->real) (a:real)
               ((SUC:num->num) (n:num)))
               ((real_of_num:num->real)0)) /\
          ((ODD:num->bool) ((SUC:num->num) (n:num))
           ==> (real_lt:real->real->bool)
               ((real_pow:real->num->real) (a:real)
               ((SUC:num->num) (n:num)))
               ((real_of_num:num->real)0)) [4]
  proof
    let n be num;
    assume (real_lt:real->real->bool) (a:real)
           ((real_of_num:num->real)0)
           ==> ((EVEN:num->bool) (n:num)
                ==> (real_gt:real->real->bool)
                    ((real_pow:real->num->real) (a:real) (n:num))
                    ((real_of_num:num->real)0)) /\
               ((ODD:num->bool) (n:num)
                ==> (real_lt:real->real->bool)
                    ((real_pow:real->num->real) (a:real) (n:num))
                    ((real_of_num:num->real)0)) [5];
    (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0)
    ==> ((EVEN:num->bool) (n:num)
         ==> (real_gt:real->real->bool)
             ((real_pow:real->num->real) (a:real) (n:num))
             ((real_of_num:num->real)0)) /\
        ((ODD:num->bool) (n:num)
         ==> (real_lt:real->real->bool)
             ((real_pow:real->num->real) (a:real) (n:num))
             ((real_of_num:num->real)0))
    ==> ((EVEN:num->bool) ((SUC:num->num) (n:num))
         ==> (real_gt:real->real->bool)
             ((real_pow:real->num->real) (a:real)
             ((SUC:num->num) (n:num)))
             ((real_of_num:num->real)0)) /\
        ((ODD:num->bool) ((SUC:num->num) (n:num))
         ==> (real_lt:real->real->bool)
             ((real_pow:real->num->real) (a:real)
             ((SUC:num->num) (n:num)))
             ((real_of_num:num->real)0)) [6]
    proof
      assume (real_lt:real->real->bool) (a:real)
             ((real_of_num:num->real)0) [7];
      assume ((EVEN:num->bool) (n:num)
             ==> (real_gt:real->real->bool)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((real_of_num:num->real)0)) /\
             ((ODD:num->bool) (n:num)
             ==> (real_lt:real->real->bool)
                ((real_pow:real->num->real) (a:real) (n:num))
                ((real_of_num:num->real)0)) [8];
      (EVEN:num->bool) (n:num)
      ==> ((ODD:num->bool) (n:num)
           ==> (real_gt:real->real->bool)
               ((real_mul:real->real->real) (a:real)
               ((real_pow:real->num->real) (a:real) (n:num)))
               ((real_of_num:num->real)0)) /\
          ((EVEN:num->bool) (n:num)
           ==> (real_lt:real->real->bool)
               ((real_mul:real->real->real) (a:real)
               ((real_pow:real->num->real) (a:real) (n:num)))
               ((real_of_num:num->real)0)) [9]
      proof
        assume (EVEN:num->bool) (n:num) [10];
        (ODD:num->bool) (n:num)
        ==> (real_gt:real->real->bool)
            ((real_mul:real->real->real) (a:real)
            ((real_pow:real->num->real) (a:real) (n:num)))
            ((real_of_num:num->real)0) [11]
        proof
          assume (ODD:num->bool) (n:num) [12];
          (real_lt:real->real->bool)
          ((real_pow:real->num->real) (a:real) (n:num))
          ((real_of_num:num->real)0) \/
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (a:real) /\
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_pow:real->num->real) (a:real) (n:num)) [13]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [EVEN_AND_ODD]),8,7,10,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [real_gt; REAL_MUL_GT]),8,7,10,12,13;
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_pow:real->num->real) (a:real) (n:num)) \/
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (a:real) /\
        (real_lt:real->real->bool)
        ((real_pow:real->num->real) (a:real) (n:num))
        ((real_of_num:num->real)0) [14]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [real_gt]),8,7,10;
        (real_lt:real->real->bool)
        ((real_mul:real->real->real) (a:real)
        ((real_pow:real->num->real) (a:real) (n:num)))
        ((real_of_num:num->real)0) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [real_gt; REAL_MUL_LT]),8,7,10,14;
        ((ODD:num->bool) (n:num)
         ==> (real_gt:real->real->bool)
             ((real_mul:real->real->real) (a:real)
             ((real_pow:real->num->real) (a:real) (n:num)))
             ((real_of_num:num->real)0)) /\
        (real_lt:real->real->bool)
        ((real_mul:real->real->real) (a:real)
        ((real_pow:real->num->real) (a:real) (n:num)))
        ((real_of_num:num->real)0) [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (REPEAT STRIP_TAC),8,7,10,11,15;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,10,16;
      (ODD:num->bool) (n:num)
      ==> ((ODD:num->bool) (n:num)
           ==> (real_gt:real->real->bool)
               ((real_mul:real->real->real) (a:real)
               ((real_pow:real->num->real) (a:real) (n:num)))
               ((real_of_num:num->real)0)) /\
          ((EVEN:num->bool) (n:num)
           ==> (real_lt:real->real->bool)
               ((real_mul:real->real->real) (a:real)
               ((real_pow:real->num->real) (a:real) (n:num)))
               ((real_of_num:num->real)0)) [17]
      proof
        assume (ODD:num->bool) (n:num) [18];
        (real_lt:real->real->bool)
        ((real_pow:real->num->real) (a:real) (n:num))
        ((real_of_num:num->real)0) \/
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (a:real) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_pow:real->num->real) (a:real) (n:num)) [19]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),8,7,18;
        (EVEN:num->bool) (n:num)
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_pow:real->num->real) (a:real) (n:num)) \/
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (a:real) /\
            (real_lt:real->real->bool)
            ((real_pow:real->num->real) (a:real) (n:num))
            ((real_of_num:num->real)0) [20]
        proof
          assume (EVEN:num->bool) (n:num) [21];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [EVEN_AND_ODD]),8,7,18,21;
        ((real_lt:real->real->bool)
         ((real_pow:real->num->real) (a:real) (n:num))
         ((real_of_num:num->real)0) \/
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (a:real) /\
         (real_lt:real->real->bool) ((real_of_num:num->real)0)
         ((real_pow:real->num->real) (a:real) (n:num))) /\
        ((EVEN:num->bool) (n:num)
         ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
             ((real_pow:real->num->real) (a:real) (n:num)) \/
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (a:real) /\
             (real_lt:real->real->bool)
             ((real_pow:real->num->real) (a:real) (n:num))
             ((real_of_num:num->real)0)) [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (REPEAT STRIP_TAC),8,7,18,19,20;
        (real_gt:real->real->bool)
        ((real_mul:real->real->real) (a:real)
        ((real_pow:real->num->real) (a:real) (n:num)))
        ((real_of_num:num->real)0) /\
        ((EVEN:num->bool) (n:num)
         ==> (real_lt:real->real->bool)
             ((real_mul:real->real->real) (a:real)
             ((real_pow:real->num->real) (a:real) (n:num)))
             ((real_of_num:num->real)0)) [23]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [real_gt; REAL_MUL_LT; REAL_MUL_GT]),8,7,18,22;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,18,23;
      ((ODD:num->bool) (n:num)
       ==> (real_gt:real->real->bool)
           ((real_mul:real->real->real) (a:real)
           ((real_pow:real->num->real) (a:real) (n:num)))
           ((real_of_num:num->real)0)) /\
      ((EVEN:num->bool) (n:num)
       ==> (real_lt:real->real->bool)
           ((real_mul:real->real->real) (a:real)
           ((real_pow:real->num->real) (a:real) (n:num)))
           ((real_of_num:num->real)0)) [24]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (DISJ_CASES_TAC (ISPEC (parse_term "n:num") EVEN_OR_ODD)),8,7,9,17;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [EVEN; ODD; real_pow; NOT_EVEN; NOT_ODD]),8,7,24;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (fun x -> then_ (REWRITE_ASSUMS [x]) (ASSUME_TAC x))),5,6;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
|miz}))]);;

(* }}} *)

let EVEN_ODD_POW = prove_by_refinement(
  `!a n.  a <> &0 ==>
          (EVEN n ==> a pow n > &0) /\
          (ODD n ==> a < &0 ==> a pow n < &0) /\
          (ODD n ==> a > &0 ==> a pow n > &0)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/rqe_real.ml:452:4:EVEN_ODD_POW:0", {miz|!(a:real) (n:num).
    (a:real) <> (real_of_num:num->real)0
    ==> ((EVEN:num->bool) (n:num)
         ==> (real_gt:real->real->bool)
             ((real_pow:real->num->real) (a:real) (n:num))
             ((real_of_num:num->real)0)) /\
        ((ODD:num->bool) (n:num)
         ==> (real_lt:real->real->bool) (a:real)
             ((real_of_num:num->real)0)
         ==> (real_lt:real->real->bool)
             ((real_pow:real->num->real) (a:real) (n:num))
             ((real_of_num:num->real)0)) /\
        ((ODD:num->bool) (n:num)
         ==> (real_gt:real->real->bool) (a:real)
             ((real_of_num:num->real)0)
         ==> (real_gt:real->real->bool)
             ((real_pow:real->num->real) (a:real) (n:num))
             ((real_of_num:num->real)0)) [1]
proof
  !(a:real) (n:num).
      ~((a:real) = (real_of_num:num->real)0)
      ==> ((EVEN:num->bool) (n:num)
           ==> (real_gt:real->real->bool)
               ((real_pow:real->num->real) (a:real) (n:num))
               ((real_of_num:num->real)0)) /\
          ((ODD:num->bool) (n:num)
           ==> (real_lt:real->real->bool) (a:real)
               ((real_of_num:num->real)0)
           ==> (real_lt:real->real->bool)
               ((real_pow:real->num->real) (a:real) (n:num))
               ((real_of_num:num->real)0)) /\
          ((ODD:num->bool) (n:num)
           ==> (real_gt:real->real->bool) (a:real)
               ((real_of_num:num->real)0)
           ==> (real_gt:real->real->bool)
               ((real_pow:real->num->real) (a:real) (n:num))
               ((real_of_num:num->real)0)) [2]
  proof
    let a be real;
    let n be num;
    (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0) \/
    (real_gt:real->real->bool) (a:real) ((real_of_num:num->real)0) \/
    (a:real) = (real_of_num:num->real)0 [3] by REAL_ARITH_TAC;
    (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0)
    ==> ~((a:real) = (real_of_num:num->real)0)
    ==> ((EVEN:num->bool) (n:num)
         ==> (real_gt:real->real->bool)
             ((real_pow:real->num->real) (a:real) (n:num))
             ((real_of_num:num->real)0)) /\
        ((ODD:num->bool) (n:num)
         ==> (real_lt:real->real->bool) (a:real)
             ((real_of_num:num->real)0)
         ==> (real_lt:real->real->bool)
             ((real_pow:real->num->real) (a:real) (n:num))
             ((real_of_num:num->real)0)) /\
        ((ODD:num->bool) (n:num)
         ==> (real_gt:real->real->bool) (a:real)
             ((real_of_num:num->real)0)
         ==> (real_gt:real->real->bool)
             ((real_pow:real->num->real) (a:real) (n:num))
             ((real_of_num:num->real)0)) [4]
    proof
      assume (real_lt:real->real->bool) (a:real)
             ((real_of_num:num->real)0) [5];
      (EVEN:num->bool) (n:num)
      ==> ~((a:real) = (real_of_num:num->real)0)
      ==> (real_gt:real->real->bool)
          ((real_pow:real->num->real) (a:real) (n:num))
          ((real_of_num:num->real)0) [6]
      proof
        assume (EVEN:num->bool) (n:num) [7];
        assume ~((a:real) = (real_of_num:num->real)0) [8];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [PARITY_POW_LT]),5,8,7;
      (ODD:num->bool) (n:num)
      ==> ~((a:real) = (real_of_num:num->real)0)
      ==> (real_lt:real->real->bool)
          ((real_pow:real->num->real) (a:real) (n:num))
          ((real_of_num:num->real)0) [9]
      proof
        assume (ODD:num->bool) (n:num) [10];
        assume ~((a:real) = (real_of_num:num->real)0) [11];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [PARITY_POW_LT]),5,11,10;
      (real_gt:real->real->bool) (a:real) ((real_of_num:num->real)0)
      ==> (ODD:num->bool) (n:num)
      ==> ~((a:real) = (real_of_num:num->real)0)
      ==> (real_gt:real->real->bool)
          ((real_pow:real->num->real) (a:real) (n:num))
          ((real_of_num:num->real)0) [12]
      proof
        assume (real_gt:real->real->bool) (a:real)
               ((real_of_num:num->real)0) [13];
        assume (ODD:num->bool) (n:num) [14];
        assume ~((a:real) = (real_of_num:num->real)0) [15];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [REAL_POW_LT; real_gt]),5,15,14,13;
    qed by MIZ3_HOL_BRANCHES [""] 3 (REPEAT STRIP_TAC),5,6,9,12;
    (real_gt:real->real->bool) (a:real) ((real_of_num:num->real)0)
    ==> ~((a:real) = (real_of_num:num->real)0)
    ==> ((EVEN:num->bool) (n:num)
         ==> (real_gt:real->real->bool)
             ((real_pow:real->num->real) (a:real) (n:num))
             ((real_of_num:num->real)0)) /\
        ((ODD:num->bool) (n:num)
         ==> (real_lt:real->real->bool) (a:real)
             ((real_of_num:num->real)0)
         ==> (real_lt:real->real->bool)
             ((real_pow:real->num->real) (a:real) (n:num))
             ((real_of_num:num->real)0)) /\
        ((ODD:num->bool) (n:num)
         ==> (real_gt:real->real->bool) (a:real)
             ((real_of_num:num->real)0)
         ==> (real_gt:real->real->bool)
             ((real_pow:real->num->real) (a:real) (n:num))
             ((real_of_num:num->real)0)) [16]
    proof
      assume (real_gt:real->real->bool) (a:real)
             ((real_of_num:num->real)0) [17];
      (EVEN:num->bool) (n:num)
      ==> ~((a:real) = (real_of_num:num->real)0)
      ==> (real_gt:real->real->bool)
          ((real_pow:real->num->real) (a:real) (n:num))
          ((real_of_num:num->real)0) [18]
      proof
        assume (EVEN:num->bool) (n:num) [19];
        assume ~((a:real) = (real_of_num:num->real)0) [20];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [REAL_POW_LT; real_gt]),17,20,19;
      (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0)
      ==> (ODD:num->bool) (n:num)
      ==> ~((a:real) = (real_of_num:num->real)0)
      ==> (real_lt:real->real->bool)
          ((real_pow:real->num->real) (a:real) (n:num))
          ((real_of_num:num->real)0) [21]
      proof
        assume (real_lt:real->real->bool) (a:real)
               ((real_of_num:num->real)0) [22];
        assume (ODD:num->bool) (n:num) [23];
        assume ~((a:real) = (real_of_num:num->real)0) [24];
        (real_gt:real->real->bool) (a:real) ((real_of_num:num->real)0)
        ==> ~((a:real) = (real_of_num:num->real)0)
        ==> (ODD:num->bool) (n:num)
        ==> (real_lt:real->real->bool) (a:real)
            ((real_of_num:num->real)0)
        ==> (real_lt:real->real->bool)
            ((real_pow:real->num->real) (a:real) (n:num))
            ((real_of_num:num->real)0) [25]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REAL_ARITH_TAC),17,24,23,22;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EVERY_ASSUM MP_TAC),17,24,23,22,25;
      (ODD:num->bool) (n:num)
      ==> ~((a:real) = (real_of_num:num->real)0)
      ==> (real_gt:real->real->bool)
          ((real_pow:real->num->real) (a:real) (n:num))
          ((real_of_num:num->real)0) [26]
      proof
        assume (ODD:num->bool) (n:num) [27];
        assume ~((a:real) = (real_of_num:num->real)0) [28];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [REAL_POW_LT; real_gt]),17,28,27;
    qed by MIZ3_HOL_BRANCHES [""] 3 (REPEAT STRIP_TAC),17,18,21,26;
    (a:real) = (real_of_num:num->real)0
    ==> ~((a:real) = (real_of_num:num->real)0)
    ==> ((EVEN:num->bool) (n:num)
         ==> (real_gt:real->real->bool)
             ((real_pow:real->num->real) (a:real) (n:num))
             ((real_of_num:num->real)0)) /\
        ((ODD:num->bool) (n:num)
         ==> (real_lt:real->real->bool) (a:real)
             ((real_of_num:num->real)0)
         ==> (real_lt:real->real->bool)
             ((real_pow:real->num->real) (a:real) (n:num))
             ((real_of_num:num->real)0)) /\
        ((ODD:num->bool) (n:num)
         ==> (real_gt:real->real->bool) (a:real)
             ((real_of_num:num->real)0)
         ==> (real_gt:real->real->bool)
             ((real_pow:real->num->real) (a:real) (n:num))
             ((real_of_num:num->real)0)) [29]
    proof
      assume (a:real) = (real_of_num:num->real)0 [30];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),30;
    (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0) \/
    (real_gt:real->real->bool) (a:real) ((real_of_num:num->real)0) \/
    (a:real) = (real_of_num:num->real)0
    ==> ~((a:real) = (real_of_num:num->real)0)
    ==> ((EVEN:num->bool) (n:num)
         ==> (real_gt:real->real->bool)
             ((real_pow:real->num->real) (a:real) (n:num))
             ((real_of_num:num->real)0)) /\
        ((ODD:num->bool) (n:num)
         ==> (real_lt:real->real->bool) (a:real)
             ((real_of_num:num->real)0)
         ==> (real_lt:real->real->bool)
             ((real_pow:real->num->real) (a:real) (n:num))
             ((real_of_num:num->real)0)) /\
        ((ODD:num->bool) (n:num)
         ==> (real_gt:real->real->bool) (a:real)
             ((real_of_num:num->real)0)
         ==> (real_gt:real->real->bool)
             ((real_pow:real->num->real) (a:real) (n:num))
             ((real_of_num:num->real)0)) [31]
      by MIZ3_HOL_BRANCHES [] 3 (STRIP_TAC),4,16,29;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (CLAIM (parse_term "a < &0 \\/ a > &0 \\/ (a = &0)")),3,31;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NEQ]),2;
|miz}))]);;
(* }}} *)

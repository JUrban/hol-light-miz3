(* ========================================================================= *)
(* Calculation with integer-valued reals.                                    *)
(*                                                                           *)
(*       John Harrison, University of Cambridge Computer Laboratory          *)
(*                                                                           *)
(*            (c) Copyright, University of Cambridge 1998                    *)
(*              (c) Copyright, John Harrison 1998-2007                       *)
(* ========================================================================= *)

needs "realax.ml";;

(* ------------------------------------------------------------------------- *)
(* Syntax operations on integer constants of type ":real".                   *)
(* ------------------------------------------------------------------------- *)

let is_realintconst tm =
  match tm with
    Comb(Const("real_of_num",_),n) -> is_numeral n
  | Comb(Const("real_neg",_),Comb(Const("real_of_num",_),n)) ->
      is_numeral n && not(dest_numeral n =/ num_0)
  | _ -> false;;

let dest_realintconst tm =
  match tm with
    Comb(Const("real_of_num",_),n) -> dest_numeral n
  | Comb(Const("real_neg",_),Comb(Const("real_of_num",_),n)) ->
        let nn = dest_numeral n in
        if nn <>/ num_0 then minus_num(dest_numeral n)
        else failwith "dest_realintconst"
  | _ -> failwith "dest_realintconst";;

let mk_realintconst =
  let cast_tm = `real_of_num` and neg_tm = `(--)` in
  let mk_numconst n = mk_comb(cast_tm,mk_numeral n) in
  fun x -> if x </ num_0 then mk_comb(neg_tm,mk_numconst(minus_num x))
           else mk_numconst x;;

let is_ratconst tm =
  match tm with
    Comb(Comb(Const("real_div",_),p),q) ->
        is_realintconst p && is_realintconst q &&
        (let m = dest_realintconst p and n = dest_realintconst q in
         n >/ num_1 && gcd_num m n =/ num_1)
  | _ -> is_realintconst tm;;

let rat_of_term tm =
  match tm with
    Comb(Comb(Const("real_div",_),p),q) ->
        let m = dest_realintconst p and n = dest_realintconst q in
        if n >/ num_1 && gcd_num m n =/ num_1 then m // n
        else failwith "rat_of_term"
  | _ -> dest_realintconst tm;;

let term_of_rat =
  let div_tm = `(/)` in
  fun x ->
    let p,q = numdom x in
    let ptm = mk_realintconst p in
    if q =/ num_1 then ptm
    else mk_comb(mk_comb(div_tm,ptm),mk_realintconst q);;

(* ------------------------------------------------------------------------- *)
(* Some elementary "bootstrapping" lemmas we need below.                     *)
(* ------------------------------------------------------------------------- *)

let REAL_ADD_AC = Miz3_inline.prove
 (`(m + n = n + m) /\
   ((m + n) + p = m + (n + p)) /\
   (m + (n + p) = n + (m + p))`,
  ("@binding:calc_int.ml:66:4:REAL_ADD_AC:0", {miz|parameter n m p be real;
(real_add:real->real->real) (m:real) (n:real) =
(real_add:real->real->real) (n:real) (m:real) /\
(real_add:real->real->real)
((real_add:real->real->real) (m:real) (n:real))
(p:real) =
(real_add:real->real->real) (m:real)
((real_add:real->real->real) (n:real) (p:real)) /\
(real_add:real->real->real) (m:real)
((real_add:real->real->real) (n:real) (p:real)) =
(real_add:real->real->real) (n:real)
((real_add:real->real->real) (m:real) (p:real)) [1] by MESON_TAC [REAL_ADD_ASSOC; REAL_ADD_SYM];
|miz}));;

let REAL_ADD_RINV = Miz3_inline.prove
 (`!x. x + --x = &0`,
  ("@binding:calc_int.ml:72:4:REAL_ADD_RINV:0", {miz|!(x:real).
    (real_add:real->real->real) (x:real)
    ((real_neg:real->real) (x:real)) =
    (real_of_num:num->real)0 [1] by MESON_TAC [REAL_ADD_SYM; REAL_ADD_LINV];
|miz}));;

let REAL_EQ_ADD_LCANCEL = Miz3_inline.prove
 (`!x y z. (x + y = x + z) <=> (y = z)`,
  ("@binding:calc_int.ml:76:4:REAL_EQ_ADD_LCANCEL:0", {miz|!(x:real) (y:real) (z:real).
    ((real_add:real->real->real) (x:real) (y:real) =
     (real_add:real->real->real) (x:real) (z:real)) =
    (y:real) =
    (z:real) [1]
proof
  let x y z be real;
  (real_add:real->real->real) (x:real) (y:real) =
  (real_add:real->real->real) (x:real) (z:real)
  ==> (y:real) = (z:real) [2]
  proof
    assume (real_add:real->real->real) (x:real) (y:real) =
           (real_add:real->real->real) (x:real) (z:real) [3];
    (real_add:real->real->real) ((real_neg:real->real) (x:real))
    ((real_add:real->real->real) (x:real) (y:real)) =
    (real_add:real->real->real) ((real_neg:real->real) (x:real))
    ((real_add:real->real->real) (x:real) (z:real))
    ==> (y:real) = (z:real) [4]
      by REWRITE_TAC [REAL_ADD_ASSOC; REAL_ADD_LINV; REAL_ADD_LID];
    (y:real) = (z:real) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) MP_TAC (AP_TERM (parse_term "(+) (--x)")))),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,5;
  (y:real) = (z:real)
  ==> (real_add:real->real->real) (x:real) (y:real) =
      (real_add:real->real->real) (x:real) (z:real) [6]
  proof
    assume (y:real) = (z:real) [7];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),7;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,6;
|miz}));;

let REAL_EQ_ADD_RCANCEL = Miz3_inline.prove
 (`!x y z. (x + z = y + z) <=> (x = y)`,
  ("@binding:calc_int.ml:82:4:REAL_EQ_ADD_RCANCEL:0", {miz|!(x:real) (y:real) (z:real).
    ((real_add:real->real->real) (x:real) (z:real) =
     (real_add:real->real->real) (y:real) (z:real)) =
    (x:real) =
    (y:real) [1] by MESON_TAC [REAL_ADD_SYM; REAL_EQ_ADD_LCANCEL];
|miz}));;

let REAL_MUL_RZERO = Miz3_inline.prove
 (`!x. x * &0 = &0`,
  ("@binding:calc_int.ml:86:4:REAL_MUL_RZERO:0", {miz|!(x:real).
    (real_mul:real->real->real) (x:real) ((real_of_num:num->real)0) =
    (real_of_num:num->real)0 [1] by MESON_TAC [REAL_EQ_ADD_RCANCEL; REAL_ADD_LDISTRIB; REAL_ADD_LID];
|miz}));;

let REAL_MUL_LZERO = Miz3_inline.prove
 (`!x. &0 * x = &0`,
  ("@binding:calc_int.ml:90:4:REAL_MUL_LZERO:0", {miz|!(x:real).
    (real_mul:real->real->real) ((real_of_num:num->real)0) (x:real) =
    (real_of_num:num->real)0 [1] by MESON_TAC [REAL_MUL_SYM; REAL_MUL_RZERO];
|miz}));;

let REAL_NEG_NEG = Miz3_inline.prove
 (`!x. --(--x) = x`,
  ("@binding:calc_int.ml:94:4:REAL_NEG_NEG:0", {miz|!(x:real).
    (real_neg:real->real) ((real_neg:real->real) (x:real)) = (x:real) [1] by MESON_TAC [REAL_EQ_ADD_RCANCEL; REAL_ADD_LINV; REAL_ADD_SYM; REAL_ADD_LINV];
|miz}));;

let REAL_MUL_RNEG = Miz3_inline.prove
 (`!x y. x * (--y) = -- (x * y)`,
  ("@binding:calc_int.ml:99:4:REAL_MUL_RNEG:0", {miz|!(x:real) (y:real).
    (real_mul:real->real->real) (x:real)
    ((real_neg:real->real) (y:real)) =
    (real_neg:real->real)
    ((real_mul:real->real->real) (x:real) (y:real)) [1] by MESON_TAC
  [REAL_EQ_ADD_RCANCEL; REAL_ADD_LDISTRIB; REAL_ADD_LINV; REAL_MUL_RZERO];
|miz}));;

let REAL_MUL_LNEG = Miz3_inline.prove
 (`!x y. (--x) * y = -- (x * y)`,
  ("@binding:calc_int.ml:104:4:REAL_MUL_LNEG:0", {miz|!(x:real) (y:real).
    (real_mul:real->real->real) ((real_neg:real->real) (x:real))
    (y:real) =
    (real_neg:real->real)
    ((real_mul:real->real->real) (x:real) (y:real)) [1] by MESON_TAC [REAL_MUL_SYM; REAL_MUL_RNEG];
|miz}));;

let REAL_NEG_ADD = Miz3_inline.prove
 (`!x y. --(x + y) = --x + --y`,
  ("@binding:calc_int.ml:108:4:REAL_NEG_ADD:0", {miz|!(x:real) (y:real).
    (real_neg:real->real)
    ((real_add:real->real->real) (x:real) (y:real)) =
    (real_add:real->real->real) ((real_neg:real->real) (x:real))
    ((real_neg:real->real) (y:real)) [1]
proof
  let x y be real;
  (real_of_num:num->real)0 =
  (real_add:real->real->real)
  ((real_add:real->real->real) ((real_neg:real->real) (x:real))
  (x:real))
  ((real_add:real->real->real) ((real_neg:real->real) (y:real))
  (y:real)) [2] by REWRITE_TAC [REAL_ADD_LINV; REAL_ADD_LID];
  (real_of_num:num->real)0 =
  (real_add:real->real->real)
  ((real_add:real->real->real) ((real_neg:real->real) (x:real))
  ((real_neg:real->real) (y:real)))
  ((real_add:real->real->real) (x:real) (y:real)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC
  [AC REAL_ADD_AC
     (parse_term
        "(real_add:real->real->real) ((real_add:real->real->real) (a:real) (b:real))\n((real_add:real->real->real) (c:real) (d:real)) =\n(real_add:real->real->real) ((real_add:real->real->real) (a:real) (c:real))\n((real_add:real->real->real) (b:real) (d:real))")]),2;
  (real_add:real->real->real)
  ((real_neg:real->real)
  ((real_add:real->real->real) (x:real) (y:real)))
  ((real_add:real->real->real) (x:real) (y:real)) =
  (real_add:real->real->real)
  ((real_add:real->real->real) ((real_neg:real->real) (x:real))
  ((real_neg:real->real) (y:real)))
  ((real_add:real->real->real) (x:real) (y:real)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_ADD_LINV]),3;
  ?(z:real).
      (real_add:real->real->real)
      ((real_neg:real->real)
      ((real_add:real->real->real) (x:real) (y:real)))
      (z:real) =
      (real_add:real->real->real)
      ((real_add:real->real->real) ((real_neg:real->real) (x:real))
      ((real_neg:real->real) (y:real)))
      (z:real) [5]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "(real_add:real->real->real) (x:real) (y:real)")),4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (GEN_ALL (fst (EQ_IMP_RULE (SPEC_ALL REAL_EQ_ADD_RCANCEL))))),5;
|miz}));;

let REAL_ADD_RID = Miz3_inline.prove
 (`!x. x + &0 = x`,
  ("@binding:calc_int.ml:116:4:REAL_ADD_RID:0", {miz|!(x:real).
    (real_add:real->real->real) (x:real) ((real_of_num:num->real)0) =
    (x:real) [1] by MESON_TAC [REAL_ADD_SYM; REAL_ADD_LID];
|miz}));;

let REAL_NEG_0 = Miz3_inline.prove
 (`--(&0) = &0`,
  ("@binding:calc_int.ml:120:4:REAL_NEG_0:0", {miz|(real_neg:real->real) ((real_of_num:num->real)0) =
(real_of_num:num->real)0 [1] by MESON_TAC [REAL_ADD_LINV; REAL_ADD_RID];
|miz}));;

let REAL_LE_LNEG = Miz3_inline.prove
 (`!x y. --x <= y <=> &0 <= x + y`,
  ("@binding:calc_int.ml:124:4:REAL_LE_LNEG:0", {miz|!(x:real) (y:real).
    (real_le:real->real->bool) ((real_neg:real->real) (x:real))
    (y:real) =
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_add:real->real->real) (x:real) (y:real)) [1]
proof
  let x y be real;
  (real_le:real->real->bool)
  ((real_add:real->real->real) (x:real)
  ((real_neg:real->real) (x:real)))
  ((real_add:real->real->real) (x:real) (y:real))
  ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_add:real->real->real) (x:real) (y:real)) [2]
    by REWRITE_TAC [ONCE_REWRITE_RULE [REAL_ADD_SYM] REAL_ADD_LINV];
  (!(x':real).
       (real_le:real->real->bool)
       ((real_add:real->real->real) (x':real)
       ((real_neg:real->real) (x:real)))
       ((real_add:real->real->real) (x':real) (y:real)))
  ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_add:real->real->real) (x:real) (y:real)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "x:real")))),2;
  (real_le:real->real->bool) ((real_neg:real->real) (x:real)) (y:real)
  ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((real_add:real->real->real) (x:real) (y:real)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP REAL_LE_LADD_IMP))),3;
  (real_le:real->real->bool)
  ((real_add:real->real->real) ((real_neg:real->real) (x:real))
  ((real_of_num:num->real)0))
  ((real_add:real->real->real) ((real_neg:real->real) (x:real))
  ((real_add:real->real->real) (x:real) (y:real)))
  ==> (real_le:real->real->bool) ((real_neg:real->real) (x:real))
      (y:real) [5] by REWRITE_TAC
  [REAL_ADD_LINV;
  REAL_ADD_ASSOC;
  REAL_ADD_LID;
  ONCE_REWRITE_RULE [REAL_ADD_SYM] REAL_ADD_LID];
  (!(x':real).
       (real_le:real->real->bool)
       ((real_add:real->real->real) (x':real)
       ((real_of_num:num->real)0))
       ((real_add:real->real->real) (x':real)
       ((real_add:real->real->real) (x:real) (y:real))))
  ==> (real_le:real->real->bool) ((real_neg:real->real) (x:real))
      (y:real) [6]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "--x")))),5;
  (real_le:real->real->bool) ((real_of_num:num->real)0)
  ((real_add:real->real->real) (x:real) (y:real))
  ==> (real_le:real->real->bool) ((real_neg:real->real) (x:real))
      (y:real) [7]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP REAL_LE_LADD_IMP))),6;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),4,7;
|miz}));;

let REAL_LE_NEG2 = Miz3_inline.prove
 (`!x y. --x <= --y <=> y <= x`,
  ("@binding:calc_int.ml:134:4:REAL_LE_NEG2:0", {miz|!(x:real) (y:real).
    (real_le:real->real->bool) ((real_neg:real->real) (x:real))
    ((real_neg:real->real) (y:real)) =
    (real_le:real->real->bool) (y:real) (x:real) [1]
proof
  !(y:real) (x:real).
      (real_le:real->real->bool) ((real_neg:real->real) (x:real))
      ((real_neg:real->real) (y:real)) =
      (real_le:real->real->bool) (y:real) (x:real) [2]
  proof
    let y x be real;
    (real_add:real->real->real) (x:real) ((real_neg:real->real) (y:real)) =
    (real_add:real->real->real) ((real_neg:real->real) (y:real)) (x:real) [3]
      by MATCH_ACCEPT_TAC REAL_ADD_SYM;
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_add:real->real->real) (x:real)
    ((real_neg:real->real) (y:real))) =
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_add:real->real->real) ((real_neg:real->real) (y:real))
    (x:real)) [4] by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),3;
    (real_le:real->real->bool) ((real_neg:real->real) (x:real))
    ((real_neg:real->real) (y:real)) =
    (real_le:real->real->bool)
    ((real_neg:real->real) ((real_neg:real->real) (y:real)))
    (x:real) [5]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_LE_LNEG]),4;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) RAND_CONV LAND_CONV) [GSYM REAL_NEG_NEG]),5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let REAL_LE_RNEG = Miz3_inline.prove
 (`!x y. x <= --y <=> x + y <= &0`,
  ("@binding:calc_int.ml:141:4:REAL_LE_RNEG:0", {miz|!(x:real) (y:real).
    (real_le:real->real->bool) (x:real)
    ((real_neg:real->real) (y:real)) =
    (real_le:real->real->bool)
    ((real_add:real->real->real) (x:real) (y:real))
    ((real_of_num:num->real)0) [1]
proof
  let x y be real;
  !(x:real).
      (real_add:real->real->real) ((real_neg:real->real) (x:real))
      (x:real) =
      (real_neg:real->real)
      ((real_add:real->real->real) ((real_neg:real->real) (x:real))
      (x:real)) [2]
  proof
    let x be real;
    (real_add:real->real->real) ((real_neg:real->real) (x:real)) (x:real) =
    (real_add:real->real->real) (x:real) ((real_neg:real->real) (x:real)) [3]
      by MATCH_ACCEPT_TAC REAL_ADD_SYM;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_NEG_ADD; REAL_NEG_NEG]),3;
  (real_of_num:num->real)0 =
  (real_neg:real->real) ((real_of_num:num->real)0) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM REAL_ADD_LINV]),2;
  (real_le:real->real->bool) ((real_of_num:num->real)0) =
  (real_le:real->real->bool)
  ((real_neg:real->real) ((real_of_num:num->real)0)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),4;
  (real_le:real->real->bool) ((real_of_num:num->real)0)
  ((real_neg:real->real)
  ((real_add:real->real->real) (x:real) (y:real))) =
  (real_le:real->real->bool)
  ((real_neg:real->real) ((real_of_num:num->real)0))
  ((real_neg:real->real)
  ((real_add:real->real->real) (x:real) (y:real))) [6]
    by MIZ3_HOL_BRANCHES [] 1 (AP_THM_TAC),5;
  (real_le:real->real->bool) ((real_of_num:num->real)0)
  ((real_neg:real->real)
  ((real_add:real->real->real) (x:real) (y:real))) =
  (real_le:real->real->bool)
  ((real_add:real->real->real) (x:real) (y:real))
  ((real_of_num:num->real)0) [7]
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC RAND_CONV [GSYM REAL_LE_NEG2]),6;
  (real_le:real->real->bool)
  ((real_neg:real->real) ((real_neg:real->real) (x:real)))
  ((real_neg:real->real) (y:real)) =
  (real_le:real->real->bool)
  ((real_add:real->real->real) (x:real) (y:real))
  ((real_of_num:num->real)0) [8]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_LE_LNEG; GSYM REAL_NEG_ADD]),7;
qed
  by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) LAND_CONV LAND_CONV) [GSYM REAL_NEG_NEG]),8;
|miz}));;

let REAL_OF_NUM_POW = Miz3_inline.prove
 (`!x n. (&x) pow n = &(x EXP n)`,
  ("@binding:calc_int.ml:152:4:REAL_OF_NUM_POW:0", {miz|!(x:num) (n:num).
    (real_pow:real->num->real) ((real_of_num:num->real)(x:num)) (n:num) =
    (real_of_num:num->real)((x:num) EXP (n:num)) [1]
proof
  let x be num;
  (real_pow:real->num->real) ((real_of_num:num->real)(x:num)) 0 =
  (real_of_num:num->real)((x:num) EXP 0) [2]
    by ASM_REWRITE_TAC [real_pow; EXP; REAL_OF_NUM_MUL];
  !(n:num).
      (real_pow:real->num->real) ((real_of_num:num->real)(x:num))
      (n:num) =
      (real_of_num:num->real)((x:num) EXP (n:num))
      ==> (real_pow:real->num->real) ((real_of_num:num->real)(x:num))
          ((SUC:num->num) (n:num)) =
          (real_of_num:num->real)((x:num) EXP (SUC:num->num) (n:num)) [3]
  proof
    let n be num;
    assume (real_pow:real->num->real) ((real_of_num:num->real)(x:num))
           (n:num) =
           (real_of_num:num->real)((x:num) EXP (n:num)) [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [real_pow; EXP; REAL_OF_NUM_MUL]),4;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let REAL_POW_NEG = Miz3_inline.prove
 (`!x n. (--x) pow n = if EVEN n then x pow n else --(x pow n)`,
  ("@binding:calc_int.ml:157:4:REAL_POW_NEG:0", {miz|!(x:real) (n:num).
    (real_pow:real->num->real) ((real_neg:real->real) (x:real)) (n:num) =
    (if (EVEN:num->bool) (n:num)
     then (real_pow:real->num->real) (x:real) (n:num)
     else (real_neg:real->real)
          ((real_pow:real->num->real) (x:real) (n:num))) [1]
proof
  let x be real;
  (real_pow:real->num->real) ((real_neg:real->real) (x:real)) 0 =
  (if (EVEN:num->bool) 0
   then (real_pow:real->num->real) (x:real) 0
   else (real_neg:real->real) ((real_pow:real->num->real) (x:real) 0)) [2]
    by ASM_REWRITE_TAC [real_pow; EVEN];
  !(n:num).
      (real_pow:real->num->real) ((real_neg:real->real) (x:real))
      (n:num) =
      (if (EVEN:num->bool) (n:num)
       then (real_pow:real->num->real) (x:real) (n:num)
       else (real_neg:real->real)
            ((real_pow:real->num->real) (x:real) (n:num)))
      ==> (real_pow:real->num->real) ((real_neg:real->real) (x:real))
          ((SUC:num->num) (n:num)) =
          (if (EVEN:num->bool) ((SUC:num->num) (n:num))
           then (real_pow:real->num->real) (x:real)
                ((SUC:num->num) (n:num))
           else (real_neg:real->real)
                ((real_pow:real->num->real) (x:real)
                ((SUC:num->num) (n:num)))) [3]
  proof
    let n be num;
    assume (real_pow:real->num->real) ((real_neg:real->real) (x:real))
           (n:num) =
           (if (EVEN:num->bool) (n:num)
            then (real_pow:real->num->real) (x:real) (n:num)
            else (real_neg:real->real)
                 ((real_pow:real->num->real) (x:real) (n:num))) [4];
    (EVEN:num->bool) (n:num)
    ==> (real_mul:real->real->real) ((real_neg:real->real) (x:real))
        (if (EVEN:num->bool) (n:num)
         then (real_pow:real->num->real) (x:real) (n:num)
         else (real_neg:real->real)
              ((real_pow:real->num->real) (x:real) (n:num))) =
        (if ~(EVEN:num->bool) (n:num)
         then (real_mul:real->real->real) (x:real)
              ((real_pow:real->num->real) (x:real) (n:num))
         else (real_neg:real->real)
              ((real_mul:real->real->real) (x:real)
              ((real_pow:real->num->real) (x:real) (n:num)))) [5]
    proof
      assume (EVEN:num->bool) (n:num) [6];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [REAL_MUL_RNEG; REAL_MUL_LNEG; REAL_NEG_NEG]),4,6;
    ~(EVEN:num->bool) (n:num)
    ==> (real_mul:real->real->real) ((real_neg:real->real) (x:real))
        (if (EVEN:num->bool) (n:num)
         then (real_pow:real->num->real) (x:real) (n:num)
         else (real_neg:real->real)
              ((real_pow:real->num->real) (x:real) (n:num))) =
        (if ~(EVEN:num->bool) (n:num)
         then (real_mul:real->real->real) (x:real)
              ((real_pow:real->num->real) (x:real) (n:num))
         else (real_neg:real->real)
              ((real_mul:real->real->real) (x:real)
              ((real_pow:real->num->real) (x:real) (n:num)))) [7]
    proof
      assume ~(EVEN:num->bool) (n:num) [8];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [REAL_MUL_RNEG; REAL_MUL_LNEG; REAL_NEG_NEG]),4,8;
    (real_mul:real->real->real) ((real_neg:real->real) (x:real))
    (if (EVEN:num->bool) (n:num)
     then (real_pow:real->num->real) (x:real) (n:num)
     else (real_neg:real->real)
          ((real_pow:real->num->real) (x:real) (n:num))) =
    (if ~(EVEN:num->bool) (n:num)
     then (real_mul:real->real->real) (x:real)
          ((real_pow:real->num->real) (x:real) (n:num))
     else (real_neg:real->real)
          ((real_mul:real->real->real) (x:real)
          ((real_pow:real->num->real) (x:real) (n:num)))) [9]
      by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "EVEN n")),4,5,7;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [real_pow; EVEN]),4,9;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let REAL_ABS_NUM = Miz3_inline.prove
 (`!n. abs(&n) = &n`,
  ("@binding:calc_int.ml:164:4:REAL_ABS_NUM:0", {miz|!(n:num).
    (real_abs:real->real) ((real_of_num:num->real)(n:num)) =
    (real_of_num:num->real)(n:num) [1] by REWRITE_TAC [real_abs; REAL_OF_NUM_LE; LE_0];
|miz}));;

let REAL_ABS_NEG = Miz3_inline.prove
 (`!x. abs(--x) = abs x`,
  ("@binding:calc_int.ml:168:4:REAL_ABS_NEG:0", {miz|!(x:real).
    (real_abs:real->real) ((real_neg:real->real) (x:real)) =
    (real_abs:real->real) (x:real) [1]
proof
  !(x:real).
      (if (real_le:real->real->bool) (x:real)
          ((real_of_num:num->real)0)
       then (real_neg:real->real) (x:real)
       else (x:real)) =
      (if (real_le:real->real->bool) ((real_of_num:num->real)0)
          (x:real)
       then (x:real)
       else (real_neg:real->real) (x:real)) [2]
    by MESON_TAC [REAL_LE_TOTAL; REAL_LE_ANTISYM; REAL_NEG_0];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_abs; REAL_LE_RNEG; REAL_NEG_NEG; REAL_ADD_LID]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* First, the conversions on integer constants.                              *)
(* ------------------------------------------------------------------------- *)

let REAL_INT_LE_CONV,REAL_INT_LT_CONV,
    REAL_INT_GE_CONV,REAL_INT_GT_CONV,REAL_INT_EQ_CONV =
  let tth =
    TAUT `(F /\ F <=> F) /\ (F /\ T <=> F) /\
          (T /\ F <=> F) /\ (T /\ T <=> T)` in
  let nth = TAUT `(~T <=> F) /\ (~F <=> T)` in
  let NUM2_EQ_CONV = BINOP_CONV NUM_EQ_CONV THENC GEN_REWRITE_CONV I [tth] in
  let NUM2_NE_CONV =
    RAND_CONV NUM2_EQ_CONV THENC
    GEN_REWRITE_CONV I [nth] in
  let [pth_le1; pth_le2a; pth_le2b; pth_le3] = (CONJUNCTS o prove)
   (`(--(&m) <= &n <=> T) /\
     (&m <= &n <=> m <= n) /\
     (--(&m) <= --(&n) <=> n <= m) /\
     (&m <= --(&n) <=> (m = 0) /\ (n = 0))`,
    REWRITE_TAC[REAL_LE_NEG2] THEN
    REWRITE_TAC[REAL_LE_LNEG; REAL_LE_RNEG] THEN
    REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LE; LE_0] THEN
    REWRITE_TAC[LE; ADD_EQ_0]) in
  let REAL_INT_LE_CONV = FIRST_CONV
   [GEN_REWRITE_CONV I [pth_le1];
    GEN_REWRITE_CONV I [pth_le2a; pth_le2b] THENC NUM_LE_CONV;
    GEN_REWRITE_CONV I [pth_le3] THENC NUM2_EQ_CONV] in
  let [pth_lt1; pth_lt2a; pth_lt2b; pth_lt3] = (CONJUNCTS o prove)
   (`(&m < --(&n) <=> F) /\
     (&m < &n <=> m < n) /\
     (--(&m) < --(&n) <=> n < m) /\
     (--(&m) < &n <=> ~((m = 0) /\ (n = 0)))`,
    REWRITE_TAC[pth_le1; pth_le2a; pth_le2b; pth_le3;
                GSYM NOT_LE; real_lt] THEN
    CONV_TAC TAUT) in
  let REAL_INT_LT_CONV = FIRST_CONV
   [GEN_REWRITE_CONV I [pth_lt1];
    GEN_REWRITE_CONV I [pth_lt2a; pth_lt2b] THENC NUM_LT_CONV;
    GEN_REWRITE_CONV I [pth_lt3] THENC NUM2_NE_CONV] in
  let [pth_ge1; pth_ge2a; pth_ge2b; pth_ge3] = (CONJUNCTS o prove)
   (`(&m >= --(&n) <=> T) /\
     (&m >= &n <=> n <= m) /\
     (--(&m) >= --(&n) <=> m <= n) /\
     (--(&m) >= &n <=> (m = 0) /\ (n = 0))`,
    REWRITE_TAC[pth_le1; pth_le2a; pth_le2b; pth_le3; real_ge] THEN
    CONV_TAC TAUT) in
  let REAL_INT_GE_CONV = FIRST_CONV
   [GEN_REWRITE_CONV I [pth_ge1];
    GEN_REWRITE_CONV I [pth_ge2a; pth_ge2b] THENC NUM_LE_CONV;
    GEN_REWRITE_CONV I [pth_ge3] THENC NUM2_EQ_CONV] in
  let [pth_gt1; pth_gt2a; pth_gt2b; pth_gt3] = (CONJUNCTS o prove)
   (`(--(&m) > &n <=> F) /\
     (&m > &n <=> n < m) /\
     (--(&m) > --(&n) <=> m < n) /\
     (&m > --(&n) <=> ~((m = 0) /\ (n = 0)))`,
    REWRITE_TAC[pth_lt1; pth_lt2a; pth_lt2b; pth_lt3; real_gt] THEN
    CONV_TAC TAUT) in
  let REAL_INT_GT_CONV = FIRST_CONV
   [GEN_REWRITE_CONV I [pth_gt1];
    GEN_REWRITE_CONV I [pth_gt2a; pth_gt2b] THENC NUM_LT_CONV;
    GEN_REWRITE_CONV I [pth_gt3] THENC NUM2_NE_CONV] in
  let [pth_eq1a; pth_eq1b; pth_eq2a; pth_eq2b] = (CONJUNCTS o prove)
   (`((&m = &n) <=> (m = n)) /\
     ((--(&m) = --(&n)) <=> (m = n)) /\
     ((--(&m) = &n) <=> (m = 0) /\ (n = 0)) /\
     ((&m = --(&n)) <=> (m = 0) /\ (n = 0))`,
    REWRITE_TAC[GSYM REAL_LE_ANTISYM; GSYM LE_ANTISYM] THEN
    REWRITE_TAC[pth_le1; pth_le2a; pth_le2b; pth_le3; LE; LE_0] THEN
    CONV_TAC TAUT) in
  let REAL_INT_EQ_CONV = FIRST_CONV
   [GEN_REWRITE_CONV I [pth_eq1a; pth_eq1b] THENC NUM_EQ_CONV;
    GEN_REWRITE_CONV I [pth_eq2a; pth_eq2b] THENC NUM2_EQ_CONV] in
  REAL_INT_LE_CONV,REAL_INT_LT_CONV,
  REAL_INT_GE_CONV,REAL_INT_GT_CONV,REAL_INT_EQ_CONV;;

let REAL_INT_NEG_CONV =
  let pth = Miz3_inline.prove
   (`(--(&0) = &0) /\
     (--(--(&x)) = &x)`,
    ("@binding:calc_int.ml:249:12:__miz3_local_9581:0", {miz|parameter x be num;
(real_neg:real->real) ((real_of_num:num->real)0) =
(real_of_num:num->real)0 /\
(real_neg:real->real)
((real_neg:real->real) ((real_of_num:num->real)(x:num))) =
(real_of_num:num->real)(x:num) [1] by REWRITE_TAC [REAL_NEG_NEG; REAL_NEG_0];
|miz})) in
  GEN_REWRITE_CONV I [pth];;

let REAL_INT_MUL_CONV =
  let pth0 = Miz3_inline.prove
   (`(&0 * &x = &0) /\
     (&0 * --(&x) = &0) /\
     (&x * &0 = &0) /\
     (--(&x) * &0 = &0)`,
    ("@binding:calc_int.ml:256:13:__miz3_local_9747:0", {miz|parameter x be num;
(real_mul:real->real->real) ((real_of_num:num->real)0)
((real_of_num:num->real)(x:num)) =
(real_of_num:num->real)0 /\
(real_mul:real->real->real) ((real_of_num:num->real)0)
((real_neg:real->real) ((real_of_num:num->real)(x:num))) =
(real_of_num:num->real)0 /\
(real_mul:real->real->real) ((real_of_num:num->real)(x:num))
((real_of_num:num->real)0) =
(real_of_num:num->real)0 /\
(real_mul:real->real->real)
((real_neg:real->real) ((real_of_num:num->real)(x:num)))
((real_of_num:num->real)0) =
(real_of_num:num->real)0 [1] by REWRITE_TAC [REAL_MUL_LZERO; REAL_MUL_RZERO];
|miz}))
  and pth1,pth2 = (CONJ_PAIR o prove)
   (`((&m * &n = &(m * n)) /\
      (--(&m) * --(&n) = &(m * n))) /\
     ((--(&m) * &n = --(&(m * n))) /\
      (&m * --(&n) = --(&(m * n))))`,
    REWRITE_TAC[REAL_MUL_LNEG; REAL_MUL_RNEG; REAL_NEG_NEG] THEN
    REWRITE_TAC[REAL_OF_NUM_MUL]) in
  FIRST_CONV
   [GEN_REWRITE_CONV I [pth0];
    GEN_REWRITE_CONV I [pth1] THENC RAND_CONV NUM_MULT_CONV;
    GEN_REWRITE_CONV I [pth2] THENC RAND_CONV(RAND_CONV NUM_MULT_CONV)];;

let REAL_INT_ADD_CONV =
  let neg_tm = `(--)` in
  let amp_tm = `&` in
  let add_tm = `(+)` in
  let dest = dest_binop `(+)` in
  let m_tm = `m:num` and n_tm = `n:num` in
  let pth0 = Miz3_inline.prove
   (`(--(&m) + &m = &0) /\
     (&m + --(&m) = &0)`,
    ("@binding:calc_int.ml:280:13:__miz3_local_10550:0", {miz|parameter m be num;
(real_add:real->real->real)
((real_neg:real->real) ((real_of_num:num->real)(m:num)))
((real_of_num:num->real)(m:num)) =
(real_of_num:num->real)0 /\
(real_add:real->real->real) ((real_of_num:num->real)(m:num))
((real_neg:real->real) ((real_of_num:num->real)(m:num))) =
(real_of_num:num->real)0 [1] by REWRITE_TAC [REAL_ADD_LINV; REAL_ADD_RINV];
|miz})) in
  let [pth1; pth2; pth3; pth4; pth5; pth6] = (CONJUNCTS o prove)
   (`(--(&m) + --(&n) = --(&(m + n))) /\
     (--(&m) + &(m + n) = &n) /\
     (--(&(m + n)) + &m = --(&n)) /\
     (&(m + n) + --(&m) = &n) /\
     (&m + --(&(m + n)) = --(&n)) /\
     (&m + &n = &(m + n))`,
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD; REAL_NEG_ADD] THEN
    REWRITE_TAC[REAL_ADD_ASSOC; REAL_ADD_LINV; REAL_ADD_LID] THEN
    REWRITE_TAC[REAL_ADD_RINV; REAL_ADD_LID] THEN
    ONCE_REWRITE_TAC[REAL_ADD_SYM] THEN
    REWRITE_TAC[REAL_ADD_ASSOC; REAL_ADD_LINV; REAL_ADD_LID] THEN
    REWRITE_TAC[REAL_ADD_RINV; REAL_ADD_LID]) in
  GEN_REWRITE_CONV I [pth0] ORELSEC
  (fun tm ->
    try let l,r = dest tm in
        if not(is_realintconst l) || not(is_realintconst r) then failwith ""
        else if rator l = neg_tm then
          if rator r = neg_tm then
            let th1 = INST [rand(rand l),m_tm; rand(rand r),n_tm] pth1 in
            let tm1 = rand(rand(rand(concl th1))) in
            let th2 = AP_TERM neg_tm (AP_TERM amp_tm (NUM_ADD_CONV tm1)) in
            TRANS th1 th2
          else
            let m = rand(rand l) and n = rand r in
            let m' = dest_numeral m and n' = dest_numeral n in
            if m' <=/ n' then
              let p = mk_numeral (n' -/ m') in
              let th1 = INST [m,m_tm; p,n_tm] pth2 in
              let th2 = NUM_ADD_CONV (rand(rand(lhand(concl th1)))) in
              let th3 = AP_TERM (rator tm) (AP_TERM amp_tm (SYM th2)) in
              TRANS th3 th1
            else
              let p = mk_numeral (m' -/ n') in
              let th1 = INST [n,m_tm; p,n_tm] pth3 in
              let th2 = NUM_ADD_CONV (rand(rand(lhand(lhand(concl th1))))) in
              let th3 = AP_TERM neg_tm (AP_TERM amp_tm (SYM th2)) in
              let th4 = AP_THM (AP_TERM add_tm th3) (rand tm) in
              TRANS th4 th1
        else
          if rator r = neg_tm then
            let m = rand l and n = rand(rand r) in
            let m' = dest_numeral m and n' = dest_numeral n in
            if n' <=/ m' then
              let p = mk_numeral (m' -/ n') in
              let th1 = INST [n,m_tm; p,n_tm] pth4 in
              let th2 = NUM_ADD_CONV (rand(lhand(lhand(concl th1)))) in
              let th3 = AP_TERM add_tm (AP_TERM amp_tm (SYM th2)) in
              let th4 = AP_THM th3 (rand tm) in
              TRANS th4 th1
            else
             let p = mk_numeral (n' -/ m') in
             let th1 = INST [m,m_tm; p,n_tm] pth5 in
             let th2 = NUM_ADD_CONV (rand(rand(rand(lhand(concl th1))))) in
             let th3 = AP_TERM neg_tm (AP_TERM amp_tm (SYM th2)) in
             let th4 = AP_TERM (rator tm) th3 in
             TRANS th4 th1
          else
            let th1 = INST [rand l,m_tm; rand r,n_tm] pth6 in
            let tm1 = rand(rand(concl th1)) in
            let th2 = AP_TERM amp_tm (NUM_ADD_CONV tm1) in
            TRANS th1 th2
    with Failure _ -> failwith "REAL_INT_ADD_CONV");;

let REAL_INT_SUB_CONV =
  GEN_REWRITE_CONV I [real_sub] THENC
  TRY_CONV(RAND_CONV REAL_INT_NEG_CONV) THENC
  REAL_INT_ADD_CONV;;

let REAL_INT_POW_CONV =
  let pth1,pth2 = (CONJ_PAIR o prove)
   (`(&x pow n = &(x EXP n)) /\
     ((--(&x)) pow n = if EVEN n then &(x EXP n) else --(&(x EXP n)))`,
    REWRITE_TAC[REAL_OF_NUM_POW; REAL_POW_NEG]) in
  let tth = Miz3_inline.prove
   (`((if T then x:real else y) = x) /\ ((if F then x:real else y) = y)`,
    ("@binding:calc_int.ml:358:12:__miz3_local_13978:0", {miz|parameter x y be real;
(if (T:bool) then (x:real) else (y:real)) = (x:real) /\
(if (F:bool) then (x:real) else (y:real)) = (y:real) [1] by REWRITE_TAC [];
|miz})) in
  let neg_tm = `(--)` in
  (GEN_REWRITE_CONV I [pth1] THENC RAND_CONV NUM_EXP_CONV) ORELSEC
  (GEN_REWRITE_CONV I [pth2] THENC
   RATOR_CONV(RATOR_CONV(RAND_CONV NUM_EVEN_CONV)) THENC
   GEN_REWRITE_CONV I [tth] THENC
   (fun tm -> if rator tm = neg_tm then RAND_CONV(RAND_CONV NUM_EXP_CONV) tm
              else RAND_CONV NUM_EXP_CONV  tm));;

let REAL_INT_ABS_CONV =
  let pth = Miz3_inline.prove
   (`(abs(--(&x)) = &x) /\
     (abs(&x) = &x)`,
    ("@binding:calc_int.ml:370:12:__miz3_local_14462:0", {miz|parameter x be num;
(real_abs:real->real)
((real_neg:real->real) ((real_of_num:num->real)(x:num))) =
(real_of_num:num->real)(x:num) /\
(real_abs:real->real) ((real_of_num:num->real)(x:num)) =
(real_of_num:num->real)(x:num) [1] by REWRITE_TAC [REAL_ABS_NEG; REAL_ABS_NUM];
|miz})) in
  GEN_REWRITE_CONV I [pth];;

let real_int_red_conv_list =
  [`x <= y`,REAL_INT_LE_CONV;
   `x < y`,REAL_INT_LT_CONV;
   `x >= y`,REAL_INT_GE_CONV;
   `x > y`,REAL_INT_GT_CONV;
   `x:real = y`,REAL_INT_EQ_CONV;
   `--x`,CHANGED_CONV REAL_INT_NEG_CONV;
   `abs(x)`,REAL_INT_ABS_CONV;
   `x + y`,REAL_INT_ADD_CONV;
   `x - y`,REAL_INT_SUB_CONV;
   `x * y`,REAL_INT_MUL_CONV;
   `x pow n`,REAL_INT_POW_CONV];;

let REAL_INT_RED_CONV =
  let gconv_net = itlist (uncurry net_of_conv) real_int_red_conv_list
    (basic_net()) in
  REWRITES_CONV gconv_net;;

let REAL_INT_REDUCE_CONV = DEPTH_CONV REAL_INT_RED_CONV;;

let real_int_compute_add_convs =
  let convlist = map (fun pat,the_conv ->
    let c,args = strip_comb pat in (c,length args,the_conv))
    real_int_red_conv_list in
  fun (compset:Compute.compset) ->
    itlist (fun newc () -> Compute.add_conv newc compset) convlist ();;

let REAL_INT_COMPUTE_CONV =
  let cs = Compute.bool_compset () in
  Compute.set_skip cs `COND: bool -> A -> A -> A` (Some 1);
  real_int_compute_add_convs cs;
  Compute.WEAK_CBV_CONV cs;;

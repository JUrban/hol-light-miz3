(* ------------------------------------------------------------------ *)
(* Author and Copyright: Thomas C. Hales                              *)
(* License: GPL http://www.gnu.org/copyleft/gpl.html                  *)
(* Project: FLYSPECK http://www.math.pitt.edu/~thales/flyspeck/       *)
(* ------------------------------------------------------------------ *)



prioritize_real();;

let add_test,test = new_test_suite();;

let twopow =
  new_definition(
        `twopow x = if (?n. (x = (int_of_num n)))
        then ((&2) pow (nabs x))
        else inv((&2) pow (nabs x))`);;

let float =
  new_definition(
                  `float x n = (real_of_int x)*(twopow n)`);;

let interval =
  new_definition(
                   `interval x f eps = ((abs (x-f)) <= eps)`);;

(*--------------------------------------------------------------------*)

let mk_interval a b ex =
   mk_comb(mk_comb (mk_comb (`interval`,a),b),ex);;

add_test("mk_interval",
   mk_interval `#3` `#4` `#1` = `interval #3 #4 #1`);;

let dest_interval intv =
   let (h1,ex) = dest_comb intv in
   let (h2,f) = dest_comb h1 in
   let (h3,a) = dest_comb h2 in
   let _ = assert(h3 = `interval`) in
   (a,f,ex);;

add_test("dest_interval",
   let a = `#3` and b = `#4` and c = `#1` in
   dest_interval (mk_interval a b c) = (a,b,c));;

(*--------------------------------------------------------------------*)

let (dest_int:term-> Num.num) =
  fun b ->
  let dest_pos_int a =
    let (op,nat) = dest_comb a in
    if (fst (dest_const op) = "int_of_num") then (dest_numeral nat)
      else fail() in
    let (op',u) = (dest_comb b) in
    try (if (fst (dest_const op') = "int_neg") then
           minus_num (dest_pos_int u) else
             dest_pos_int b) with
        Failure _ -> failwith "dest_int ";;


let (mk_int:Num.num -> term) =
  fun a ->
    let sgn = Num.sign_num a in
    let abv = Num.abs_num a in
    let r = mk_comb(` &: `,mk_numeral abv) in
    try (if (sgn<0) then mk_comb (` --: `,r) else r) with
        Failure _ -> failwith ("dest_int "^(string_of_num a));;

add_test("mk_int",
   (mk_int (num (-1443)) = `--: (&:1443)`) &&
   (mk_int (num 37) = `(&:37)`));;

(* ------------------------------------------------------------------ *)

let (split_ratio:Num.num -> Num.num*Num.num) = numdom;;

add_test("split_ratio",
   let (a,b) = split_ratio ((num 4)//(num 20)) in
   (a =/ (num 1)) && (b =/ (num 5)));;

(* ------------------------------------------------------------------ *)

(* break nonzero int r into a*(C**b) with a prime to C . *)
let (factor_C:int -> Num.num -> Num.num*Num.num) =
  function c ->
  let intC = (num c) in
  let rec divC (a,b) =
    if ((num 0) =/ mod_num a intC) then (divC (a//intC,b+/(num 1)))
      else (a,b) in
  function r->
  if ((Num.is_integer_num r)&& not((Num.sign_num r) = 0)) then
    divC (r,(num 0)) else failwith "factor_C";;

add_test("factor_C",
   (factor_C 2 (num (4096+32)) = (num 129,num 5)) &&
   (factor_C 10 (num (5000)) = (num 5,num 3)) &&
   (cannot (factor_C 2) ((num 50)//(num 3))));;

(*--------------------------------------------------------------------*)

let (dest_float:term -> Num.num) =
  fun f ->
    let (a,b) = dest_binop `float` f in
    (dest_int a)*/ ((num 2) **/ (dest_int b));;

add_test("dest_float",
   dest_float `float (&:3) (&:17)` = (num 393216));;

add_test("dest_float2", (* must express as numeral first *)
   cannot dest_float `float ((&:3)+:(&:1)) (&:17)`);;

(* ------------------------------------------------------------------ *)
(* creates float of the form `float a b` with a odd *)
let (mk_float:Num.num -> term) =
  function r ->
    let (a,b) = split_ratio r in
    let (a',exp_a) = if (a=/(num 0)) then ((num 0),(num 0)) else factor_C 2 a in
    let (b',exp_b) = factor_C 2 b in
    let c = a'//b' in
    if (Num.is_integer_num c) then
          mk_binop `float` (mk_int c) (mk_int (exp_a -/ exp_b))
          else failwith "mk_float";;

add_test("mk_float",
   mk_float (num (4096+32)) = `float (&:129) (&:5)` &&
   (mk_float (num 0) = `float (&:0) (&:0)`));;

add_test("mk_float2",  (* throws exception exactly when denom != 2^k *)
   let rtest = fun t -> (t =/ dest_float (mk_float t)) in
   rtest ((num 3)//(num 1024)) &&
  (cannot rtest ((num 1)//(num 3))));;

add_test("mk_float dest_float",  (* constructs canonical form of float *)
  mk_float (dest_float `float (&:4) (&:3)`) = `float (&:1) (&:5)`);;

(* ------------------------------------------------------------------ *)
(* creates decimal of the form `DECIMAL a b` with a prime to 10 *)
let (mk_pos_decimal:Num.num -> term) =
  function r ->
    let _ = assert (r >=/ (num 0)) in
    let (a,b) = split_ratio r in
    if (a=/(num 0)) then `#0` else
    let (a1,exp_a5) = factor_C 5 a in
    let (a2,exp_a2) = factor_C 2 a1 in
    let (b1,exp_b5) = factor_C 5 b in
    let (b2,exp_b2) = factor_C 2 b1 in
    let _ = assert(b2 =/ (num 1)) in
    let c = end_itlist Num.max_num [exp_b5-/exp_a5;exp_b2-/exp_a2;(num 0)] in
    let a' = a2*/((num 2)**/ (c +/ exp_a2 -/ exp_b2))*/
             ((num 5)**/(c +/ exp_a5 -/ exp_b5)) in
    let b' = (num 10) **/ c in
    mk_binop `DECIMAL` (mk_numeral a') (mk_numeral b');;

add_test("mk_pos_decimal",
   mk_pos_decimal (num (5000)) = `#5000` &&
   (mk_pos_decimal ((num 30)//(num 40)) = `#0.75`) &&
   (mk_pos_decimal (num 0) = `#0`) &&
   (mk_pos_decimal ((num 15)//(num 25)) = `#0.6`) &&
   (mk_pos_decimal ((num 25)//(num 4)) = `#6.25`) &&
   (mk_pos_decimal ((num 2)//(num 25)) = `#0.08`));;

let (mk_decimal:Num.num->term) =
  function r ->
  let a = Num.sign_num r in
  let b = mk_pos_decimal (Num.abs_num r) in
  if (a < 0) then (mk_comb (`--.`, b)) else b;;

add_test("mk_decimal",
  (mk_decimal (num 3) = `#3`) &&
  (mk_decimal (num (-3)) = `--. (#3)`));;



(*--------------------------------------------------------------------*)

let (dest_decimal:term -> Num.num) =
  fun f ->
    let (a,b) = dest_binop `DECIMAL` f in
    let a1 = dest_numeral a in
    let b1 = dest_numeral b in
        a1//b1;;

add_test("dest_decimal",
   dest_decimal `#3.4` =/ ((num 34)//(num 10)));;
add_test("dest_decimal2",
   cannot dest_decimal `--. (#3.4)`);;





(*--------------------------------------------------------------------*)
(*   Properties of integer powers of 2.                               *)
(* ------------------------------------------------------------------ *)


let TWOPOW_POS = Miz3_inline.prove(`!n. (twopow (int_of_num n) = (&2) pow n)`,
        ("@binding:Jordan/float.ml:197:4:TWOPOW_POS:0", {miz|!(n:num).
    (twopow:int->real) ((int_of_num:num->int)(n:num)) =
    (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num) [1]
proof
  !(n:num).
      (if ?(n':num).
              (int_of_num:num->int)(n:num) =
              (int_of_num:num->int)(n':num)
       then (real_pow:real->num->real) ((real_of_num:num->real)2)
            ((nabs:int->num) ((int_of_num:num->int)(n:num)))
       else (real_inv:real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            ((nabs:int->num) ((int_of_num:num->int)(n:num))))) =
      (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num) [2]
  proof
    let n be num;
    (?(n':num).
         (int_of_num:num->int)(n:num) = (int_of_num:num->int)(n':num))
    ==> (real_pow:real->num->real) ((real_of_num:num->real)2)
        ((nabs:int->num) ((int_of_num:num->int)(n:num))) =
        (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num) [3]
    proof
      assume ?(n':num).
                 (int_of_num:num->int)(n:num) =
                 (int_of_num:num->int)(n':num) [4];
      (nabs:int->num) ((int_of_num:num->int)(n:num)) = (n:num) [5]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [NABS_POS]),4;
    qed by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),4,5;
    ~(?(n':num).
          (int_of_num:num->int)(n:num) = (int_of_num:num->int)(n':num))
    ==> (real_inv:real->real)
        ((real_pow:real->num->real) ((real_of_num:num->real)2)
        ((nabs:int->num) ((int_of_num:num->int)(n:num)))) =
        (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num) [6]
    proof
      assume ~(?(n':num).
                   (int_of_num:num->int)(n:num) =
                   (int_of_num:num->int)(n':num)) [7];
      ?(n':num).
          (int_of_num:num->int)(n:num) = (int_of_num:num->int)(n':num) [8]
        from MESON_TAC [];
      ~(?(n':num).
            (int_of_num:num->int)(n:num) =
            (int_of_num:num->int)(n':num))
      ==> (real_inv:real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num)) =
          (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num) [9]
        by MIZ3_HOL_BRANCHES [] 1 (TAUT_TAC (parse_term " ( A    ) ==> (~ A ==> B)")),8;
      (real_inv:real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)) =
      (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (UNDISCH_EL_TAC 0),7,9;
      (real_inv:real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2)
      ((nabs:int->num) ((int_of_num:num->int)(n:num)))) =
      (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num) [11]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NABS_POS]),7,10;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),7,11;
  qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [twopow]),2;
|miz}));;

let TWOPOW_NEG = Miz3_inline.prove(`!n. (twopow (--(int_of_num n)) = inv((&2) pow n))`,
        ("@binding:Jordan/float.ml:207:4:TWOPOW_NEG:0", {miz|!(n:num).
    (twopow:int->real)
    ((int_neg:int->int) ((int_of_num:num->int)(n:num))) =
    (real_inv:real->real)
    ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)) [1]
proof
  let n be num;
  (?(n':num).
       (int_neg:int->int) ((int_of_num:num->int)(n:num)) =
       (int_of_num:num->int)(n':num))
  ==> (real_pow:real->num->real) ((real_of_num:num->real)2)
      ((nabs:int->num)
      ((int_neg:int->int) ((int_of_num:num->int)(n:num)))) =
      (real_inv:real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)) [2]
  proof
    assume ?(n':num).
               (int_neg:int->int) ((int_of_num:num->int)(n:num)) =
               (int_of_num:num->int)(n':num) [3];
    !(n':num).
        (int_neg:int->int) ((int_of_num:num->int)(n:num)) =
        (int_of_num:num->int)(n':num)
        ==> (real_pow:real->num->real) ((real_of_num:num->real)2)
            ((nabs:int->num)
            ((int_neg:int->int) ((int_of_num:num->int)(n:num)))) =
            (real_inv:real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)2)
            (n:num)) [4]
    proof
      let n' be num;
      assume (int_neg:int->int) ((int_of_num:num->int)(n:num)) =
             (int_of_num:num->int)(n':num) [5];
      (n:num) = 0 /\ (n':num) = 0
      ==> (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num) =
          (real_inv:real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num)) [6]
      proof
        assume (n:num) = 0 /\ (n':num) = 0 [7];
      qed
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [real_pow; REAL_INV_1]),7;
      (real_add:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)(n':num)) =
      (real_of_num:num->real)0
      ==> (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num) =
          (real_inv:real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num)) [8]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_OF_NUM_ADD; REAL_OF_NUM_EQ; ADD_EQ_0]),6;
      (real_neg:real->real) ((real_of_num:num->real)(n:num)) =
      (real_of_num:num->real)(n':num)
      ==> (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num) =
          (real_inv:real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num)) [9] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [prove
     ((parse_term
         "! u y.((--(real_of_num u) = (real_of_num y))=\n                ((real_of_num u) +(real_of_num y) = (&0)))"),
       REAL_ARITH_TAC)]),8;
      (int_neg:int->int) ((int_of_num:num->int)(n:num)) =
      (int_of_num:num->int)(n':num)
      ==> (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num) =
          (real_inv:real->real)
          ((real_pow:real->num->real) ((real_of_num:num->real)2)
          (n:num)) [10]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [int_eq; int_neg_th; INT_NUM_REAL]),9;
      (real_pow:real->num->real) ((real_of_num:num->real)2) (n:num) =
      (real_inv:real->real)
      ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)) [11]
        by MIZ3_HOL_BRANCHES [""] 1 (UNDISCH_EL_TAC 0),5,10;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NABS_NEG]),5,11;
  qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM CHOOSE_TAC),3,4;
  (if ?(n':num).
          (int_neg:int->int) ((int_of_num:num->int)(n:num)) =
          (int_of_num:num->int)(n':num)
   then (real_pow:real->num->real) ((real_of_num:num->real)2)
        ((nabs:int->num)
        ((int_neg:int->int) ((int_of_num:num->int)(n:num))))
   else (real_inv:real->real)
        ((real_pow:real->num->real) ((real_of_num:num->real)2)
        ((nabs:int->num)
        ((int_neg:int->int) ((int_of_num:num->int)(n:num)))))) =
  (real_inv:real->real)
  ((real_pow:real->num->real) ((real_of_num:num->real)2) (n:num)) [12]
    by MIZ3_HOL_BRANCHES [] 1 (thenl_ COND_CASES_TAC [ALL_TAC; REWRITE_TAC [NABS_NEG]]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [twopow]),12;
|miz}));;


let TWOPOW_INV = Miz3_inline.prove(`!a. (twopow (--: a) = (inv (twopow a)))`,
  ("@binding:Jordan/float.ml:222:4:TWOPOW_INV:0", {miz|!(a:int).
    (twopow:int->real) ((int_neg:int->int) (a:int)) =
    (real_inv:real->real) ((twopow:int->real) (a:int)) [1]
proof
  let a be int;
  (?(n:num).
       (a:int) = (int_of_num:num->int)(n:num) \/
       (a:int) = (int_neg:int->int) ((int_of_num:num->int)(n:num)))
  ==> (twopow:int->real) ((int_neg:int->int) (a:int)) =
      (real_inv:real->real) ((twopow:int->real) (a:int)) [2]
  proof
    assume ?(n:num).
               (a:int) = (int_of_num:num->int)(n:num) \/
               (a:int) =
               (int_neg:int->int) ((int_of_num:num->int)(n:num)) [3];
    !(n:num).
        (a:int) = (int_of_num:num->int)(n:num) \/
        (a:int) = (int_neg:int->int) ((int_of_num:num->int)(n:num))
        ==> (twopow:int->real) ((int_neg:int->int) (a:int)) =
            (real_inv:real->real) ((twopow:int->real) (a:int)) [4]
    proof
      let n be num;
      assume (a:int) = (int_of_num:num->int)(n:num) \/
             (a:int) =
             (int_neg:int->int) ((int_of_num:num->int)(n:num)) [5];
      (a:int) = (int_of_num:num->int)(n:num)
      ==> (twopow:int->real) ((int_neg:int->int) (a:int)) =
          (real_inv:real->real) ((twopow:int->real) (a:int)) [6]
      proof
        assume (a:int) = (int_of_num:num->int)(n:num) [7];
      qed
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [TWOPOW_POS; TWOPOW_NEG; REAL_INV_INV; INT_NEG_NEG]),7;
      (a:int) = (int_neg:int->int) ((int_of_num:num->int)(n:num))
      ==> (twopow:int->real) ((int_neg:int->int) (a:int)) =
          (real_inv:real->real) ((twopow:int->real) (a:int)) [8]
      proof
        assume (a:int) =
               (int_neg:int->int) ((int_of_num:num->int)(n:num)) [9];
      qed
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [TWOPOW_POS; TWOPOW_NEG; REAL_INV_INV; INT_NEG_NEG]),9;
    qed by MIZ3_HOL_BRANCHES [""] 2 (POP_ASSUM DISJ_CASES_TAC),5,6,8;
  qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM CHOOSE_TAC),3,4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (ASSUME_TAC (SPEC (parse_term "a:int") INT_REP2)),2;
|miz}));;

let INT_REP3 = Miz3_inline.prove(`!a .(?n.( (a = &: n) \/ (a = --: (&: (n+1)))))`,
("@binding:Jordan/float.ml:229:4:INT_REP3:0", {miz|!(a:int).
    ?(n:num).
        (a:int) = (int_of_num:num->int)(n:num) \/
        (a:int) =
        (int_neg:int->int) ((int_of_num:num->int)((n:num) + 1)) [1]
proof
  let a be int;
  (?(n:num).
       (a:int) = (int_of_num:num->int)(n:num) \/
       (a:int) = (int_neg:int->int) ((int_of_num:num->int)(n:num)))
  ==> (?(n:num).
           (a:int) = (int_of_num:num->int)(n:num) \/
           (a:int) =
           (int_neg:int->int) ((int_of_num:num->int)((n:num) + 1))) [2]
  proof
    assume ?(n:num).
               (a:int) = (int_of_num:num->int)(n:num) \/
               (a:int) =
               (int_neg:int->int) ((int_of_num:num->int)(n:num)) [3];
    !(n:num).
        (a:int) = (int_of_num:num->int)(n:num) \/
        (a:int) = (int_neg:int->int) ((int_of_num:num->int)(n:num))
        ==> (?(n:num).
                 (a:int) = (int_of_num:num->int)(n:num) \/
                 (a:int) =
                 (int_neg:int->int)
                 ((int_of_num:num->int)((n:num) + 1))) [4]
    proof
      let n be num;
      assume (a:int) = (int_of_num:num->int)(n:num) \/
             (a:int) =
             (int_neg:int->int) ((int_of_num:num->int)(n:num)) [5];
      (a:int) = (int_of_num:num->int)0
      ==> (?(n:num).
               (a:int) = (int_of_num:num->int)(n:num) \/
               (a:int) =
               (int_neg:int->int) ((int_of_num:num->int)((n:num) + 1))) [6]
      proof
        assume (a:int) = (int_of_num:num->int)0 [7];
        (a:int) = (int_of_num:num->int)0 \/
        (a:int) = (int_neg:int->int) ((int_of_num:num->int)(0 + 1)) [8]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),5,7;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "0")),5,7,8;
      ~((a:int) = (int_of_num:num->int)0)
      ==> (?(n:num).
               (a:int) = (int_of_num:num->int)(n:num) \/
               (a:int) =
               (int_neg:int->int) ((int_of_num:num->int)((n:num) + 1))) [9]
      proof
        assume ~((a:int) = (int_of_num:num->int)0) [10];
        (a:int) = (int_of_num:num->int)(n:num)
        ==> ~((a:int) = (int_of_num:num->int)0)
        ==> (?(n:num).
                 (a:int) = (int_of_num:num->int)(n:num) \/
                 (a:int) =
                 (int_neg:int->int)
                 ((int_of_num:num->int)((n:num) + 1))) [11]
        proof
          assume (a:int) = (int_of_num:num->int)(n:num) [12];
          ~((a:int) = (int_of_num:num->int)0)
          ==> (?(n:num).
                   (a:int) = (int_of_num:num->int)(n:num) \/
                   (a:int) =
                   (int_neg:int->int)
                   ((int_of_num:num->int)((n:num) + 1))) [13]
          proof
            assume ~((a:int) = (int_of_num:num->int)0) [14];
          qed by MIZ3_HOL_CONTEXT [""; ""] (ASM MESON_TAC []),12,14;
        qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),12,13;
        (a:int) = (int_neg:int->int) ((int_of_num:num->int)(n:num))
        ==> ~((a:int) = (int_of_num:num->int)0)
        ==> (?(n:num).
                 (a:int) = (int_of_num:num->int)(n:num) \/
                 (a:int) =
                 (int_neg:int->int)
                 ((int_of_num:num->int)((n:num) + 1))) [15]
        proof
          assume (a:int) =
                 (int_neg:int->int) ((int_of_num:num->int)(n:num)) [16];
          ~((a:int) = (int_of_num:num->int)0)
          ==> (?(n:num).
                   (a:int) = (int_of_num:num->int)(n:num) \/
                   (a:int) =
                   (int_neg:int->int)
                   ((int_of_num:num->int)((n:num) + 1))) [17]
          proof
            assume ~((a:int) = (int_of_num:num->int)0) [18];
            ~((n:num) = 0) ==> (n:num) = (PRE:num->num) (n:num) + 1 [19]
              by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),16;
            ~((a:int) = (int_of_num:num->int)0)
            ==> (int_of_num:num->int)(n:num) =
                (int_of_num:num->int)((PRE:num->num) (n:num) + 1) [20]
              by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [INT_NEG_EQ_0; INT_OF_NUM_EQ]),16,19;
            (int_of_num:num->int)(n:num) =
            (int_of_num:num->int)((PRE:num->num) (n:num) + 1) [21]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (check ((o) is_neg concl)))),16,18,20;
            (a:int) =
            (int_neg:int->int)
            ((int_of_num:num->int)((PRE:num->num) (n:num) + 1)) [22]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [INT_EQ_NEG2]),16,18,21;
            (a:int) = (int_of_num:num->int)((PRE:num->num) (n:num)) \/
            (a:int) =
            (int_neg:int->int)
            ((int_of_num:num->int)((PRE:num->num) (n:num) + 1)) [23]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (DISJ2_TAC),16,18,22;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "PRE n")),16,18,23;
        qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),16,17;
        ~((a:int) = (int_of_num:num->int)0)
        ==> (?(n:num).
                 (a:int) = (int_of_num:num->int)(n:num) \/
                 (a:int) =
                 (int_neg:int->int)
                 ((int_of_num:num->int)((n:num) + 1))) [24]
          by MIZ3_HOL_BRANCHES [""] 2 (POP_ASSUM DISJ_CASES_TAC),5,11,15;
        ?(n:num).
            (a:int) = (int_of_num:num->int)(n:num) \/
            (a:int) =
            (int_neg:int->int) ((int_of_num:num->int)((n:num) + 1)) [25]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_EL_TAC 0),5,10,24;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ALL_TAC),5,10,25;
    qed by MIZ3_HOL_BRANCHES [""] 2 (DISJ_CASES_TAC
  (prove
     ((parse_term "((a:int) = (&: 0)) \\/ ~((a:int) =(&: 0))"),
       (MESON_TAC [])))),5,6,9;
  qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM CHOOSE_TAC),3,4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (ASSUME_TAC (SPEC (parse_term "a:int") INT_REP2)),2;
|miz}));;

let REAL_EQ_INV = Miz3_inline.prove(`!x y. ((x:real = y) <=> (inv(x) = inv (y)))`,
("@binding:Jordan/float.ml:248:4:REAL_EQ_INV:0", {miz|forall x y. x = y <=> inv x = inv y
proof
  let x y be real;
  now [forward]
    assume x = y [hyp];
    thus inv x = inv y by ASM_REWRITE_TAC [], hyp;
  end;
  now [backward]
    assume inv x = inv y [hyp2];
    thus x = y by (ONCE_REWRITE_TAC [GSYM REAL_INV_INV] THEN ASM_REWRITE_TAC []), hyp2;
  end;
qed by EQ_TAC, forward, backward;
|miz}));;

let TWOPOW_ADD_1 =
  Miz3_inline.prove(`!a. (twopow (a +: (&:1)) = twopow (a) *. (twopow (&:1)))`,
("@binding:Jordan/float.ml:256:4:TWOPOW_ADD_1:0", {miz|forall a. twopow (a +: &:1) = twopow a * twopow (&:1) by EVERY
  [GEN_TAC;
  CHOOSE_TAC (SPEC (parse_term "a:int") INT_REP3);
  thenl_ (POP_ASSUM DISJ_CASES_TAC)
    [ASM_REWRITE_TAC [TWOPOW_POS; INT_OF_NUM_ADD; REAL_POW_ADD];
    EVERY
      [ASM_REWRITE_TAC
         [GSYM INT_OF_NUM_ADD;
         INT_NEG_ADD;
         GSYM INT_ADD_ASSOC;
         INT_ADD_LINV;
         INT_ADD_RID];
      REWRITE_TAC [GSYM INT_NEG_ADD; INT_OF_NUM_ADD; TWOPOW_NEG; TWOPOW_POS];
      ONCE_REWRITE_TAC [SPEC (parse_term "(&. 2) pow 1") (GSYM REAL_INV_INV)];
      REWRITE_TAC
        [GSYM REAL_INV_MUL;
        GSYM REAL_EQ_INV;
        REAL_POW_ADD;
        GSYM REAL_MUL_ASSOC;
        REAL_POW_1];
      REWRITE_TAC
        [MATCH_MP REAL_MUL_RINV
           (REAL_ARITH (parse_term "~((&. 2) = (&. 0))"));
        REAL_MUL_RID]]]];
|miz}));;

let REAL_INV2 = Miz3_inline.prove(
  `(inv(&. 2)*(&. 2) = (&.1)) /\ ((&. 2)*inv(&. 2) = (&.1))`,
  ("@binding:Jordan/float.ml:274:4:REAL_INV2:0", {miz|inv (&2) * &2 = &1 /\ &2 * inv (&2) = &1
proof
  ~(&2 = &0) [first] by REAL_ARITH_TAC;
  ~(&2 = &0) ==> inv (&2) * &2 = &1 /\ &2 * inv (&2) = &1 [second] by SIMP_TAC [REAL_MUL_RINV; REAL_MUL_LINV];
qed by SUBGOAL_TAC (parse_term "~((&.2) = (&.0))"), first, second;
|miz}));;

let TWOPOW_0 = Miz3_inline.prove(`twopow (&: 0) = (&. 1)`,
 ("@binding:Jordan/float.ml:281:4:TWOPOW_0:0", {miz|twopow (&:0) = &1 by REWRITE_TAC [TWOPOW_POS; real_pow];
|miz}));;

let TWOPOW_SUB_NUM = Miz3_inline.prove(`!m n.( twopow((&:m) - (&: n)) = twopow((&:m))*. twopow(--: (&:n)))`,
("@binding:Jordan/float.ml:284:4:TWOPOW_SUB_NUM:0", {miz|!(m:num) (n:num).
    (twopow:int->real)
    ((int_sub:int->int->int) ((int_of_num:num->int)(m:num))
    ((int_of_num:num->int)(n:num))) =
    (real_mul:real->real->real)
    ((twopow:int->real) ((int_of_num:num->int)(m:num)))
    ((twopow:int->real)
    ((int_neg:int->int) ((int_of_num:num->int)(n:num)))) [1]
proof
  !(n:num).
      (twopow:int->real)
      ((int_sub:int->int->int) ((int_of_num:num->int)0)
      ((int_of_num:num->int)(n:num))) =
      (real_mul:real->real->real)
      ((twopow:int->real) ((int_of_num:num->int)0))
      ((twopow:int->real)
      ((int_neg:int->int) ((int_of_num:num->int)(n:num)))) [2]
    by REWRITE_TAC [INT_SUB_LZERO; REAL_MUL_LID; TWOPOW_0];
  !(m:num).
      (!(n:num).
           (twopow:int->real)
           ((int_sub:int->int->int) ((int_of_num:num->int)(m:num))
           ((int_of_num:num->int)(n:num))) =
           (real_mul:real->real->real)
           ((twopow:int->real) ((int_of_num:num->int)(m:num)))
           ((twopow:int->real)
           ((int_neg:int->int) ((int_of_num:num->int)(n:num)))))
      ==> (!(n:num).
               (twopow:int->real)
               ((int_sub:int->int->int)
                ((int_of_num:num->int)((SUC:num->num) (m:num)))
               ((int_of_num:num->int)(n:num))) =
               (real_mul:real->real->real)
               ((twopow:int->real)
               ((int_of_num:num->int)((SUC:num->num) (m:num))))
               ((twopow:int->real)
               ((int_neg:int->int) ((int_of_num:num->int)(n:num))))) [3]
  proof
    let m be num;
    assume !(n:num).
               (twopow:int->real)
               ((int_sub:int->int->int) ((int_of_num:num->int)(m:num))
               ((int_of_num:num->int)(n:num))) =
               (real_mul:real->real->real)
               ((twopow:int->real) ((int_of_num:num->int)(m:num)))
               ((twopow:int->real)
               ((int_neg:int->int) ((int_of_num:num->int)(n:num)))) [4];
    !(n:num).
        (twopow:int->real)
        ((int_sub:int->int->int)
         ((int_of_num:num->int)((SUC:num->num) (m:num)))
        ((int_of_num:num->int)(n:num))) =
        (real_mul:real->real->real)
        ((twopow:int->real)
        ((int_of_num:num->int)((SUC:num->num) (m:num))))
        ((twopow:int->real)
        ((int_neg:int->int) ((int_of_num:num->int)(n:num))))
        ==> (twopow:int->real)
            ((int_sub:int->int->int)
             ((int_add:int->int->int) ((int_of_num:num->int)(m:num))
             ((int_of_num:num->int)1))
            ((int_add:int->int->int) ((int_of_num:num->int)(n:num))
            ((int_of_num:num->int)1))) =
            (real_mul:real->real->real)
            ((twopow:int->real)
            ((int_add:int->int->int) ((int_of_num:num->int)(m:num))
            ((int_of_num:num->int)1)))
            ((twopow:int->real)
            ((int_neg:int->int)
            ((int_add:int->int->int) ((int_of_num:num->int)(n:num))
            ((int_of_num:num->int)1)))) [5]
    proof
      let n be num;
      assume (twopow:int->real)
             ((int_sub:int->int->int)
              ((int_of_num:num->int)((SUC:num->num) (m:num)))
             ((int_of_num:num->int)(n:num))) =
             (real_mul:real->real->real)
             ((twopow:int->real)
             ((int_of_num:num->int)((SUC:num->num) (m:num))))
             ((twopow:int->real)
             ((int_neg:int->int) ((int_of_num:num->int)(n:num)))) [6];
      !(a:real).
          (twopow:int->real) ((int_of_num:num->int)(m:num)) = (a:real)
          ==> (twopow:int->real)
              ((int_sub:int->int->int)
               ((int_of_num:num->int)((SUC:num->num) (m:num)))
              ((int_of_num:num->int)(n:num))) =
              (real_mul:real->real->real)
              ((twopow:int->real)
              ((int_of_num:num->int)((SUC:num->num) (m:num))))
              ((twopow:int->real)
              ((int_neg:int->int) ((int_of_num:num->int)(n:num))))
          ==> (!(n:num).
                   (twopow:int->real)
                   ((int_sub:int->int->int)
                    ((int_of_num:num->int)(m:num))
                   ((int_of_num:num->int)(n:num))) =
                   (real_mul:real->real->real) (a:real)
                   ((twopow:int->real)
                   ((int_neg:int->int) ((int_of_num:num->int)(n:num)))))
          ==> (real_mul:real->real->real) (a:real)
              ((real_inv:real->real)
              ((twopow:int->real) ((int_of_num:num->int)(n:num)))) =
              (real_mul:real->real->real)
              ((real_mul:real->real->real) (a:real)
              ((twopow:int->real) ((int_of_num:num->int)1)))
              ((real_mul:real->real->real)
               ((real_inv:real->real)
               ((twopow:int->real) ((int_of_num:num->int)(n:num))))
              ((real_inv:real->real)
              ((twopow:int->real) ((int_of_num:num->int)1)))) [7]
      proof
        let a be real;
        assume (twopow:int->real) ((int_of_num:num->int)(m:num)) =
               (a:real) [8];
        assume (twopow:int->real)
               ((int_sub:int->int->int)
                ((int_of_num:num->int)((SUC:num->num) (m:num)))
               ((int_of_num:num->int)(n:num))) =
               (real_mul:real->real->real)
               ((twopow:int->real)
               ((int_of_num:num->int)((SUC:num->num) (m:num))))
               ((twopow:int->real)
               ((int_neg:int->int) ((int_of_num:num->int)(n:num)))) [9];
        assume !(n:num).
                   (twopow:int->real)
                   ((int_sub:int->int->int)
                    ((int_of_num:num->int)(m:num))
                   ((int_of_num:num->int)(n:num))) =
                   (real_mul:real->real->real) (a:real)
                   ((twopow:int->real)
                   ((int_neg:int->int) ((int_of_num:num->int)(n:num)))) [10];
        !(b:real).
            (real_inv:real->real)
            ((twopow:int->real) ((int_of_num:num->int)(n:num))) =
            (b:real)
            ==> (real_mul:real->real->real) (a:real) (b:real) =
                (real_mul:real->real->real)
                ((real_mul:real->real->real) (a:real)
                ((twopow:int->real) ((int_of_num:num->int)1)))
                ((real_mul:real->real->real) (b:real)
                ((real_inv:real->real)
                ((twopow:int->real) ((int_of_num:num->int)1)))) [11]
        proof
          let b be real;
          assume (real_inv:real->real)
                 ((twopow:int->real) ((int_of_num:num->int)(n:num))) =
                 (b:real) [12];
          (real_mul:real->real->real) (a:real) (b:real) =
          (real_mul:real->real->real) (a:real)
          ((real_mul:real->real->real) (b:real)
          ((real_mul:real->real->real)
           ((real_inv:real->real) ((real_of_num:num->real)2))
          ((real_of_num:num->real)2))) [13]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [REAL_INV2; REAL_MUL_RID]),10,9,8,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC
  [TWOPOW_POS;
  REAL_POW_1;
  GSYM REAL_MUL_ASSOC;
  prove ((parse_term "!(x:real). ((&.2)*x = x*(&.2))"), REAL_ARITH_TAC)]),10,9,8,12,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ABBREV_TAC (parse_term "b:real = inv(twopow (&: n))")),10,9,8,11;
      (real_mul:real->real->real)
      ((twopow:int->real) ((int_of_num:num->int)(m:num)))
      ((real_inv:real->real)
      ((twopow:int->real) ((int_of_num:num->int)(n:num)))) =
      (real_mul:real->real->real)
      ((real_mul:real->real->real)
       ((twopow:int->real) ((int_of_num:num->int)(m:num)))
      ((twopow:int->real) ((int_of_num:num->int)1)))
      ((real_mul:real->real->real)
       ((real_inv:real->real)
       ((twopow:int->real) ((int_of_num:num->int)(n:num))))
      ((real_inv:real->real)
      ((twopow:int->real) ((int_of_num:num->int)1)))) [14]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ABBREV_TAC (parse_term "a:real = twopow (&: m)")),4,6,7;
      (real_mul:real->real->real)
      ((twopow:int->real) ((int_of_num:num->int)(m:num)))
      ((real_inv:real->real)
      ((twopow:int->real) ((int_of_num:num->int)(n:num)))) =
      (real_mul:real->real->real)
      ((real_mul:real->real->real)
       ((twopow:int->real) ((int_of_num:num->int)(m:num)))
      ((twopow:int->real) ((int_of_num:num->int)1)))
      ((real_inv:real->real)
      ((real_mul:real->real->real)
       ((twopow:int->real) ((int_of_num:num->int)(n:num)))
      ((twopow:int->real) ((int_of_num:num->int)1)))) [15]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_INV_MUL]),4,6,14;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC
  [TWOPOW_ADD_1;
  TWOPOW_INV;
  prove
    ((parse_term "((&:m)+(&:1)) -: ((&:n) +: (&:1)) = ((&:m)-: (&:n))"),
      INT_ARITH_TAC)]),4,6,15;
    !(n:num).
        (twopow:int->real)
        ((int_sub:int->int->int)
         ((int_of_num:num->int)((SUC:num->num) (m:num)))
        ((int_of_num:num->int)(n:num))) =
        (real_mul:real->real->real)
        ((twopow:int->real)
        ((int_of_num:num->int)((SUC:num->num) (m:num))))
        ((twopow:int->real)
        ((int_neg:int->int) ((int_of_num:num->int)(n:num)))) [16] by MIZ3_HOL_BRANCHES [""] 1 (then_ INDUCT_TAC
  (ASM_REWRITE_TAC
     [INT_SUB_RZERO;
     TWOPOW_0;
     REAL_MUL_RID;
     INT_NEG_0;
     ADD1;
     GSYM INT_OF_NUM_ADD])),4,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),4,16;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let TWOPOW_ADD_NUM = Miz3_inline.prove(
  `!m n. (twopow ((&:m) + (&:n)) = twopow((&:m))*. twopow((&:n)))`,
("@binding:Jordan/float.ml:296:4:TWOPOW_ADD_NUM:0", {miz|forall m n. twopow (&:m +: &:n) = twopow (&:m) * twopow (&:n) by REWRITE_TAC [TWOPOW_POS; REAL_POW_ADD; INT_OF_NUM_ADD];
|miz}));;

let TWOPOW_ADD_INT = Miz3_inline.prove(
  `!a b. (twopow (a +: b) = twopow(a) *. (twopow(b)))`,
 ("@binding:Jordan/float.ml:300:4:TWOPOW_ADD_INT:0", {miz|!(a:int) (b:int).
    (twopow:int->real) ((int_add:int->int->int) (a:int) (b:int)) =
    (real_mul:real->real->real) ((twopow:int->real) (a:int))
    ((twopow:int->real) (b:int)) [1]
proof
  let a b be int;
  (?(n:num) (m:num).
       (a:int) =
       (int_sub:int->int->int) ((int_of_num:num->int)(n:num))
       ((int_of_num:num->int)(m:num)))
  ==> (twopow:int->real) ((int_add:int->int->int) (a:int) (b:int)) =
      (real_mul:real->real->real) ((twopow:int->real) (a:int))
      ((twopow:int->real) (b:int)) [2]
  proof
    assume ?(n:num) (m:num).
               (a:int) =
               (int_sub:int->int->int) ((int_of_num:num->int)(n:num))
               ((int_of_num:num->int)(m:num)) [3];
    !(n:num).
        (?(m:num).
             (a:int) =
             (int_sub:int->int->int) ((int_of_num:num->int)(n:num))
             ((int_of_num:num->int)(m:num)))
        ==> (twopow:int->real)
            ((int_add:int->int->int) (a:int) (b:int)) =
            (real_mul:real->real->real) ((twopow:int->real) (a:int))
            ((twopow:int->real) (b:int)) [4]
    proof
      let n be num;
      assume ?(m:num).
                 (a:int) =
                 (int_sub:int->int->int) ((int_of_num:num->int)(n:num))
                 ((int_of_num:num->int)(m:num)) [5];
      !(m:num).
          (a:int) =
          (int_sub:int->int->int) ((int_of_num:num->int)(n:num))
          ((int_of_num:num->int)(m:num))
          ==> (twopow:int->real)
              ((int_add:int->int->int) (a:int) (b:int)) =
              (real_mul:real->real->real) ((twopow:int->real) (a:int))
              ((twopow:int->real) (b:int)) [6]
      proof
        let m be num;
        assume (a:int) =
               (int_sub:int->int->int) ((int_of_num:num->int)(n:num))
               ((int_of_num:num->int)(m:num)) [7];
        (?(n:num) (m:num).
             (b:int) =
             (int_sub:int->int->int) ((int_of_num:num->int)(n:num))
             ((int_of_num:num->int)(m:num)))
        ==> (twopow:int->real)
            ((int_add:int->int->int) (a:int) (b:int)) =
            (real_mul:real->real->real) ((twopow:int->real) (a:int))
            ((twopow:int->real) (b:int)) [8]
        proof
          assume ?(n:num) (m:num).
                     (b:int) =
                     (int_sub:int->int->int)
                     ((int_of_num:num->int)(n:num))
                     ((int_of_num:num->int)(m:num)) [9];
          !(n':num) (m':num).
              (b:int) =
              (int_sub:int->int->int) ((int_of_num:num->int)(n':num))
              ((int_of_num:num->int)(m':num))
              ==> (twopow:int->real)
                  ((int_add:int->int->int) (a:int) (b:int)) =
                  (real_mul:real->real->real)
                  ((twopow:int->real) (a:int))
                  ((twopow:int->real) (b:int)) [10]
          proof
            let n' m' be num;
            assume (b:int) =
                   (int_sub:int->int->int)
                   ((int_of_num:num->int)(n':num))
                   ((int_of_num:num->int)(m':num)) [11];
            (int_add:int->int->int)
            ((int_sub:int->int->int) ((int_of_num:num->int)(n:num))
            ((int_of_num:num->int)(m:num)))
            ((int_sub:int->int->int) ((int_of_num:num->int)(n':num))
            ((int_of_num:num->int)(m':num))) =
            (int_sub:int->int->int)
            ((int_add:int->int->int) ((int_of_num:num->int)(n:num))
            ((int_of_num:num->int)(n':num)))
            ((int_add:int->int->int) ((int_of_num:num->int)(m:num))
            ((int_of_num:num->int)(m':num))) [12]
              by MIZ3_HOL_CONTEXT [""; ""] (INT_ARITH_TAC),7,11;
            (int_add:int->int->int)
            ((int_sub:int->int->int) ((int_of_num:num->int)(n:num))
            ((int_of_num:num->int)(m:num)))
            ((int_sub:int->int->int) ((int_of_num:num->int)(n':num))
            ((int_of_num:num->int)(m':num))) =
            (int_sub:int->int->int)
            ((int_of_num:num->int)((n:num) + (n':num)))
            ((int_of_num:num->int)((m:num) + (m':num))) [13]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM INT_OF_NUM_ADD]),7,11,12;
            (int_add:int->int->int)
            ((int_sub:int->int->int) ((int_of_num:num->int)(n:num))
            ((int_of_num:num->int)(m:num)))
            ((int_sub:int->int->int) ((int_of_num:num->int)(n':num))
            ((int_of_num:num->int)(m':num))) =
            (int_sub:int->int->int)
            ((int_of_num:num->int)((n:num) + (n':num)))
            ((int_of_num:num->int)((m:num) + (m':num)))
            ==> (twopow:int->real)
                ((int_add:int->int->int)
                 ((int_sub:int->int->int)
                  ((int_of_num:num->int)(n:num))
                 ((int_of_num:num->int)(m:num)))
                ((int_sub:int->int->int)
                 ((int_of_num:num->int)(n':num))
                ((int_of_num:num->int)(m':num)))) =
                (real_mul:real->real->real)
                ((twopow:int->real)
                ((int_sub:int->int->int) ((int_of_num:num->int)(n:num))
                ((int_of_num:num->int)(m:num))))
                ((twopow:int->real)
                ((int_sub:int->int->int)
                 ((int_of_num:num->int)(n':num))
                ((int_of_num:num->int)(m':num)))) [14]
            proof
              assume (int_add:int->int->int)
                     ((int_sub:int->int->int)
                      ((int_of_num:num->int)(n:num))
                     ((int_of_num:num->int)(m:num)))
                     ((int_sub:int->int->int)
                      ((int_of_num:num->int)(n':num))
                     ((int_of_num:num->int)(m':num))) =
                     (int_sub:int->int->int)
                     ((int_of_num:num->int)((n:num) + (n':num)))
                     ((int_of_num:num->int)((m:num) + (m':num))) [15];
              !(a':real).
                  (real_inv:real->real)
                  ((real_pow:real->num->real)
                   ((real_of_num:num->real)2)
                  (m:num)) =
                  (a':real)
                  ==> (real_mul:real->real->real)
                      ((real_pow:real->num->real)
                       ((real_of_num:num->real)2)
                      (n:num))
                      ((real_mul:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_of_num:num->real)2)
                       (n':num))
                      ((real_mul:real->real->real) (a':real)
                      ((real_inv:real->real)
                      ((real_pow:real->num->real)
                       ((real_of_num:num->real)2)
                      (m':num))))) =
                      (real_mul:real->real->real)
                      ((real_pow:real->num->real)
                       ((real_of_num:num->real)2)
                      (n:num))
                      ((real_mul:real->real->real) (a':real)
                      ((real_mul:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_of_num:num->real)2)
                       (n':num))
                      ((real_inv:real->real)
                      ((real_pow:real->num->real)
                       ((real_of_num:num->real)2)
                      (m':num))))) [16]
              proof
                let a' be real;
                assume (real_inv:real->real)
                       ((real_pow:real->num->real)
                        ((real_of_num:num->real)2)
                       (m:num)) =
                       (a':real) [17];
                !(c:real).
                    (real_pow:real->num->real)
                    ((real_of_num:num->real)2)
                    (n:num) =
                    (c:real)
                    ==> (real_mul:real->real->real) (c:real)
                        ((real_mul:real->real->real)
                         ((real_pow:real->num->real)
                          ((real_of_num:num->real)2)
                         (n':num))
                        ((real_mul:real->real->real) (a':real)
                        ((real_inv:real->real)
                        ((real_pow:real->num->real)
                         ((real_of_num:num->real)2)
                        (m':num))))) =
                        (real_mul:real->real->real) (c:real)
                        ((real_mul:real->real->real) (a':real)
                        ((real_mul:real->real->real)
                         ((real_pow:real->num->real)
                          ((real_of_num:num->real)2)
                         (n':num))
                        ((real_inv:real->real)
                        ((real_pow:real->num->real)
                         ((real_of_num:num->real)2)
                        (m':num))))) [18]
                proof
                  let c be real;
                  assume (real_pow:real->num->real)
                         ((real_of_num:num->real)2)
                         (n:num) =
                         (c:real) [19];
                  !(d:real).
                      (real_pow:real->num->real)
                      ((real_of_num:num->real)2)
                      (n':num) =
                      (d:real)
                      ==> (real_mul:real->real->real) (c:real)
                          ((real_mul:real->real->real) (d:real)
                          ((real_mul:real->real->real) (a':real)
                          ((real_inv:real->real)
                          ((real_pow:real->num->real)
                           ((real_of_num:num->real)2)
                          (m':num))))) =
                          (real_mul:real->real->real) (c:real)
                          ((real_mul:real->real->real) (a':real)
                          ((real_mul:real->real->real) (d:real)
                          ((real_inv:real->real)
                          ((real_pow:real->num->real)
                           ((real_of_num:num->real)2)
                          (m':num))))) [20]
                  proof
                    let d be real;
                    assume (real_pow:real->num->real)
                           ((real_of_num:num->real)2)
                           (n':num) =
                           (d:real) [21];
                    !(e:real).
                        (real_inv:real->real)
                        ((real_pow:real->num->real)
                         ((real_of_num:num->real)2)
                        (m':num)) =
                        (e:real)
                        ==> (real_mul:real->real->real) (c:real)
                            ((real_mul:real->real->real) (d:real)
                            ((real_mul:real->real->real) (a':real)
                            (e:real))) =
                            (real_mul:real->real->real) (c:real)
                            ((real_mul:real->real->real) (a':real)
                            ((real_mul:real->real->real) (d:real)
                            (e:real))) [22]
                    proof
                      let e be real;
                      assume (real_inv:real->real)
                             ((real_pow:real->num->real)
                              ((real_of_num:num->real)2)
                             (m':num)) =
                             (e:real) [23];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (MESON_TAC [REAL_MUL_AC]),7,11,15,17,19,21,23;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "e :real = inv ((&. 2) pow m')")),7,11,15,17,19,21,22;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "d :real = (&. 2) pow n'")),7,11,15,17,19,20;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "c :real = (&. 2) pow n")),7,11,15,17,18;
              (real_mul:real->real->real)
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (n:num))
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n':num))
              ((real_mul:real->real->real)
               ((real_inv:real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (m:num)))
              ((real_inv:real->real)
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (m':num))))) =
              (real_mul:real->real->real)
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (n:num))
              ((real_mul:real->real->real)
               ((real_inv:real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (m:num)))
              ((real_mul:real->real->real)
               ((real_pow:real->num->real) ((real_of_num:num->real)2)
               (n':num))
              ((real_inv:real->real)
              ((real_pow:real->num->real) ((real_of_num:num->real)2)
              (m':num))))) [24]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ABBREV_TAC (parse_term "a':real = inv ((&. 2) pow m)")),7,11,15,16;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC
  [TWOPOW_SUB_NUM;
  TWOPOW_INV;
  TWOPOW_POS;
  REAL_POW_ADD;
  REAL_INV_MUL;
  GSYM REAL_MUL_ASSOC]),7,11,15,24;
            (twopow:int->real)
            ((int_add:int->int->int)
             ((int_sub:int->int->int) ((int_of_num:num->int)(n:num))
             ((int_of_num:num->int)(m:num)))
            ((int_sub:int->int->int) ((int_of_num:num->int)(n':num))
            ((int_of_num:num->int)(m':num)))) =
            (real_mul:real->real->real)
            ((twopow:int->real)
            ((int_sub:int->int->int) ((int_of_num:num->int)(n:num))
            ((int_of_num:num->int)(m:num))))
            ((twopow:int->real)
            ((int_sub:int->int->int) ((int_of_num:num->int)(n':num))
            ((int_of_num:num->int)(m':num)))) [25]
              by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_TAC
  (parse_term "&: n -: &: m +: &: n' -: &: m' = (&: (n+n')) -: (&: (m+m'))")),7,11,13,14;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),7,11,25;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM CHOOSE_TAC)),7,9,10;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (ASSUME_TAC (SPEC (parse_term "b:int") INT_REP)),7,8;
    qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM CHOOSE_TAC),5,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM CHOOSE_TAC),3,4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (ASSUME_TAC (SPEC (parse_term "a:int") INT_REP)),2;
|miz}));;

let TWOPOW_ABS = Miz3_inline.prove(`!a. ||. (twopow a) = (twopow a)`,
("@binding:Jordan/float.ml:322:4:TWOPOW_ABS:0", {miz|forall a. abs (twopow a) = twopow a
proof
  let a be int;
  now [first]
    let n be num;
    assume a = &:n [hyp];
    thus abs (twopow a) = twopow a by ASM_REWRITE_TAC
      [TWOPOW_POS; TWOPOW_NEG; REAL_ABS_POW; REAL_ABS_NUM; REAL_ABS_INV], hyp;
  end;
  now [second]
    let n be num;
    assume a = --: (&:n) [hyp2];
    thus abs (twopow a) = twopow a by ASM_REWRITE_TAC
      [TWOPOW_POS; TWOPOW_NEG; REAL_ABS_POW; REAL_ABS_NUM; REAL_ABS_INV], hyp2;
  end;
qed by CHOOSE_THEN DISJ_CASES_TAC (SPEC (parse_term "a:int") INT_REP2), first, second;
|miz}));;

let REAL_POW_POW = Miz3_inline.prove(
  `!x m n . (x **. m) **. n = x **. (m *| n)`,
("@binding:Jordan/float.ml:328:4:REAL_POW_POW:0", {miz|forall x m n. x pow m pow n = x pow (m * n)
proof
  let x be real;
  let m be num;
  x pow m pow 0 = x pow (m * 0) [base] by REWRITE_TAC [real_pow; MULT_0];
  now [step]
    let n be num;
    assume x pow m pow n = x pow (m * n) [hyp];
    thus x pow m pow SUC n = x pow (m * SUC n) by (REWRITE_TAC [real_pow] THEN ASM_REWRITE_TAC
      [ADD1; LEFT_ADD_DISTRIB; REAL_POW_ADD; REAL_MUL_AC; MULT_CLAUSES]), hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

let INT_POW_POW = (Miz3_inline.theorem "@binding:Jordan/float.ml:337:4:INT_POW_POW:0" {miz|!(x:int) (m:num) (n:num).
    (int_pow:int->num->int) ((int_pow:int->num->int) (x:int) (m:num))
    (n:num) =
    (int_pow:int->num->int) (x:int) ((m:num) * (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_POW);
|miz});;

let TWOPOW_POW = Miz3_inline.prove(
  `!a n. (twopow a) pow n = twopow (a *: (&: n))`,
("@binding:Jordan/float.ml:339:4:TWOPOW_POW:0", {miz|forall a n. twopow a pow n = twopow (a *: &:n)
proof
  let a be int;
  let n be num;
  now [first]
    let n' be num;
    assume a = &:n' [hyp];
    thus twopow a pow n = twopow (a *: &:n) by ASM_REWRITE_TAC
      [TWOPOW_POS;
      INT_OF_NUM_MUL;
      REAL_POW_POW;
      TWOPOW_NEG;
      REAL_POW_INV;
      INT_OF_NUM_MUL;
      GSYM INT_NEG_LMUL], hyp;
  end;
  now [second]
    let n' be num;
    assume a = --: (&:n') [hyp2];
    thus twopow a pow n = twopow (a *: &:n) by ASM_REWRITE_TAC
      [TWOPOW_POS;
      INT_OF_NUM_MUL;
      REAL_POW_POW;
      TWOPOW_NEG;
      REAL_POW_INV;
      INT_OF_NUM_MUL;
      GSYM INT_NEG_LMUL], hyp2;
  end;
qed by CHOOSE_THEN DISJ_CASES_TAC (SPEC (parse_term "a:int") INT_REP2), first, second;
|miz}));;

(* ------------------------------------------------------------------ *)
(*   Arithmetic operations on float                                   *)
(* ------------------------------------------------------------------ *)
let FLOAT_NEG = Miz3_inline.prove(`!a m. --. (float a m) = float (--: a) m`,
 ("@binding:Jordan/float.ml:350:4:FLOAT_NEG:0", {miz|forall a m. --float a m = float (--: a) m
proof
  let a m be int;
qed by REWRITE_TAC [float; GSYM REAL_MUL_LNEG; int_neg_th];
|miz}));;



let FLOAT_MUL = Miz3_inline.prove(`!a b m n. (float a m) *. (float b n) = (float (a *: b) (m +: n))`,
("@binding:Jordan/float.ml:356:4:FLOAT_MUL:0", {miz|forall a b m n. float a m * float b n = float (a *: b) (m +: n)
proof
  let a b m n be int;
qed by (REWRITE_TAC [float; GSYM REAL_MUL_ASSOC; TWOPOW_ADD_INT; int_mul_th] THEN MESON_TAC [REAL_MUL_AC]);
|miz}));;

let FLOAT_ADD = Miz3_inline.prove(
  `!a b c m. (float a (m+: (&:c))) +. (float b m)
     = (float ( (&:(2 EXP c))*a +: b) m)`,
("@binding:Jordan/float.ml:361:4:FLOAT_ADD:0", {miz|forall a b c m.
    float a (m +: &:c) + float b m = float (&:(2 **| c) *: a +: b) m
proof
  forall a b c m.
      real_of_int a * twopow m * twopow (&:c) + real_of_int b * twopow m =
      (real_of_int (&:(2 **| c)) * real_of_int a) * twopow m +
      real_of_int b * twopow m [sufficient]
  proof
    let a b be int;
    let c be num;
    let m be int;
  qed by (REWRITE_TAC [TWOPOW_POS; INT_NUM_REAL; GSYM REAL_OF_NUM_POW] THEN MESON_TAC [REAL_MUL_AC]);
qed by REWRITE_TAC
  [float; int_add_th; REAL_ADD_RDISTRIB; int_mul_th; TWOPOW_ADD_INT], sufficient;
|miz}));;

let FLOAT_ADD_EQ = Miz3_inline.prove(
  `!a b m. (float a  m) +. (float b m) =
  (float (a+:b) m)`,
 ("@binding:Jordan/float.ml:369:4:FLOAT_ADD_EQ:0", {miz|forall a b m. float a m + float b m = float (a +: b) m
proof
  let a b m be int;
  float (&:(2 **| 0) *: a +: b) m = float (a +: b) m [sufficient] by REWRITE_TAC [EXP; INT_MUL_LID];
qed by REWRITE_TAC
  [REWRITE_RULE [INT_ADD_RID]
     (SPEC (parse_term "m:int")
        (SPEC (parse_term "0")
           (SPEC (parse_term "b:int") (SPEC (parse_term "a:int") FLOAT_ADD))))], sufficient;
|miz}));;

let FLOAT_ADD_NP = Miz3_inline.prove(
  `!a b m n.  (float b (--:(&: n))) +. (float a (&: m)) = (float a (&: m)) +. (float b (--:(&: n)))`,
("@binding:Jordan/float.ml:376:4:FLOAT_ADD_NP:0", {miz|forall a b m n.
    float b (--: (&:n)) + float a (&:m) =
    float a (&:m) + float b (--: (&:n)) by REWRITE_TAC [REAL_ADD_AC];
|miz}));;

let FLOAT_ADD_PN = Miz3_inline.prove(
  `!a b m n. (float a (&: m)) +. (float b (--(&: n))) = (float ( (&:(2 EXP (m+| n)))*a + b) (--:(&: n)))`,
("@binding:Jordan/float.ml:380:4:FLOAT_ADD_PN:0", {miz|forall a b m n.
    float a (&:m) + float b (--: (&:n)) =
    float (&:(2 **| (m + n)) *: a +: b) (--: (&:n))
proof
  let a b be int;
  let m n be num;
  &:m = --: (&:n) +: &:(m + n) [first] by (REWRITE_TAC [GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC);
  &:m = --: (&:n) +: &:(m + n)
  ==> float a (&:m) + float b (--: (&:n)) =
      float (&:(2 **| (m + n)) *: a +: b) (--: (&:n)) [second]
  proof
    assume &:m = --: (&:n) +: &:(m + n) [hyp];
  qed by ASM_REWRITE_TAC [FLOAT_ADD], hyp;
qed by SUBGOAL_TAC (parse_term "&: m = (--:(&: n)) + (&:(m+n))"), first, second;
|miz}));;

let FLOAT_ADD_PP = Miz3_inline.prove(
  `!a b m n. ((n <=| m) ==>( (float a (&: m)) +. (float b (&: n)) = (float  ((&:(2 EXP (m -| n))) *a + b) (&: n))))`,
("@binding:Jordan/float.ml:390:4:FLOAT_ADD_PP:0", {miz|!(a:int) (b:int) (m:num) (n:num).
    (n:num) <= (m:num)
    ==> (real_add:real->real->real)
        ((float:int->int->real) (a:int) ((int_of_num:num->int)(m:num)))
        ((float:int->int->real) (b:int) ((int_of_num:num->int)(n:num))) =
        (float:int->int->real)
        ((int_add:int->int->int)
         ((int_mul:int->int->int)
          ((int_of_num:num->int)(2 EXP ((m:num) - (n:num))))
         (a:int))
        (b:int))
        ((int_of_num:num->int)(n:num)) [1]
proof
  !(m:num) (n:num) (a:int) (b:int).
      (n:num) <= (m:num)
      ==> (real_add:real->real->real)
          ((float:int->int->real) (a:int)
          ((int_of_num:num->int)(m:num)))
          ((float:int->int->real) (b:int)
          ((int_of_num:num->int)(n:num))) =
          (float:int->int->real)
          ((int_add:int->int->int)
           ((int_mul:int->int->int)
            ((int_of_num:num->int)(2 EXP ((m:num) - (n:num))))
           (a:int))
          (b:int))
          ((int_of_num:num->int)(n:num)) [2]
  proof
    let m n be num;
    let a b be int;
    (n:num) <= (m:num)
    ==> (real_add:real->real->real)
        ((float:int->int->real) (a:int) ((int_of_num:num->int)(m:num)))
        ((float:int->int->real) (b:int) ((int_of_num:num->int)(n:num))) =
        (float:int->int->real)
        ((int_add:int->int->int)
         ((int_mul:int->int->int)
          ((int_of_num:num->int)(2 EXP ((m:num) - (n:num))))
         (a:int))
        (b:int))
        ((int_of_num:num->int)(n:num)) [3]
    proof
      assume (n:num) <= (m:num) [4];
      (n:num) <= (m:num) ==> (m:num) = (m:num) - (n:num) + (n:num) [5]
        from MATCH_ACCEPT_TAC (GSYM SUB_ADD);
      (m:num) = (m:num) - (n:num) + (n:num) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (UNDISCH_EL_TAC 0),4,5;
      (m:num) = (n:num) + (m:num) - (n:num) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [prove
     ((parse_term "!(m:num) n. (n+m-n) = (m-n)+n"), (REWRITE_TAC [ADD_AC]))]),4,6;
      (int_of_num:num->int)(m:num) =
      (int_of_num:num->int)((n:num) + (m:num) - (n:num)) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (AP_TERM_TAC),4,7;
      (int_of_num:num->int)(m:num) =
      (int_add:int->int->int) ((int_of_num:num->int)(n:num))
      ((int_of_num:num->int)((m:num) - (n:num))) [9]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [INT_OF_NUM_ADD]),4,8;
      (int_of_num:num->int)(m:num) =
      (int_add:int->int->int) ((int_of_num:num->int)(n:num))
      ((int_of_num:num->int)((m:num) - (n:num)))
      ==> (real_add:real->real->real)
          ((float:int->int->real) (a:int)
          ((int_of_num:num->int)(m:num)))
          ((float:int->int->real) (b:int)
          ((int_of_num:num->int)(n:num))) =
          (float:int->int->real)
          ((int_add:int->int->int)
           ((int_mul:int->int->int)
            ((int_of_num:num->int)(2 EXP ((m:num) - (n:num))))
           (a:int))
          (b:int))
          ((int_of_num:num->int)(n:num)) [10]
      proof
        assume (int_of_num:num->int)(m:num) =
               (int_add:int->int->int) ((int_of_num:num->int)(n:num))
               ((int_of_num:num->int)((m:num) - (n:num))) [11];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [FLOAT_ADD]),4,11;
    qed
      by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_TAC (parse_term "&: m = (&: n) + (&: (m-n))")),4,9,10;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let FLOAT_ADD_PPv2 = Miz3_inline.prove(
  `!a b m n. ((m <| n) ==>( (float a (&: m)) +. (float b (&: n)) = (float  ((&:(2 EXP (n -| m))) *b + a) (&: m))))`,
("@binding:Jordan/float.ml:404:4:FLOAT_ADD_PPv2:0", {miz|!(a:int) (b:int) (m:num) (n:num).
    (m:num) < (n:num)
    ==> (real_add:real->real->real)
        ((float:int->int->real) (a:int) ((int_of_num:num->int)(m:num)))
        ((float:int->int->real) (b:int) ((int_of_num:num->int)(n:num))) =
        (float:int->int->real)
        ((int_add:int->int->int)
         ((int_mul:int->int->int)
          ((int_of_num:num->int)(2 EXP ((n:num) - (m:num))))
         (b:int))
        (a:int))
        ((int_of_num:num->int)(m:num)) [1]
proof
  !(n:num) (m:num) (b:int) (a:int).
      (m:num) < (n:num)
      ==> (real_add:real->real->real)
          ((float:int->int->real) (a:int)
          ((int_of_num:num->int)(m:num)))
          ((float:int->int->real) (b:int)
          ((int_of_num:num->int)(n:num))) =
          (float:int->int->real)
          ((int_add:int->int->int)
           ((int_mul:int->int->int)
            ((int_of_num:num->int)(2 EXP ((n:num) - (m:num))))
           (b:int))
          (a:int))
          ((int_of_num:num->int)(m:num)) [2]
  proof
    let n m be num;
    let b a be int;
    (m:num) < (n:num)
    ==> (real_add:real->real->real)
        ((float:int->int->real) (a:int) ((int_of_num:num->int)(m:num)))
        ((float:int->int->real) (b:int) ((int_of_num:num->int)(n:num))) =
        (float:int->int->real)
        ((int_add:int->int->int)
         ((int_mul:int->int->int)
          ((int_of_num:num->int)(2 EXP ((n:num) - (m:num))))
         (b:int))
        (a:int))
        ((int_of_num:num->int)(m:num)) [3]
    proof
      assume (m:num) < (n:num) [4];
      (m:num) <= (n:num)
      ==> (real_add:real->real->real)
          ((float:int->int->real) (a:int)
          ((int_of_num:num->int)(m:num)))
          ((float:int->int->real) (b:int)
          ((int_of_num:num->int)(n:num))) =
          (float:int->int->real)
          ((int_add:int->int->int)
           ((int_mul:int->int->int)
            ((int_of_num:num->int)(2 EXP ((n:num) - (m:num))))
           (b:int))
          (a:int))
          ((int_of_num:num->int)(m:num)) [5]
      proof
        assume (m:num) <= (n:num) [6];
        (m:num) <= (n:num)
        ==> (real_add:real->real->real)
            ((float:int->int->real) (a:int)
            ((int_of_num:num->int)(m:num)))
            ((float:int->int->real) (b:int)
            ((int_of_num:num->int)(n:num))) =
            (real_add:real->real->real)
            ((float:int->int->real) (b:int)
            ((int_of_num:num->int)(n:num)))
            ((float:int->int->real) (a:int)
            ((int_of_num:num->int)(m:num))) [7]
        proof
          assume (m:num) <= (n:num) [8];
        qed by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [REAL_ADD_AC]),4,8;
        (m:num) <= (n:num)
        ==> (real_add:real->real->real)
            ((float:int->int->real) (a:int)
            ((int_of_num:num->int)(m:num)))
            ((float:int->int->real) (b:int)
            ((int_of_num:num->int)(n:num))) =
            (float:int->int->real)
            ((int_add:int->int->int)
             ((int_mul:int->int->int)
              ((int_of_num:num->int)(2 EXP ((n:num) - (m:num))))
             (b:int))
            (a:int))
            ((int_of_num:num->int)(m:num)) [9]
          by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [GSYM FLOAT_ADD_PP]),4,7;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_EL_TAC 0),4,6,9;
    qed by MIZ3_HOL_BRANCHES [""] 1 (H_MATCH_MP
  (THM (prove ((parse_term "!m n. m<|n ==> m <=|n"), (MESON_TAC [LT_LE]))))
  (HYP_INT 0)),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let FLOAT_ADD_NN = Miz3_inline.prove(
`!a b m n. ((n <=| m) ==>( (float a (--:(&: m))) +. (float b (--:(&: n)))
     = (float  ((&:(2 EXP (m -| n))) *b + a) (--:(&: m)))))`,
("@binding:Jordan/float.ml:414:4:FLOAT_ADD_NN:0", {miz|!(a:int) (b:int) (m:num) (n:num).
    (n:num) <= (m:num)
    ==> (real_add:real->real->real)
        ((float:int->int->real) (a:int)
        ((int_neg:int->int) ((int_of_num:num->int)(m:num))))
        ((float:int->int->real) (b:int)
        ((int_neg:int->int) ((int_of_num:num->int)(n:num)))) =
        (float:int->int->real)
        ((int_add:int->int->int)
         ((int_mul:int->int->int)
          ((int_of_num:num->int)(2 EXP ((m:num) - (n:num))))
         (b:int))
        (a:int))
        ((int_neg:int->int) ((int_of_num:num->int)(m:num))) [1]
proof
  !(n:num) (m:num) (b:int) (a:int).
      (n:num) <= (m:num)
      ==> (real_add:real->real->real)
          ((float:int->int->real) (a:int)
          ((int_neg:int->int) ((int_of_num:num->int)(m:num))))
          ((float:int->int->real) (b:int)
          ((int_neg:int->int) ((int_of_num:num->int)(n:num)))) =
          (float:int->int->real)
          ((int_add:int->int->int)
           ((int_mul:int->int->int)
            ((int_of_num:num->int)(2 EXP ((m:num) - (n:num))))
           (b:int))
          (a:int))
          ((int_neg:int->int) ((int_of_num:num->int)(m:num))) [2]
  proof
    let n m be num;
    let b a be int;
    (n:num) <= (m:num)
    ==> (real_add:real->real->real)
        ((float:int->int->real) (a:int)
        ((int_neg:int->int) ((int_of_num:num->int)(m:num))))
        ((float:int->int->real) (b:int)
        ((int_neg:int->int) ((int_of_num:num->int)(n:num)))) =
        (float:int->int->real)
        ((int_add:int->int->int)
         ((int_mul:int->int->int)
          ((int_of_num:num->int)(2 EXP ((m:num) - (n:num))))
         (b:int))
        (a:int))
        ((int_neg:int->int) ((int_of_num:num->int)(m:num))) [3]
    proof
      assume (n:num) <= (m:num) [4];
      (n:num) <= (m:num)
      ==> (int_neg:int->int) ((int_of_num:num->int)(n:num)) =
          (int_add:int->int->int)
          ((int_neg:int->int) ((int_of_num:num->int)(m:num)))
          ((int_sub:int->int->int) ((int_of_num:num->int)(m:num))
          ((int_of_num:num->int)(n:num))) [5]
      proof
        assume (n:num) <= (m:num) [6];
      qed by MIZ3_HOL_CONTEXT [""] (INT_ARITH_TAC),6;
      (n:num) <= (m:num)
      ==> (int_neg:int->int) ((int_of_num:num->int)(n:num)) =
          (int_add:int->int->int)
          ((int_neg:int->int) ((int_of_num:num->int)(m:num)))
          ((int_of_num:num->int)((m:num) - (n:num))) [7]
        by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [INT_OF_REAL_THM (GSYM REAL_OF_NUM_SUB)]),5;
      (int_neg:int->int) ((int_of_num:num->int)(n:num)) =
      (int_add:int->int->int)
      ((int_neg:int->int) ((int_of_num:num->int)(m:num)))
      ((int_of_num:num->int)((m:num) - (n:num))) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (UNDISCH_EL_TAC 0),4,7;
      (int_neg:int->int) ((int_of_num:num->int)(n:num)) =
      (int_add:int->int->int)
      ((int_neg:int->int) ((int_of_num:num->int)(m:num)))
      ((int_of_num:num->int)((m:num) - (n:num)))
      ==> (real_add:real->real->real)
          ((float:int->int->real) (a:int)
          ((int_neg:int->int) ((int_of_num:num->int)(m:num))))
          ((float:int->int->real) (b:int)
          ((int_neg:int->int) ((int_of_num:num->int)(n:num)))) =
          (float:int->int->real)
          ((int_add:int->int->int)
           ((int_mul:int->int->int)
            ((int_of_num:num->int)(2 EXP ((m:num) - (n:num))))
           (b:int))
          (a:int))
          ((int_neg:int->int) ((int_of_num:num->int)(m:num))) [9]
      proof
        assume (int_neg:int->int) ((int_of_num:num->int)(n:num)) =
               (int_add:int->int->int)
               ((int_neg:int->int) ((int_of_num:num->int)(m:num)))
               ((int_of_num:num->int)((m:num) - (n:num))) [10];
      qed
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [GSYM FLOAT_ADD; REAL_ADD_AC]),4,10;
    qed
      by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_TAC (parse_term "--: (&: n) = --: (&: m) + (&: (m-n))")),4,8,9;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let FLOAT_ADD_NNv2 = Miz3_inline.prove(
`!a b m n. ((m <| n) ==>( (float a (--:(&: m))) +. (float b (--:(&: n)))
     = (float  ((&:(2 EXP (n -| m))) *a + b) (--:(&: n)))))`,
("@binding:Jordan/float.ml:428:4:FLOAT_ADD_NNv2:0", {miz|!(a:int) (b:int) (m:num) (n:num).
    (m:num) < (n:num)
    ==> (real_add:real->real->real)
        ((float:int->int->real) (a:int)
        ((int_neg:int->int) ((int_of_num:num->int)(m:num))))
        ((float:int->int->real) (b:int)
        ((int_neg:int->int) ((int_of_num:num->int)(n:num)))) =
        (float:int->int->real)
        ((int_add:int->int->int)
         ((int_mul:int->int->int)
          ((int_of_num:num->int)(2 EXP ((n:num) - (m:num))))
         (a:int))
        (b:int))
        ((int_neg:int->int) ((int_of_num:num->int)(n:num))) [1]
proof
  !(m:num) (n:num) (a:int) (b:int).
      (m:num) < (n:num)
      ==> (real_add:real->real->real)
          ((float:int->int->real) (a:int)
          ((int_neg:int->int) ((int_of_num:num->int)(m:num))))
          ((float:int->int->real) (b:int)
          ((int_neg:int->int) ((int_of_num:num->int)(n:num)))) =
          (float:int->int->real)
          ((int_add:int->int->int)
           ((int_mul:int->int->int)
            ((int_of_num:num->int)(2 EXP ((n:num) - (m:num))))
           (a:int))
          (b:int))
          ((int_neg:int->int) ((int_of_num:num->int)(n:num))) [2]
  proof
    let m n be num;
    let a b be int;
    (m:num) < (n:num)
    ==> (real_add:real->real->real)
        ((float:int->int->real) (a:int)
        ((int_neg:int->int) ((int_of_num:num->int)(m:num))))
        ((float:int->int->real) (b:int)
        ((int_neg:int->int) ((int_of_num:num->int)(n:num)))) =
        (float:int->int->real)
        ((int_add:int->int->int)
         ((int_mul:int->int->int)
          ((int_of_num:num->int)(2 EXP ((n:num) - (m:num))))
         (a:int))
        (b:int))
        ((int_neg:int->int) ((int_of_num:num->int)(n:num))) [3]
    proof
      assume (m:num) < (n:num) [4];
      (m:num) <= (n:num)
      ==> (real_add:real->real->real)
          ((float:int->int->real) (a:int)
          ((int_neg:int->int) ((int_of_num:num->int)(m:num))))
          ((float:int->int->real) (b:int)
          ((int_neg:int->int) ((int_of_num:num->int)(n:num)))) =
          (float:int->int->real)
          ((int_add:int->int->int)
           ((int_mul:int->int->int)
            ((int_of_num:num->int)(2 EXP ((n:num) - (m:num))))
           (a:int))
          (b:int))
          ((int_neg:int->int) ((int_of_num:num->int)(n:num))) [5]
      proof
        assume (m:num) <= (n:num) [6];
        (m:num) <= (n:num)
        ==> (real_add:real->real->real)
            ((float:int->int->real) (a:int)
            ((int_neg:int->int) ((int_of_num:num->int)(m:num))))
            ((float:int->int->real) (b:int)
            ((int_neg:int->int) ((int_of_num:num->int)(n:num)))) =
            (real_add:real->real->real)
            ((float:int->int->real) (b:int)
            ((int_neg:int->int) ((int_of_num:num->int)(n:num))))
            ((float:int->int->real) (a:int)
            ((int_neg:int->int) ((int_of_num:num->int)(m:num)))) [7]
        proof
          assume (m:num) <= (n:num) [8];
        qed by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [REAL_ADD_AC]),4,8;
        (m:num) <= (n:num)
        ==> (real_add:real->real->real)
            ((float:int->int->real) (a:int)
            ((int_neg:int->int) ((int_of_num:num->int)(m:num))))
            ((float:int->int->real) (b:int)
            ((int_neg:int->int) ((int_of_num:num->int)(n:num)))) =
            (float:int->int->real)
            ((int_add:int->int->int)
             ((int_mul:int->int->int)
              ((int_of_num:num->int)(2 EXP ((n:num) - (m:num))))
             (a:int))
            (b:int))
            ((int_neg:int->int) ((int_of_num:num->int)(n:num))) [9]
          by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [GSYM FLOAT_ADD_NN]),4,7;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_EL_TAC 0),4,6,9;
    qed by MIZ3_HOL_BRANCHES [""] 1 (H_MATCH_MP
  (THM (prove ((parse_term "!m n. m<|n ==> m <=|n"), (MESON_TAC [LT_LE]))))
  (HYP_INT 0)),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let FLOAT_SUB = Miz3_inline.prove(
  `!a b n m. (float a n) -. (float b m)
     = (float a n) +. (float (--: b) m)`,
("@binding:Jordan/float.ml:439:4:FLOAT_SUB:0", {miz|forall a b n m. float a n - float b m = float a n + float (--: b) m by REWRITE_TAC [float; int_neg_th; real_sub; REAL_NEG_LMUL];
|miz}));;

let FLOAT_ABS = Miz3_inline.prove(
  `!a n. ||. (float a n) = (float (||: a) n)`,
("@binding:Jordan/float.ml:444:4:FLOAT_ABS:0", {miz|forall a n. abs (float a n) = float (||: a) n by REWRITE_TAC [float; int_abs_th; REAL_ABS_MUL; TWOPOW_ABS];
|miz}));;


let FLOAT_POW = Miz3_inline.prove(
  `!a n m. (float a n) **. m = (float (a **: m) (n *: (&:m)))`,
("@binding:Jordan/float.ml:449:4:FLOAT_POW:0", {miz|forall a n m. float a n pow m = float (a **: m) (n *: &:m) by REWRITE_TAC [float; REAL_POW_MUL; int_pow_th; TWOPOW_POW];
|miz}));;

let INT_SUB = Miz3_inline.prove(
  `!a b. (a -: b) = (a +: (--: b))`,
 ("@binding:Jordan/float.ml:453:4:INT_SUB:0", {miz|forall a b. a -: b = a +: --: b by REWRITE_TAC [GSYM INT_SUB_RNEG; INT_NEG_NEG];
|miz}));;

let INT_ABS_NUM = Miz3_inline.prove(
  `!n. ||: (&: n) = (&: n)`,
 ("@binding:Jordan/float.ml:457:4:INT_ABS_NUM:0", {miz|forall n. ||: (&:n) = &:n by REWRITE_TAC [int_eq; int_abs_th; INT_NUM_REAL; REAL_ABS_NUM];
|miz}));;

let INT_ABS_NEG_NUM = Miz3_inline.prove(
  `!n. ||: (--: (&: n)) = (&: n)`,
 ("@binding:Jordan/float.ml:461:4:INT_ABS_NEG_NUM:0", {miz|forall n. ||: (--: (&:n)) = &:n by REWRITE_TAC
  [int_eq; int_abs_th; int_neg_th; INT_NUM_REAL; REAL_ABS_NUM; REAL_ABS_NEG];
|miz}));;

let INT_ADD_NEG_NUM = Miz3_inline.prove(`!x y. --: (&: x) +: (&: y) = (&: y) +: (--: (&: x))`,
 ("@binding:Jordan/float.ml:465:4:INT_ADD_NEG_NUM:0", {miz|forall x y. --: (&:x) +: &:y = &:y +: --: (&:x) by REWRITE_TAC [INT_ADD_AC];
|miz}));;

let INT_POW_MUL = (Miz3_inline.theorem "@binding:Jordan/float.ml:468:4:INT_POW_MUL:0" {miz|!(x:int) (y:int) (n:num).
    (int_pow:int->num->int) ((int_mul:int->int->int) (x:int) (y:int))
    (n:num) =
    (int_mul:int->int->int) ((int_pow:int->num->int) (x:int) (n:num))
    ((int_pow:int->num->int) (y:int) (n:num)) [1] by ACCEPT_TAC (INT_OF_REAL_THM REAL_POW_MUL);
|miz});;

let INT_POW_NEG1 = Miz3_inline.prove (
  `!x n. (--: (&: x)) **: n = ((--: (&: 1)) **: n) *: ((&: x) **: n)`,
("@binding:Jordan/float.ml:470:4:INT_POW_NEG1:0", {miz|forall x n. --: (&:x) **: n = --: (&:1) **: n *: &:x **: n by REWRITE_TAC [GSYM INT_POW_MUL; GSYM INT_NEG_MINUS1];
|miz}));;



let INT_POW_EVEN_NEG1 = Miz3_inline.prove(
  `!x n. (--: (&: x)) **: (NUMERAL (BIT0 n)) =  ((&: x) **: (NUMERAL (BIT0 n)))`,
("@binding:Jordan/float.ml:476:4:INT_POW_EVEN_NEG1:0", {miz|forall x n. --: (&:x) **: NUMERAL (BIT0 n) = &:x **: NUMERAL (BIT0 n)
proof
  let x n be num;
  --: (&:1) **: NUMERAL (BIT0 n) *: &:x **: NUMERAL (BIT0 n) =
  &:x **: NUMERAL (BIT0 n) [sufficient]
  proof
    now [sufficient2]
      let a be int;
      assume &:1 = a [hyp];
      thus --: a **: NUMERAL (BIT0 n) *: &:x **: NUMERAL (BIT0 n) =
      &:x **: NUMERAL (BIT0 n)
      proof
        now [sufficient3]
          let b be int;
          assume &:x **: NUMERAL (BIT0 n) = b [hyp2];
          thus --: a **: NUMERAL (BIT0 n) *: b = b
          proof
            --: a **: (n + n) *: b = b [sufficient4]
            proof
              (a *: a) **: n *: b = b [sufficient5] by (EXPAND_TAC "a" THEN REWRITE_TAC [INT_MUL_RID; INT_MUL_LID; INT_OF_REAL_THM REAL_POW_ONE]), hyp, hyp2;
            qed by REWRITE_TAC
              [GSYM MULT_2; GSYM INT_POW_POW; INT_OF_REAL_THM REAL_POW_2; INT_NEG_MUL2], hyp, hyp2, sufficient5;
          qed by REWRITE_TAC [NUMERAL; BIT0], sufficient4;
        end;
      qed by ABBREV_TAC (parse_term "b = (&: x)**: (NUMERAL (BIT0 n))"), hyp, sufficient3;
    end;
  qed by ABBREV_TAC (parse_term "a = &: 1"), sufficient2;
qed by ONCE_REWRITE_TAC [INT_POW_NEG1], sufficient;
|miz}));;

let INT_POW_ODD_NEG1 = Miz3_inline.prove(
  `!x n. (--: (&: x)) **: (NUMERAL (BIT1 n)) = --: ((&: x) **: (NUMERAL (BIT1 n)))`,
("@binding:Jordan/float.ml:487:4:INT_POW_ODD_NEG1:0", {miz|forall x n.
    --: (&:x) **: NUMERAL (BIT1 n) = --: (&:x **: NUMERAL (BIT1 n))
proof
  let x n be num;
  --: (&:1) **: NUMERAL (BIT1 n) *: &:x **: NUMERAL (BIT1 n) =
  --: (&:x **: NUMERAL (BIT1 n)) [sufficient]
  proof
    now [sufficient2]
      let a be int;
      assume &:1 = a [hyp];
      thus --: a **: NUMERAL (BIT1 n) *: &:x **: NUMERAL (BIT1 n) =
      --: (&:x **: NUMERAL (BIT1 n))
      proof
        now [sufficient3]
          let b be int;
          assume &:x **: NUMERAL (BIT1 n) = b [hyp2];
          thus --: a **: NUMERAL (BIT1 n) *: b = --: b
          proof
            --: a **: SUC (n + n) *: b = --: b [sufficient4]
            proof
              --: a **: ((n + n) + 1) *: b = --: b [sufficient5]
              proof
                --: (&:1) **: ((n + n) + 1) *: b = --: b [sufficient6]
                proof
                  --: (&:1) **: (2 * n + 1) *: b = --: b [sufficient7]
                  proof
                    (&:1 *: --: (&:1) **: 1) *: b = --: b [sufficient8] by REWRITE_TAC [INT_OF_REAL_THM POW_1; INT_MUL_LID; INT_MUL_LNEG];
                  qed by REWRITE_TAC [INT_OF_REAL_THM POW_MINUS1; INT_OF_REAL_THM REAL_POW_ADD], sufficient8;
                qed by REWRITE_TAC [GSYM MULT_2], sufficient7;
              qed by EXPAND_TAC "a", hyp, hyp2, sufficient6;
            qed by ONCE_REWRITE_TAC [ADD1], hyp, hyp2, sufficient5;
          qed by REWRITE_TAC [NUMERAL; BIT1], sufficient4;
        end;
      qed by ABBREV_TAC (parse_term "b = (&: x)**: (NUMERAL (BIT1 n))"), hyp, sufficient3;
    end;
  qed by ABBREV_TAC (parse_term "a = &: 1"), sufficient2;
qed by ONCE_REWRITE_TAC [INT_POW_NEG1], sufficient;
|miz}));;

(* subtraction of integers *)

let INT_ADD_NEG = Miz3_inline.prove(
 `!x y. (x < y ==> ((&: x) +: (--: (&: y)) = --: (&: (y - x))))`,
("@binding:Jordan/float.ml:502:4:INT_ADD_NEG:0", {miz|forall x y. x < y ==> &:x +: --: (&:y) = --: (&:(y - x))
proof
  let x y be num;
  assume x < y [hyp];
  &:(y - x) = &:y -: &:x [first]
  proof
    x <= y [first2] by ASM MESON_TAC [LE_LT], hyp;
    x <= y ==> &:(y - x) = &:y -: &:x [second] by SIMP_TAC [GSYM (INT_OF_REAL_THM REAL_OF_NUM_SUB)];
  qed by SUBGOAL_TAC (parse_term "x <=| y"), hyp, first2, second;
  &:(y - x) = &:y -: &:x ==> &:x +: --: (&:y) = --: (&:(y - x)) [second2]
  proof
    assume &:(y - x) = &:y -: &:x [hyp2];
  qed by (ASM_REWRITE_TAC [] THEN ACCEPT_TAC (INT_ARITH (parse_term "&: x +: --: (&: y) = --: (&: y -: &: x)"))), hyp, hyp2;
qed by SUBGOAL_TAC (parse_term "&: (y-x ) = (&: y) - (&: x)"), hyp, first, second2;
|miz}));;

let INT_ADD_NEGv2 = Miz3_inline.prove(
 `!x y. (y <= x ==> ((&: x) +: (--: (&: y)) = (&: (x - y))))`,
 ("@binding:Jordan/float.ml:515:4:INT_ADD_NEGv2:0", {miz|!(x:num) (y:num).
    (y:num) <= (x:num)
    ==> (int_add:int->int->int) ((int_of_num:num->int)(x:num))
        ((int_neg:int->int) ((int_of_num:num->int)(y:num))) =
        (int_of_num:num->int)((x:num) - (y:num)) [1]
proof
  let x y be num;
  (y:num) <= (x:num)
  ==> (int_add:int->int->int) ((int_of_num:num->int)(x:num))
      ((int_neg:int->int) ((int_of_num:num->int)(y:num))) =
      (int_of_num:num->int)((x:num) - (y:num)) [2]
  proof
    assume (y:num) <= (x:num) [3];
    (y:num) <= (x:num)
    ==> (int_of_num:num->int)((x:num) - (y:num)) =
        (int_sub:int->int->int) ((int_of_num:num->int)(x:num))
        ((int_of_num:num->int)(y:num)) [4]
      from SIMP_TAC [GSYM (INT_OF_REAL_THM REAL_OF_NUM_SUB)];
    (int_of_num:num->int)((x:num) - (y:num)) =
    (int_sub:int->int->int) ((int_of_num:num->int)(x:num))
    ((int_of_num:num->int)(y:num)) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (UNDISCH_EL_TAC 0),3,4;
    (int_of_num:num->int)((x:num) - (y:num)) =
    (int_sub:int->int->int) ((int_of_num:num->int)(x:num))
    ((int_of_num:num->int)(y:num))
    ==> (int_add:int->int->int) ((int_of_num:num->int)(x:num))
        ((int_neg:int->int) ((int_of_num:num->int)(y:num))) =
        (int_of_num:num->int)((x:num) - (y:num)) [6]
    proof
      assume (int_of_num:num->int)((x:num) - (y:num)) =
             (int_sub:int->int->int) ((int_of_num:num->int)(x:num))
             ((int_of_num:num->int)(y:num)) [7];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [INT_SUB]),3,7;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_TAC (parse_term "&: (x - y) = (&: x) - (&: y)")),3,5,6;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz})
);;

(* assumes a term of the form &:a +: (--: (&: b))  *)
let INT_SUB_CONV t =
    let a,b = dest_binop `(+:)` t in
  let (_,a) = dest_comb a in
  let (_,b) = dest_comb b in
  let (_,b) = dest_comb b in
  let a = dest_numeral a in
  let b = dest_numeral b in
  let thm = if  (b <=/ a) then
    INT_ADD_NEGv2
  else INT_ADD_NEG in
  (ARITH_SIMP_CONV[thm]) t;; (*   (SIMP_CONV[thm;ARITH]) t;; *)


(* ------------------------------------------------------------------ *)
(*   Simplifies an arithmetic expression in floats                    *)
(*   A workhorse                                                      *)
(* ------------------------------------------------------------------ *)

let FLOAT_CONV =
              (ARITH_SIMP_CONV[FLOAT_MUL;FLOAT_SUB;FLOAT_ABS;FLOAT_POW;
              FLOAT_ADD_NN;FLOAT_ADD_NNv2;FLOAT_ADD_PP;FLOAT_ADD_PPv2;
              FLOAT_ADD_NP;FLOAT_ADD_PN;FLOAT_NEG;
              INT_NEG_NEG;INT_SUB;
              INT_ABS_NUM;INT_ABS_NEG_NUM;
              INT_MUL_LNEG;INT_MUL_RNEG;INT_NEG_MUL2;INT_OF_NUM_MUL;
              INT_OF_NUM_ADD;GSYM INT_NEG_ADD;INT_ADD_NEG_NUM;
              INT_OF_NUM_POW;INT_POW_ODD_NEG1;INT_POW_EVEN_NEG1;
              INT_ADD_NEG;INT_ADD_NEGv2 (* ; ARITH *)
              ]) ;;

add_test("FLOAT_CONV1",
  let f z =
    let (x,y) =  dest_eq z in
    let (u,v) =  dest_thm (FLOAT_CONV x) in
    (u=[]) && (z = v) in
  f `float (&:3) (&:0) = float (&:3) (&:0)` &&
  f `float (&:3) (&:3) = float (&:3) (&:3)` &&
  f `float (&:3) (&:0) +. (float (&:4) (&:0)) = (float (&:7) (&:0))` &&
  f `float (&:1 + (&:3)) (&:4) = float (&:4) (&:4)` &&
  f `float (&:3 - (&:7)) (&:0) = float (--:(&:4)) (&:0)` &&
  f `float (&:3) (&:4) *. (float (--: (&:2)) (&:3)) = float (--: (&:6))
                                                        (&:7)` &&
  f `--. (float (--: (&:3)) (&:0)) = float (&:3) (&:0)`
        );;

(* ------------------------------------------------------------------ *)
(*   Operations on interval. Preliminary stuff to deal with           *)
(*   chains of inequalities.                                          *)
(* ------------------------------------------------------------------ *)


let REAL_ADD_LE_SUBST_RHS = Miz3_inline.prove(
  `!a b c P. ((a <=. ((P b)) /\ (!x. (P x) =  x + (P (&. 0))) /\ (b <=. c)) ==> (a <=. (P c)))`,
("@binding:Jordan/float.ml:578:4:REAL_ADD_LE_SUBST_RHS:0", {miz|forall a b c P.
    a <= P b /\ (forall x. P x = x + P (&0)) /\ b <= c ==> a <= P c
proof
  let a b c be real;
  let P be real->real;
  b <= c ==> (forall x. P x = x + P (&0)) ==> a <= P b ==> a <= P c [sufficient]
  proof
    assume b <= c [hyp];
    assume forall x. P x = x + P (&0) [hyp2];
    assume a <= P b [hyp3];
    a <= b + P (&0) [fact] by (H_RULER ONCE_REWRITE_RULE [HYP_INT 1] (HYP_INT 0) THEN FIRST_ASSUM ACCEPT_TAC), hyp, hyp2, hyp3;
  qed by (ASM ONCE_REWRITE_TAC [] THEN ASM MESON_TAC [REAL_LE_RADD; REAL_LE_TRANS]), hyp, hyp2, hyp3, fact;
qed by REPEAT (TAUT_TAC `(b ==> a==> c) ==> (a /\ b ==> c)`), sufficient;
|miz}));;

let REAL_ADD_LE_SUBST_LHS = Miz3_inline.prove(
  `!a b c P. (((P(a) <=. b /\ (!x. (P x) =  x + (P (&. 0))) /\ (c <=. a)))
     ==> ((P c) <=. b))`,
("@binding:Jordan/float.ml:587:4:REAL_ADD_LE_SUBST_LHS:0", {miz|!a b c P.
    real_le (P a) b /\
    (!x. P x = real_add x (P (real_of_num 0))) /\
    real_le c a
    ==> real_le (P c) b [1]
proof
  !a c b P.
      real_le (P a) b /\
      (!x. P x = real_add x (P (real_of_num 0))) /\
      real_le c a
      ==> real_le (P c) b [2]
  proof
    let a c b be real;
    let P be real->real;
    real_le (P a) b
    ==> (!x. P x = real_add x (P (real_of_num 0)))
    ==> real_le c a
    ==> real_le (P c) b [3]
    proof
      assume real_le (P a) b [4];
      assume !x. P x = real_add x (P (real_of_num 0)) [5];
      assume real_le c a [6];
      real_le (real_add a (P (real_of_num 0))) b ==> real_le (P c) b [7]
      proof
        assume real_le (real_add a (P (real_of_num 0))) b [8];
        real_le (real_add c (P (real_of_num 0))) b [9]
          by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"; ""] (ASM MESON_TAC [REAL_LE_RADD; REAL_LE_TRANS]),6,5,4,8;
      qed
        by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""] 1 (ASM ONCE_REWRITE_TAC []),6,5,4,8,9;
    qed
      by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 1 (H_RULER ONCE_REWRITE_RULE [HYP_INT 1] (HYP_INT 0)),6,5,4,7;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REP_GEN_TAC),2;
|miz}));;
(*
let rec SPECL =
    function [] -> I |
    (a::b)  -> fun thm ->(SPECL b (SPEC a thm));;
*)
(*
  input:
    rel: b <=. c
    thm: a <=. P(b).

  output: a <=. P(c).

  condition: REAL_ARITH must be able to prove !x. P(x) = x+. P(&.0).
  condition: the term `a` must appear exactly once the lhs of the thm.
  *)

let IWRITE_REAL_LE_RHS rel thm =
  let bvar = genvar `:real` in
  let (bt,_) = dest_binop `(<=.)` (concl rel) in
  let sub = SUBS_CONV[ASSUME (mk_eq(bt,bvar))] in
  let rule = (fun th -> EQ_MP (sub (concl th)) th) in
  let (subrel,subthm) = (rule rel,rule thm) in
  let (a,p) = dest_binop `(<=.)` (concl subthm) in
  let (_,c) = dest_binop `(<=.)` (concl subrel) in
  let pfn = mk_abs (bvar,p) in
  let imp_th = BETA_RULE (SPECL [a;bvar;c;pfn] REAL_ADD_LE_SUBST_RHS) in
  let ppart =   REAL_ARITH
      (fst(dest_conj(snd(dest_conj(fst(dest_imp(concl imp_th))))))) in
  let prethm = MATCH_MP imp_th (CONJ subthm (CONJ ppart subrel)) in
  let prethm2 = SPEC bt (GEN bvar (DISCH
       (find (fun x -> try(bvar = rhs x) with failure -> false) (hyp prethm)) prethm)) in
  MATCH_MP prethm2 (REFL bt);;

(*
  input:
    rel: c <=. a
    thm: P a <=. b

  output: P c <=. b

  condition: REAL_ARITH must be able to prove !x. P(x) = x+. P(&.0).
  condition: the term `a` must appear exactly once the lhs of the thm.
  *)

let IWRITE_REAL_LE_LHS rel thm =
  let avar = genvar `:real` in
  let (_,at) = dest_binop `(<=.)` (concl rel) in
  let sub = SUBS_CONV[ASSUME (mk_eq(at,avar))] in
  let rule = (fun th -> EQ_MP (sub (concl th)) th) in
  let (subrel,subthm) = (rule rel,rule thm) in
  let (p,b) = dest_binop `(<=.)` (concl subthm) in
  let (c,_) = dest_binop `(<=.)` (concl subrel) in
  let pfn = mk_abs (avar,p) in
  let imp_th = BETA_RULE (SPECL [avar;b;c;pfn] REAL_ADD_LE_SUBST_LHS) in
  let ppart =   REAL_ARITH
      (fst(dest_conj(snd(dest_conj(fst(dest_imp(concl imp_th))))))) in
  let prethm = MATCH_MP imp_th (CONJ subthm (CONJ ppart subrel)) in
  let prethm2 = SPEC at (GEN avar (DISCH
       (find (fun x -> try(avar = rhs x) with failure -> false) (hyp prethm)) prethm)) in
  MATCH_MP prethm2 (REFL at);;

(* ------------------------------------------------------------------ *)
(*   INTERVAL ADD, NEG, SUBTRACT                                      *)
(* ------------------------------------------------------------------ *)


let INTERVAL_ADD = Miz3_inline.prove(
   `!x f ex y g ey. interval x f ex /\ interval y g ey ==>
                         interval (x +. y) (f +. g) (ex +. ey)`,
("@binding:Jordan/float.ml:661:4:INTERVAL_ADD:0", {miz|forall x f ex y g ey.
    interval x f ex /\ interval y g ey
    ==> interval (x + y) (f + g) (ex + ey) by EVERY
  [REPEAT GEN_TAC;
  TAUT_TAC (parse_term "(A==>B==>C)==>(A/\\ B ==> C)");
  REWRITE_TAC [interval];
  REWRITE_TAC
    [prove
       ((parse_term "(x+.y) -. (f+.g) = (x-.f) +. (y-.g)"), REAL_ARITH_TAC)];
  ABBREV_TAC (parse_term "a = x-.f");
  ABBREV_TAC (parse_term "b = y-.g");
  ASSUME_TAC
    (SPEC (parse_term "b:real") (SPEC (parse_term "a:real") ABS_TRIANGLE));
  UNDISCH_EL_TAC 0;
  ABBREV_TAC (parse_term "a':real = abs a");
  ABBREV_TAC (parse_term "b':real = abs b");
  REPEAT DISCH_TAC;
  H_VAL2 IWRITE_REAL_LE_RHS (HYP_INT 0) (HYP_INT 2);
  H_VAL2 IWRITE_REAL_LE_RHS (HYP_INT 2) (HYP_INT 0);
  ASM_REWRITE_TAC []];
|miz}));;

let INTERVAL_NEG = Miz3_inline.prove(
  `!x f ex. interval x f ex = interval (--. x) (--. f) ex`,
("@binding:Jordan/float.ml:680:4:INTERVAL_NEG:0", {miz|forall x f ex. interval x f ex <=> interval (--x) (--f) ex by REWRITE_TAC
  [interval;
  REAL_ABS_NEG;
  REAL_ARITH (parse_term "!x y. -- x -. (-- y) = --. (x -. y)")];
|miz}));;

let INTERVAL_NEG2 = Miz3_inline.prove(
  `!x f ex. interval (--. x) f ex = interval x (--. f) ex`,
 ("@binding:Jordan/float.ml:684:4:INTERVAL_NEG2:0", {miz|forall x f ex. interval (--x) f ex <=> interval x (--f) ex by REWRITE_TAC
  [interval;
  REAL_ABS_NEG;
  REAL_ARITH (parse_term "!x y. -- x -. y = --. (x -. (--. y))")];
|miz}));;


let INTERVAL_SUB = Miz3_inline.prove(
   `!x f ex y g ey. interval x f ex /\ interval y g ey ==> interval (x -. y) (f -. g) (ex +. ey)`,
("@binding:Jordan/float.ml:689:4:INTERVAL_SUB:0", {miz|!(x:real) (f:real) (ex:real) (y:real) (g:real) (ey:real).
    (interval:real->real->real->bool) (x:real) (f:real) (ex:real) /\
    (interval:real->real->real->bool) (y:real) (g:real) (ey:real)
    ==> (interval:real->real->real->bool)
        ((real_sub:real->real->real) (x:real) (y:real))
        ((real_sub:real->real->real) (f:real) (g:real))
        ((real_add:real->real->real) (ex:real) (ey:real)) [1]
proof
  !(x:real) (y:real) (f:real) (g:real) (ex:real) (ey:real).
      (interval:real->real->real->bool) (x:real) (f:real) (ex:real)
      ==> (interval:real->real->real->bool) (y:real) (g:real) (ey:real)
      ==> (interval:real->real->real->bool)
          ((real_add:real->real->real) (x:real)
          ((real_neg:real->real) (y:real)))
          ((real_add:real->real->real) (f:real)
          ((real_neg:real->real) (g:real)))
          ((real_add:real->real->real) (ex:real) (ey:real)) [2]
  proof
    let x y f g ex ey be real;
    assume (interval:real->real->real->bool) (x:real) (f:real)
           (ex:real) [3];
    assume (interval:real->real->real->bool) (y:real) (g:real)
           (ey:real) [4];
    (interval:real->real->real->bool) ((real_neg:real->real) (y:real))
    ((real_neg:real->real) (g:real))
    (ey:real)
    ==> (interval:real->real->real->bool)
        ((real_add:real->real->real) (x:real)
        ((real_neg:real->real) (y:real)))
        ((real_add:real->real->real) (f:real)
        ((real_neg:real->real) (g:real)))
        ((real_add:real->real->real) (ex:real) (ey:real)) [5]
    proof
      assume (interval:real->real->real->bool)
             ((real_neg:real->real) (y:real))
             ((real_neg:real->real) (g:real))
             (ey:real) [6];
    qed
      by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"; ""] (ASM MESON_TAC [INTERVAL_ADD]),4,3,6;
  qed
    by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (H_RULER ONCE_REWRITE_RULE [THM INTERVAL_NEG] (HYP_INT 1)),4,3,5;
  !(x:real) (f:real) (ex:real) (y:real) (g:real) (ey:real).
      (interval:real->real->real->bool) (x:real) (f:real) (ex:real) /\
      (interval:real->real->real->bool) (y:real) (g:real) (ey:real)
      ==> (interval:real->real->real->bool)
          ((real_add:real->real->real) (x:real)
          ((real_neg:real->real) (y:real)))
          ((real_add:real->real->real) (f:real)
          ((real_neg:real->real) (g:real)))
          ((real_add:real->real->real) (ex:real) (ey:real)) [7]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_sub]),7;
|miz}));;

(* ------------------------------------------------------------------ *)
(*   INTERVAL MULTIPLICATION                                          *)
(* ------------------------------------------------------------------ *)


let REAL_PROP_LE_LABS = Miz3_inline.prove(
  `!x y z. (y <=. z) ==> ((abs x)* y <=. (abs x) *z)`,("@binding:Jordan/float.ml:701:4:REAL_PROP_LE_LABS:0", {miz|forall x y z. y <= z ==> abs x * y <= abs x * z by SIMP_TAC [REAL_LE_LMUL_IMP; ABS_POS];
|miz}));;

(* renamed from REAL_LE_ABS_RMUL *)
let REAL_PROP_LE_RABS = Miz3_inline.prove(
  `!x y z. (y <=. z) ==> ( y * (abs x) <=. z *(abs x))`,("@binding:Jordan/float.ml:705:4:REAL_PROP_LE_RABS:0", {miz|forall x y z. y <= z ==> y * abs x <= z * abs x by SIMP_TAC [REAL_LE_RMUL_IMP; ABS_POS];
|miz}));;

let REAL_LE_ABS_MUL = Miz3_inline.prove(
  `!x y z w. (( x <=. y) /\ (abs z <=. w)) ==> (x*.w <=. y*.w) `,
("@binding:Jordan/float.ml:708:4:REAL_LE_ABS_MUL:0", {miz|!(x:real) (y:real) (z:real) (w:real).
    (real_le:real->real->bool) (x:real) (y:real) /\
    (real_le:real->real->bool) ((real_abs:real->real) (z:real))
    (w:real)
    ==> (real_le:real->real->bool)
        ((real_mul:real->real->real) (x:real) (w:real))
        ((real_mul:real->real->real) (y:real) (w:real)) [1]
proof
  !(z:real) (x:real) (y:real) (w:real).
      (real_le:real->real->bool) (x:real) (y:real)
      ==> (real_le:real->real->bool) ((real_abs:real->real) (z:real))
          (w:real)
      ==> (real_le:real->real->bool)
          ((real_mul:real->real->real) (x:real) (w:real))
          ((real_mul:real->real->real) (y:real) (w:real)) [2]
  proof
    let z x y w be real;
    assume (real_le:real->real->bool) (x:real) (y:real) [3];
    assume (real_le:real->real->bool) ((real_abs:real->real) (z:real))
           (w:real) [4];
    ((real_le:real->real->bool) ((real_abs:real->real) (z:real))
     (w:real)
     ==> (real_le:real->real->bool) ((real_of_num:num->real)0) (w:real))
    ==> (real_le:real->real->bool)
        ((real_mul:real->real->real) (x:real) (w:real))
        ((real_mul:real->real->real) (y:real) (w:real)) [5]
    proof
      assume (real_le:real->real->bool) ((real_abs:real->real) (z:real))
             (w:real)
             ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
               (w:real) [6];
    qed
      by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"; ""] (ASM MESON_TAC [REAL_LE_RMUL_IMP]),4,3,6;
  qed
    by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (ASSUME_TAC (REAL_ARITH (parse_term "abs z <=. w ==> (&.0) <=. w"))),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),2;
|miz}));;

let INTERVAL_MUL = Miz3_inline.prove(
  `!x f ex y g ey. (interval x f ex) /\ (interval y g ey) ==>
         (interval (x *. y) (f *. g) (abs(f)*.ey +. ex*. abs(g) +. ex*.ey))`,
("@binding:Jordan/float.ml:714:4:INTERVAL_MUL:0", {miz|!(x:real) (f:real) (ex:real) (y:real) 
    (g:real) (ey:real).
    (interval:real->real->real->bool) (x:real) (f:real) (ex:real) /\
    (interval:real->real->real->bool) (y:real) (g:real) (ey:real)
    ==> (interval:real->real->real->bool)
        ((real_mul:real->real->real) (x:real) (y:real))
        ((real_mul:real->real->real) (f:real) (g:real))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((real_abs:real->real) (f:real))
         (ey:real))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (ex:real)
         ((real_abs:real->real) (g:real)))
        ((real_mul:real->real->real) (ex:real) (ey:real)))) [1]
proof
  !(x:real) (y:real) (f:real) (g:real) 
      (ex:real) (ey:real).
      (interval:real->real->real->bool) (x:real) (f:real) (ex:real) /\
      (interval:real->real->real->bool) (y:real) (g:real) (ey:real)
      ==> (interval:real->real->real->bool)
          ((real_mul:real->real->real) (x:real) (y:real))
          ((real_mul:real->real->real) (f:real) (g:real))
          ((real_add:real->real->real)
           ((real_mul:real->real->real)
            ((real_abs:real->real) (f:real))
           (ey:real))
          ((real_add:real->real->real)
           ((real_mul:real->real->real) (ex:real)
           ((real_abs:real->real) (g:real)))
          ((real_mul:real->real->real) (ex:real) (ey:real)))) [2]
  proof
    let x y f g ex ey be real;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (x:real) (f:real)))
    (ex:real)
    ==> (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) (y:real) (g:real)))
        (ey:real)
    ==> (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (f:real)
         ((real_sub:real->real->real) (y:real) (g:real)))
        ((real_add:real->real->real)
         ((real_mul:real->real->real)
          ((real_sub:real->real->real) (x:real) (f:real))
         (g:real))
        ((real_mul:real->real->real)
         ((real_sub:real->real->real) (x:real) (f:real))
        ((real_sub:real->real->real) (y:real) (g:real))))))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((real_abs:real->real) (f:real))
         (ey:real))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (ex:real)
         ((real_abs:real->real) (g:real)))
        ((real_mul:real->real->real) (ex:real) (ey:real)))) [3]
    proof
      assume (real_le:real->real->bool)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (x:real) (f:real)))
             (ex:real) [4];
      assume (real_le:real->real->bool)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (y:real) (g:real)))
             (ey:real) [5];
      (real_le:real->real->bool)
      ((real_abs:real->real)
      ((real_add:real->real->real)
       ((real_mul:real->real->real) (f:real)
       ((real_sub:real->real->real) (y:real) (g:real)))
      ((real_add:real->real->real)
       ((real_mul:real->real->real)
        ((real_sub:real->real->real) (x:real) (f:real))
       (g:real))
      ((real_mul:real->real->real)
       ((real_sub:real->real->real) (x:real) (f:real))
      ((real_sub:real->real->real) (y:real) (g:real))))))
      ((real_add:real->real->real)
       ((real_abs:real->real)
       ((real_mul:real->real->real) (f:real)
       ((real_sub:real->real->real) (y:real) (g:real))))
      ((real_abs:real->real)
      ((real_add:real->real->real)
       ((real_mul:real->real->real)
        ((real_sub:real->real->real) (x:real) (f:real))
       (g:real))
      ((real_mul:real->real->real)
       ((real_sub:real->real->real) (x:real) (f:real))
      ((real_sub:real->real->real) (y:real) (g:real))))))
      ==> (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_add:real->real->real)
           ((real_mul:real->real->real) (f:real)
           ((real_sub:real->real->real) (y:real) (g:real)))
          ((real_add:real->real->real)
           ((real_mul:real->real->real)
            ((real_sub:real->real->real) (x:real) (f:real))
           (g:real))
          ((real_mul:real->real->real)
           ((real_sub:real->real->real) (x:real) (f:real))
          ((real_sub:real->real->real) (y:real) (g:real))))))
          ((real_add:real->real->real)
           ((real_mul:real->real->real)
            ((real_abs:real->real) (f:real))
           (ey:real))
          ((real_add:real->real->real)
           ((real_mul:real->real->real) (ex:real)
           ((real_abs:real->real) (g:real)))
          ((real_mul:real->real->real) (ex:real) (ey:real)))) [6]
      proof
        assume (real_le:real->real->bool)
               ((real_abs:real->real)
               ((real_add:real->real->real)
                ((real_mul:real->real->real) (f:real)
                ((real_sub:real->real->real) (y:real) (g:real)))
               ((real_add:real->real->real)
                ((real_mul:real->real->real)
                 ((real_sub:real->real->real) (x:real) (f:real))
                (g:real))
               ((real_mul:real->real->real)
                ((real_sub:real->real->real) (x:real) (f:real))
               ((real_sub:real->real->real) (y:real) (g:real))))))
               ((real_add:real->real->real)
                ((real_abs:real->real)
                ((real_mul:real->real->real) (f:real)
                ((real_sub:real->real->real) (y:real) (g:real))))
               ((real_abs:real->real)
               ((real_add:real->real->real)
                ((real_mul:real->real->real)
                 ((real_sub:real->real->real) (x:real) (f:real))
                (g:real))
               ((real_mul:real->real->real)
                ((real_sub:real->real->real) (x:real) (f:real))
               ((real_sub:real->real->real) (y:real) (g:real)))))) [7];
        (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real)
          ((real_sub:real->real->real) (x:real) (f:real))
         (g:real))
        ((real_mul:real->real->real)
         ((real_sub:real->real->real) (x:real) (f:real))
        ((real_sub:real->real->real) (y:real) (g:real)))))
        ((real_add:real->real->real)
         ((real_abs:real->real)
         ((real_mul:real->real->real)
          ((real_sub:real->real->real) (x:real) (f:real))
         (g:real)))
        ((real_abs:real->real)
        ((real_mul:real->real->real)
         ((real_sub:real->real->real) (x:real) (f:real))
        ((real_sub:real->real->real) (y:real) (g:real)))))
        ==> (real_le:real->real->bool)
            ((real_abs:real->real)
            ((real_add:real->real->real)
             ((real_mul:real->real->real) (f:real)
             ((real_sub:real->real->real) (y:real) (g:real)))
            ((real_add:real->real->real)
             ((real_mul:real->real->real)
              ((real_sub:real->real->real) (x:real) (f:real))
             (g:real))
            ((real_mul:real->real->real)
             ((real_sub:real->real->real) (x:real) (f:real))
            ((real_sub:real->real->real) (y:real) (g:real))))))
            ((real_add:real->real->real)
             ((real_mul:real->real->real)
              ((real_abs:real->real) (f:real))
             (ey:real))
            ((real_add:real->real->real)
             ((real_mul:real->real->real) (ex:real)
             ((real_abs:real->real) (g:real)))
            ((real_mul:real->real->real) (ex:real) (ey:real)))) [8]
        proof
          assume (real_le:real->real->bool)
                 ((real_abs:real->real)
                 ((real_add:real->real->real)
                  ((real_mul:real->real->real)
                   ((real_sub:real->real->real) (x:real) (f:real))
                  (g:real))
                 ((real_mul:real->real->real)
                  ((real_sub:real->real->real) (x:real) (f:real))
                 ((real_sub:real->real->real) (y:real) (g:real)))))
                 ((real_add:real->real->real)
                  ((real_abs:real->real)
                  ((real_mul:real->real->real)
                   ((real_sub:real->real->real) (x:real) (f:real))
                  (g:real)))
                 ((real_abs:real->real)
                 ((real_mul:real->real->real)
                  ((real_sub:real->real->real) (x:real) (f:real))
                 ((real_sub:real->real->real) (y:real) (g:real))))) [9];
          (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_add:real->real->real)
           ((real_mul:real->real->real) (f:real)
           ((real_sub:real->real->real) (y:real) (g:real)))
          ((real_add:real->real->real)
           ((real_mul:real->real->real)
            ((real_sub:real->real->real) (x:real) (f:real))
           (g:real))
          ((real_mul:real->real->real)
           ((real_sub:real->real->real) (x:real) (f:real))
          ((real_sub:real->real->real) (y:real) (g:real))))))
          ((real_add:real->real->real)
           ((real_abs:real->real)
           ((real_mul:real->real->real) (f:real)
           ((real_sub:real->real->real) (y:real) (g:real))))
          ((real_add:real->real->real)
           ((real_abs:real->real)
           ((real_mul:real->real->real)
            ((real_sub:real->real->real) (x:real) (f:real))
           (g:real)))
          ((real_abs:real->real)
          ((real_mul:real->real->real)
           ((real_sub:real->real->real) (x:real) (f:real))
          ((real_sub:real->real->real) (y:real) (g:real))))))
          ==> (real_le:real->real->bool)
              ((real_abs:real->real)
              ((real_add:real->real->real)
               ((real_mul:real->real->real) (f:real)
               ((real_sub:real->real->real) (y:real) (g:real)))
              ((real_add:real->real->real)
               ((real_mul:real->real->real)
                ((real_sub:real->real->real) (x:real) (f:real))
               (g:real))
              ((real_mul:real->real->real)
               ((real_sub:real->real->real) (x:real) (f:real))
              ((real_sub:real->real->real) (y:real) (g:real))))))
              ((real_add:real->real->real)
               ((real_mul:real->real->real)
                ((real_abs:real->real) (f:real))
               (ey:real))
              ((real_add:real->real->real)
               ((real_mul:real->real->real) (ex:real)
               ((real_abs:real->real) (g:real)))
              ((real_mul:real->real->real) (ex:real) (ey:real)))) [10]
          proof
            assume (real_le:real->real->bool)
                   ((real_abs:real->real)
                   ((real_add:real->real->real)
                    ((real_mul:real->real->real) (f:real)
                    ((real_sub:real->real->real) (y:real) (g:real)))
                   ((real_add:real->real->real)
                    ((real_mul:real->real->real)
                     ((real_sub:real->real->real) (x:real) (f:real))
                    (g:real))
                   ((real_mul:real->real->real)
                    ((real_sub:real->real->real) (x:real) (f:real))
                   ((real_sub:real->real->real) (y:real) (g:real))))))
                   ((real_add:real->real->real)
                    ((real_abs:real->real)
                    ((real_mul:real->real->real) (f:real)
                    ((real_sub:real->real->real) (y:real) (g:real))))
                   ((real_add:real->real->real)
                    ((real_abs:real->real)
                    ((real_mul:real->real->real)
                     ((real_sub:real->real->real) (x:real) (f:real))
                    (g:real)))
                   ((real_abs:real->real)
                   ((real_mul:real->real->real)
                    ((real_sub:real->real->real) (x:real) (f:real))
                   ((real_sub:real->real->real) (y:real) (g:real)))))) [11];
            (real_le:real->real->bool)
            ((real_abs:real->real)
            ((real_add:real->real->real)
             ((real_mul:real->real->real) (f:real)
             ((real_sub:real->real->real) (y:real) (g:real)))
            ((real_add:real->real->real)
             ((real_mul:real->real->real)
              ((real_sub:real->real->real) (x:real) (f:real))
             (g:real))
            ((real_mul:real->real->real)
             ((real_sub:real->real->real) (x:real) (f:real))
            ((real_sub:real->real->real) (y:real) (g:real))))))
            ((real_add:real->real->real)
             ((real_mul:real->real->real)
              ((real_abs:real->real) (f:real))
             ((real_abs:real->real)
             ((real_sub:real->real->real) (y:real) (g:real))))
            ((real_add:real->real->real)
             ((real_mul:real->real->real)
              ((real_abs:real->real)
              ((real_sub:real->real->real) (x:real) (f:real)))
             ((real_abs:real->real) (g:real)))
            ((real_mul:real->real->real)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (x:real) (f:real)))
            ((real_abs:real->real)
            ((real_sub:real->real->real) (y:real) (g:real))))))
            ==> (real_le:real->real->bool)
                ((real_abs:real->real)
                ((real_add:real->real->real)
                 ((real_mul:real->real->real) (f:real)
                 ((real_sub:real->real->real) (y:real) (g:real)))
                ((real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_sub:real->real->real) (x:real) (f:real))
                 (g:real))
                ((real_mul:real->real->real)
                 ((real_sub:real->real->real) (x:real) (f:real))
                ((real_sub:real->real->real) (y:real) (g:real))))))
                ((real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_abs:real->real) (f:real))
                 (ey:real))
                ((real_add:real->real->real)
                 ((real_mul:real->real->real) (ex:real)
                 ((real_abs:real->real) (g:real)))
                ((real_mul:real->real->real) (ex:real) (ey:real)))) [12]
            proof
              assume (real_le:real->real->bool)
                     ((real_abs:real->real)
                     ((real_add:real->real->real)
                      ((real_mul:real->real->real) (f:real)
                      ((real_sub:real->real->real) (y:real) (g:real)))
                     ((real_add:real->real->real)
                      ((real_mul:real->real->real)
                       ((real_sub:real->real->real) (x:real) (f:real))
                      (g:real))
                     ((real_mul:real->real->real)
                      ((real_sub:real->real->real) (x:real) (f:real))
                     ((real_sub:real->real->real) (y:real) (g:real))))))
                     ((real_add:real->real->real)
                      ((real_mul:real->real->real)
                       ((real_abs:real->real) (f:real))
                      ((real_abs:real->real)
                      ((real_sub:real->real->real) (y:real) (g:real))))
                     ((real_add:real->real->real)
                      ((real_mul:real->real->real)
                       ((real_abs:real->real)
                       ((real_sub:real->real->real) (x:real) (f:real)))
                      ((real_abs:real->real) (g:real)))
                     ((real_mul:real->real->real)
                      ((real_abs:real->real)
                      ((real_sub:real->real->real) (x:real) (f:real)))
                     ((real_abs:real->real)
                     ((real_sub:real->real->real) (y:real) (g:real)))))) [13];
              (real_le:real->real->bool)
              ((real_mul:real->real->real)
               ((real_abs:real->real)
               ((real_sub:real->real->real) (x:real) (f:real)))
              ((real_abs:real->real) (g:real)))
              ((real_mul:real->real->real) (ex:real)
              ((real_abs:real->real) (g:real)))
              ==> (real_le:real->real->bool)
                  ((real_abs:real->real)
                  ((real_add:real->real->real)
                   ((real_mul:real->real->real) (f:real)
                   ((real_sub:real->real->real) (y:real) (g:real)))
                  ((real_add:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_sub:real->real->real) (x:real) (f:real))
                   (g:real))
                  ((real_mul:real->real->real)
                   ((real_sub:real->real->real) (x:real) (f:real))
                  ((real_sub:real->real->real) (y:real) (g:real))))))
                  ((real_add:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_abs:real->real) (f:real))
                   (ey:real))
                  ((real_add:real->real->real)
                   ((real_mul:real->real->real) (ex:real)
                   ((real_abs:real->real) (g:real)))
                  ((real_mul:real->real->real) (ex:real) (ey:real)))) [14]
              proof
                assume (real_le:real->real->bool)
                       ((real_mul:real->real->real)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real) (x:real) (f:real)))
                       ((real_abs:real->real) (g:real)))
                       ((real_mul:real->real->real) (ex:real)
                       ((real_abs:real->real) (g:real))) [15];
                (real_le:real->real->bool)
                ((real_abs:real->real)
                ((real_add:real->real->real)
                 ((real_mul:real->real->real) (f:real)
                 ((real_sub:real->real->real) (y:real) (g:real)))
                ((real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_sub:real->real->real) (x:real) (f:real))
                 (g:real))
                ((real_mul:real->real->real)
                 ((real_sub:real->real->real) (x:real) (f:real))
                ((real_sub:real->real->real) (y:real) (g:real))))))
                ((real_add:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_abs:real->real) (f:real))
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (y:real) (g:real))))
                ((real_add:real->real->real)
                 ((real_mul:real->real->real) (ex:real)
                 ((real_abs:real->real) (g:real)))
                ((real_mul:real->real->real)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real) (x:real) (f:real)))
                ((real_abs:real->real)
                ((real_sub:real->real->real) (y:real) (g:real))))))
                ==> (real_le:real->real->bool)
                    ((real_abs:real->real)
                    ((real_add:real->real->real)
                     ((real_mul:real->real->real) (f:real)
                     ((real_sub:real->real->real) (y:real) (g:real)))
                    ((real_add:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_sub:real->real->real) (x:real) (f:real))
                     (g:real))
                    ((real_mul:real->real->real)
                     ((real_sub:real->real->real) (x:real) (f:real))
                    ((real_sub:real->real->real) (y:real) (g:real))))))
                    ((real_add:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_abs:real->real) (f:real))
                     (ey:real))
                    ((real_add:real->real->real)
                     ((real_mul:real->real->real) (ex:real)
                     ((real_abs:real->real) (g:real)))
                    ((real_mul:real->real->real) (ex:real) (ey:real)))) [16]
                proof
                  assume (real_le:real->real->bool)
                         ((real_abs:real->real)
                         ((real_add:real->real->real)
                          ((real_mul:real->real->real) (f:real)
                          ((real_sub:real->real->real) (y:real)
                          (g:real)))
                         ((real_add:real->real->real)
                          ((real_mul:real->real->real)
                           ((real_sub:real->real->real) (x:real)
                           (f:real))
                          (g:real))
                         ((real_mul:real->real->real)
                          ((real_sub:real->real->real) (x:real)
                          (f:real))
                         ((real_sub:real->real->real) (y:real)
                         (g:real))))))
                         ((real_add:real->real->real)
                          ((real_mul:real->real->real)
                           ((real_abs:real->real) (f:real))
                          ((real_abs:real->real)
                          ((real_sub:real->real->real) (y:real)
                          (g:real))))
                         ((real_add:real->real->real)
                          ((real_mul:real->real->real) (ex:real)
                          ((real_abs:real->real) (g:real)))
                         ((real_mul:real->real->real)
                          ((real_abs:real->real)
                          ((real_sub:real->real->real) (x:real)
                          (f:real)))
                         ((real_abs:real->real)
                         ((real_sub:real->real->real) (y:real)
                         (g:real)))))) [17];
                  (real_le:real->real->bool)
                  ((real_mul:real->real->real)
                   ((real_abs:real->real) (f:real))
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) (y:real) (g:real))))
                  ((real_mul:real->real->real)
                   ((real_abs:real->real) (f:real))
                  (ey:real))
                  ==> (real_le:real->real->bool)
                      ((real_abs:real->real)
                      ((real_add:real->real->real)
                       ((real_mul:real->real->real) (f:real)
                       ((real_sub:real->real->real) (y:real) (g:real)))
                      ((real_add:real->real->real)
                       ((real_mul:real->real->real)
                        ((real_sub:real->real->real) (x:real) (f:real))
                       (g:real))
                      ((real_mul:real->real->real)
                       ((real_sub:real->real->real) (x:real) (f:real))
                      ((real_sub:real->real->real) (y:real) (g:real))))))
                      ((real_add:real->real->real)
                       ((real_mul:real->real->real)
                        ((real_abs:real->real) (f:real))
                       (ey:real))
                      ((real_add:real->real->real)
                       ((real_mul:real->real->real) (ex:real)
                       ((real_abs:real->real) (g:real)))
                      ((real_mul:real->real->real) (ex:real) (ey:real)))) [18]
                  proof
                    assume (real_le:real->real->bool)
                           ((real_mul:real->real->real)
                            ((real_abs:real->real) (f:real))
                           ((real_abs:real->real)
                           ((real_sub:real->real->real) (y:real)
                           (g:real))))
                           ((real_mul:real->real->real)
                            ((real_abs:real->real) (f:real))
                           (ey:real)) [19];
                    (real_le:real->real->bool)
                    ((real_abs:real->real)
                    ((real_add:real->real->real)
                     ((real_mul:real->real->real) (f:real)
                     ((real_sub:real->real->real) (y:real) (g:real)))
                    ((real_add:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_sub:real->real->real) (x:real) (f:real))
                     (g:real))
                    ((real_mul:real->real->real)
                     ((real_sub:real->real->real) (x:real) (f:real))
                    ((real_sub:real->real->real) (y:real) (g:real))))))
                    ((real_add:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_abs:real->real) (f:real))
                     (ey:real))
                    ((real_add:real->real->real)
                     ((real_mul:real->real->real) (ex:real)
                     ((real_abs:real->real) (g:real)))
                    ((real_mul:real->real->real)
                     ((real_abs:real->real)
                     ((real_sub:real->real->real) (x:real) (f:real)))
                    ((real_abs:real->real)
                    ((real_sub:real->real->real) (y:real) (g:real))))))
                    ==> (real_le:real->real->bool)
                        ((real_abs:real->real)
                        ((real_add:real->real->real)
                         ((real_mul:real->real->real) (f:real)
                         ((real_sub:real->real->real) (y:real)
                         (g:real)))
                        ((real_add:real->real->real)
                         ((real_mul:real->real->real)
                          ((real_sub:real->real->real) (x:real)
                          (f:real))
                         (g:real))
                        ((real_mul:real->real->real)
                         ((real_sub:real->real->real) (x:real)
                         (f:real))
                        ((real_sub:real->real->real) (y:real) (g:real))))))
                        ((real_add:real->real->real)
                         ((real_mul:real->real->real)
                          ((real_abs:real->real) (f:real))
                         (ey:real))
                        ((real_add:real->real->real)
                         ((real_mul:real->real->real) (ex:real)
                         ((real_abs:real->real) (g:real)))
                        ((real_mul:real->real->real) (ex:real)
                        (ey:real)))) [20]
                    proof
                      assume (real_le:real->real->bool)
                             ((real_abs:real->real)
                             ((real_add:real->real->real)
                              ((real_mul:real->real->real) (f:real)
                              ((real_sub:real->real->real) (y:real)
                              (g:real)))
                             ((real_add:real->real->real)
                              ((real_mul:real->real->real)
                               ((real_sub:real->real->real) (x:real)
                               (f:real))
                              (g:real))
                             ((real_mul:real->real->real)
                              ((real_sub:real->real->real) (x:real)
                              (f:real))
                             ((real_sub:real->real->real) (y:real)
                             (g:real))))))
                             ((real_add:real->real->real)
                              ((real_mul:real->real->real)
                               ((real_abs:real->real) (f:real))
                              (ey:real))
                             ((real_add:real->real->real)
                              ((real_mul:real->real->real) (ex:real)
                              ((real_abs:real->real) (g:real)))
                             ((real_mul:real->real->real)
                              ((real_abs:real->real)
                              ((real_sub:real->real->real) (x:real)
                              (f:real)))
                             ((real_abs:real->real)
                             ((real_sub:real->real->real) (y:real)
                             (g:real)))))) [21];
                      (real_le:real->real->bool)
                      ((real_mul:real->real->real)
                       ((real_abs:real->real)
                       ((real_sub:real->real->real) (x:real) (f:real)))
                      ((real_abs:real->real)
                      ((real_sub:real->real->real) (y:real) (g:real))))
                      ((real_mul:real->real->real)
                       ((real_abs:real->real)
                       ((real_sub:real->real->real) (x:real) (f:real)))
                      (ey:real))
                      ==> (real_le:real->real->bool)
                          ((real_abs:real->real)
                          ((real_add:real->real->real)
                           ((real_mul:real->real->real) (f:real)
                           ((real_sub:real->real->real) (y:real)
                           (g:real)))
                          ((real_add:real->real->real)
                           ((real_mul:real->real->real)
                            ((real_sub:real->real->real) (x:real)
                            (f:real))
                           (g:real))
                          ((real_mul:real->real->real)
                           ((real_sub:real->real->real) (x:real)
                           (f:real))
                          ((real_sub:real->real->real) (y:real)
                          (g:real))))))
                          ((real_add:real->real->real)
                           ((real_mul:real->real->real)
                            ((real_abs:real->real) (f:real))
                           (ey:real))
                          ((real_add:real->real->real)
                           ((real_mul:real->real->real) (ex:real)
                           ((real_abs:real->real) (g:real)))
                          ((real_mul:real->real->real) (ex:real)
                          (ey:real)))) [22]
                      proof
                        assume (real_le:real->real->bool)
                               ((real_mul:real->real->real)
                                ((real_abs:real->real)
                                ((real_sub:real->real->real) (x:real)
                                (f:real)))
                               ((real_abs:real->real)
                               ((real_sub:real->real->real) (y:real)
                               (g:real))))
                               ((real_mul:real->real->real)
                                ((real_abs:real->real)
                                ((real_sub:real->real->real) (x:real)
                                (f:real)))
                               (ey:real)) [23];
                        (real_le:real->real->bool)
                        ((real_abs:real->real)
                        ((real_add:real->real->real)
                         ((real_mul:real->real->real) (f:real)
                         ((real_sub:real->real->real) (y:real)
                         (g:real)))
                        ((real_add:real->real->real)
                         ((real_mul:real->real->real)
                          ((real_sub:real->real->real) (x:real)
                          (f:real))
                         (g:real))
                        ((real_mul:real->real->real)
                         ((real_sub:real->real->real) (x:real)
                         (f:real))
                        ((real_sub:real->real->real) (y:real) (g:real))))))
                        ((real_add:real->real->real)
                         ((real_mul:real->real->real)
                          ((real_abs:real->real) (f:real))
                         (ey:real))
                        ((real_add:real->real->real)
                         ((real_mul:real->real->real) (ex:real)
                         ((real_abs:real->real) (g:real)))
                        ((real_mul:real->real->real)
                         ((real_abs:real->real)
                         ((real_sub:real->real->real) (x:real)
                         (f:real)))
                        (ey:real))))
                        ==> (real_le:real->real->bool)
                            ((real_abs:real->real)
                            ((real_add:real->real->real)
                             ((real_mul:real->real->real) (f:real)
                             ((real_sub:real->real->real) (y:real)
                             (g:real)))
                            ((real_add:real->real->real)
                             ((real_mul:real->real->real)
                              ((real_sub:real->real->real) (x:real)
                              (f:real))
                             (g:real))
                            ((real_mul:real->real->real)
                             ((real_sub:real->real->real) (x:real)
                             (f:real))
                            ((real_sub:real->real->real) (y:real)
                            (g:real))))))
                            ((real_add:real->real->real)
                             ((real_mul:real->real->real)
                              ((real_abs:real->real) (f:real))
                             (ey:real))
                            ((real_add:real->real->real)
                             ((real_mul:real->real->real) (ex:real)
                             ((real_abs:real->real) (g:real)))
                            ((real_mul:real->real->real) (ex:real)
                            (ey:real)))) [24]
                        proof
                          assume (real_le:real->real->bool)
                                 ((real_abs:real->real)
                                 ((real_add:real->real->real)
                                  ((real_mul:real->real->real) (f:real)
                                  ((real_sub:real->real->real) (y:real)
                                  (g:real)))
                                 ((real_add:real->real->real)
                                  ((real_mul:real->real->real)
                                   ((real_sub:real->real->real)
                                    (x:real)
                                   (f:real))
                                  (g:real))
                                 ((real_mul:real->real->real)
                                  ((real_sub:real->real->real) (x:real)
                                  (f:real))
                                 ((real_sub:real->real->real) (y:real)
                                 (g:real))))))
                                 ((real_add:real->real->real)
                                  ((real_mul:real->real->real)
                                   ((real_abs:real->real) (f:real))
                                  (ey:real))
                                 ((real_add:real->real->real)
                                  ((real_mul:real->real->real)
                                   (ex:real)
                                  ((real_abs:real->real) (g:real)))
                                 ((real_mul:real->real->real)
                                  ((real_abs:real->real)
                                  ((real_sub:real->real->real) (x:real)
                                  (f:real)))
                                 (ey:real)))) [25];
                          ((real_le:real->real->bool)
                           ((real_abs:real->real)
                           ((real_sub:real->real->real) (x:real)
                           (f:real)))
                           (ex:real) /\
                           (real_le:real->real->bool)
                           ((real_abs:real->real)
                           ((real_sub:real->real->real) (y:real)
                           (g:real)))
                           (ey:real)
                           ==> (real_le:real->real->bool)
                               ((real_mul:real->real->real)
                                ((real_abs:real->real)
                                ((real_sub:real->real->real) (x:real)
                                (f:real)))
                               (ey:real))
                               ((real_mul:real->real->real) (ex:real)
                               (ey:real)))
                          ==> (real_le:real->real->bool)
                              ((real_abs:real->real)
                              ((real_add:real->real->real)
                               ((real_mul:real->real->real) (f:real)
                               ((real_sub:real->real->real) (y:real)
                               (g:real)))
                              ((real_add:real->real->real)
                               ((real_mul:real->real->real)
                                ((real_sub:real->real->real) (x:real)
                                (f:real))
                               (g:real))
                              ((real_mul:real->real->real)
                               ((real_sub:real->real->real) (x:real)
                               (f:real))
                              ((real_sub:real->real->real) (y:real)
                              (g:real))))))
                              ((real_add:real->real->real)
                               ((real_mul:real->real->real)
                                ((real_abs:real->real) (f:real))
                               (ey:real))
                              ((real_add:real->real->real)
                               ((real_mul:real->real->real) (ex:real)
                               ((real_abs:real->real) (g:real)))
                              ((real_mul:real->real->real) (ex:real)
                              (ey:real)))) [26]
                          proof
                            assume (real_le:real->real->bool)
                                   ((real_abs:real->real)
                                   ((real_sub:real->real->real)
                                    (x:real)
                                   (f:real)))
                                   (ex:real) /\
                                   (real_le:real->real->bool)
                                   ((real_abs:real->real)
                                   ((real_sub:real->real->real)
                                    (y:real)
                                   (g:real)))
                                   (ey:real)
                                   ==> (real_le:real->real->bool)
                                       ((real_mul:real->real->real)
                                        ((real_abs:real->real)
                                        ((real_sub:real->real->real)
                                         (x:real)
                                        (f:real)))
                                       (ey:real))
                                       ((real_mul:real->real->real)
                                        (ex:real)
                                       (ey:real)) [27];
                            (real_le:real->real->bool)
                            ((real_abs:real->real)
                            ((real_sub:real->real->real) (x:real)
                            (f:real)))
                            (ex:real) /\
                            (real_le:real->real->bool)
                            ((real_abs:real->real)
                            ((real_sub:real->real->real) (y:real)
                            (g:real)))
                            (ey:real)
                            ==> (real_le:real->real->bool)
                                ((real_abs:real->real)
                                ((real_add:real->real->real)
                                 ((real_mul:real->real->real) (f:real)
                                 ((real_sub:real->real->real) (y:real)
                                 (g:real)))
                                ((real_add:real->real->real)
                                 ((real_mul:real->real->real)
                                  ((real_sub:real->real->real) (x:real)
                                  (f:real))
                                 (g:real))
                                ((real_mul:real->real->real)
                                 ((real_sub:real->real->real) (x:real)
                                 (f:real))
                                ((real_sub:real->real->real) (y:real)
                                (g:real))))))
                                ((real_add:real->real->real)
                                 ((real_mul:real->real->real)
                                  ((real_abs:real->real) (f:real))
                                 (ey:real))
                                ((real_add:real->real->real)
                                 ((real_mul:real->real->real) (ex:real)
                                 ((real_abs:real->real) (g:real)))
                                ((real_mul:real->real->real) (ex:real)
                                (ey:real)))) [28]
                            proof
                              assume (real_le:real->real->bool)
                                     ((real_abs:real->real)
                                     ((real_sub:real->real->real)
                                      (x:real)
                                     (f:real)))
                                     (ex:real) /\
                                     (real_le:real->real->bool)
                                     ((real_abs:real->real)
                                     ((real_sub:real->real->real)
                                      (y:real)
                                     (g:real)))
                                     (ey:real) [29];
                              (real_le:real->real->bool)
                              ((real_mul:real->real->real)
                               ((real_abs:real->real)
                               ((real_sub:real->real->real) (x:real)
                               (f:real)))
                              (ey:real))
                              ((real_mul:real->real->real) (ex:real)
                              (ey:real))
                              ==> (real_le:real->real->bool)
                                  ((real_abs:real->real)
                                  ((real_add:real->real->real)
                                   ((real_mul:real->real->real)
                                    (f:real)
                                   ((real_sub:real->real->real)
                                    (y:real)
                                   (g:real)))
                                  ((real_add:real->real->real)
                                   ((real_mul:real->real->real)
                                    ((real_sub:real->real->real)
                                     (x:real)
                                    (f:real))
                                   (g:real))
                                  ((real_mul:real->real->real)
                                   ((real_sub:real->real->real)
                                    (x:real)
                                   (f:real))
                                  ((real_sub:real->real->real) (y:real)
                                  (g:real))))))
                                  ((real_add:real->real->real)
                                   ((real_mul:real->real->real)
                                    ((real_abs:real->real) (f:real))
                                   (ey:real))
                                  ((real_add:real->real->real)
                                   ((real_mul:real->real->real)
                                    (ex:real)
                                   ((real_abs:real->real) (g:real)))
                                  ((real_mul:real->real->real)
                                   (ex:real)
                                  (ey:real)))) [30]
                              proof
                                assume (real_le:real->real->bool)
                                       ((real_mul:real->real->real)
                                       ((real_abs:real->real)
                                       ((real_sub:real->real->real)
                                       (x:real)
                                       (f:real)))
                                       (ey:real))
                                       ((real_mul:real->real->real)
                                       (ex:real)
                                       (ey:real)) [31];
                                (real_le:real->real->bool)
                                ((real_abs:real->real)
                                ((real_add:real->real->real)
                                 ((real_mul:real->real->real) (f:real)
                                 ((real_sub:real->real->real) (y:real)
                                 (g:real)))
                                ((real_add:real->real->real)
                                 ((real_mul:real->real->real)
                                  ((real_sub:real->real->real) (x:real)
                                  (f:real))
                                 (g:real))
                                ((real_mul:real->real->real)
                                 ((real_sub:real->real->real) (x:real)
                                 (f:real))
                                ((real_sub:real->real->real) (y:real)
                                (g:real))))))
                                ((real_add:real->real->real)
                                 ((real_mul:real->real->real)
                                  ((real_abs:real->real) (f:real))
                                 (ey:real))
                                ((real_add:real->real->real)
                                 ((real_mul:real->real->real) (ex:real)
                                 ((real_abs:real->real) (g:real)))
                                ((real_mul:real->real->real) (ex:real)
                                (ey:real))))
                                ==> (real_le:real->real->bool)
                                    ((real_abs:real->real)
                                    ((real_add:real->real->real)
                                     ((real_mul:real->real->real)
                                      (f:real)
                                     ((real_sub:real->real->real)
                                      (y:real)
                                     (g:real)))
                                    ((real_add:real->real->real)
                                     ((real_mul:real->real->real)
                                      ((real_sub:real->real->real)
                                       (x:real)
                                      (f:real))
                                     (g:real))
                                    ((real_mul:real->real->real)
                                     ((real_sub:real->real->real)
                                      (x:real)
                                     (f:real))
                                    ((real_sub:real->real->real)
                                     (y:real)
                                    (g:real))))))
                                    ((real_add:real->real->real)
                                     ((real_mul:real->real->real)
                                      ((real_abs:real->real) (f:real))
                                     (ey:real))
                                    ((real_add:real->real->real)
                                     ((real_mul:real->real->real)
                                      (ex:real)
                                     ((real_abs:real->real) (g:real)))
                                    ((real_mul:real->real->real)
                                     (ex:real)
                                    (ey:real)))) [32]
                                proof
                                  assume (real_le:real->real->bool)
                                         ((real_abs:real->real)
                                         ((real_add:real->real->real)
                                          ((real_mul:real->real->real)
                                           (f:real)
                                          ((real_sub:real->real->real)
                                           (y:real)
                                          (g:real)))
                                         ((real_add:real->real->real)
                                          ((real_mul:real->real->real)
                                           ((real_sub:real->real->real)
                                            (x:real)
                                           (f:real))
                                          (g:real))
                                         ((real_mul:real->real->real)
                                          ((real_sub:real->real->real)
                                           (x:real)
                                          (f:real))
                                         ((real_sub:real->real->real)
                                          (y:real)
                                         (g:real))))))
                                         ((real_add:real->real->real)
                                          ((real_mul:real->real->real)
                                           ((real_abs:real->real)
                                           (f:real))
                                          (ey:real))
                                         ((real_add:real->real->real)
                                          ((real_mul:real->real->real)
                                           (ex:real)
                                          ((real_abs:real->real)
                                          (g:real)))
                                         ((real_mul:real->real->real)
                                          (ex:real)
                                         (ey:real)))) [33];
                                qed
                                  by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (POP_ASSUM ACCEPT_TAC),5,4,7,9,11,13,15,17,19,21,23,25,27,29,31,33;
                              qed
                                by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (H_VAL2 IWRITE_REAL_LE_RHS (HYP_INT 0) (HYP_INT 3)),5,4,7,9,11,13,15,17,19,21,23,25,27,29,31,32;
                            qed
                              by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (H_MATCH_MP (HYP_INT 1) (HYP_INT 0)),5,4,7,9,11,13,15,17,19,21,23,25,27,29,30;
                          qed
                            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (H_CONJ (HYP_INT 11) (HYP_INT 12)),5,4,7,9,11,13,15,17,19,21,23,25,27,28;
                        qed
                          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASSUME_TAC
  (SPECL
     [parse_term "abs(x-.f)";
     parse_term "ex:real";
     parse_term "y-.g";
     parse_term "ey:real"] REAL_LE_ABS_MUL)),5,4,7,9,11,13,15,17,19,21,23,25,26;
                      qed
                        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (H_VAL2 IWRITE_REAL_LE_RHS (HYP_INT 0) (HYP_INT 1)),5,4,7,9,11,13,15,17,19,21,23,24;
                    qed by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""; ""] 1 (H_MATCH_MP
  (THM
     (SPECL
        [parse_term "x-.f"; parse_term "abs (y -. g)"; parse_term "ey:real"]
        REAL_PROP_LE_LABS)) (HYP_INT 9)),5,4,7,9,11,13,15,17,19,21,22;
                  qed
                    by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""] 1 (H_VAL2 IWRITE_REAL_LE_RHS (HYP_INT 0) (HYP_INT 1)),5,4,7,9,11,13,15,17,19,20;
                qed
                  by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""] 1 (H_MATCH_MP
  (THM
     (SPECL
        [parse_term "f:real";
        parse_term "abs (y -. g)";
        parse_term "ey:real"] REAL_PROP_LE_LABS)) (HYP_INT 7)),5,4,7,9,11,13,15,17,18;
              qed
                by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; ""; ""; ""; ""; ""] 1 (H_VAL2 IWRITE_REAL_LE_RHS (HYP_INT 0) (HYP_INT 1)),5,4,7,9,11,13,15,16;
            qed
              by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; ""; ""; ""; ""] 1 (H_MATCH_MP
  (THM
     (SPECL
        [parse_term "g:real";
        parse_term "abs (x -. f)";
        parse_term "ex:real"] REAL_PROP_LE_RABS)) (HYP_INT 4)),5,4,7,9,11,13,14;
          qed
            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; ""; ""; ""] 1 (H_REWRITE_RULE [THM ABS_MUL] (HYP_INT 0)),5,4,7,9,11,12;
        qed
          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; ""; ""] 1 (H_VAL2 IWRITE_REAL_LE_RHS (HYP_INT 0) (HYP_INT 1)),5,4,7,9,10;
      qed
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; ""] 1 (ASSUME_TAC
  (SPECL [parse_term "(x-f)*.g"; parse_term "(x-f)*.(y-g)"] ABS_TRIANGLE)),5,4,7,8;
    qed by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (ASSUME_TAC
  (SPECL [parse_term "f*.(y-g)"; parse_term "(x-f)*g +. (x-f)*.(y-g)"]
     ABS_TRIANGLE)),5,4,6;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (x:real) (f:real)))
    (ex:real) /\
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (y:real) (g:real)))
    (ey:real)
    ==> (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (f:real)
         ((real_sub:real->real->real) (y:real) (g:real)))
        ((real_add:real->real->real)
         ((real_mul:real->real->real)
          ((real_sub:real->real->real) (x:real) (f:real))
         (g:real))
        ((real_mul:real->real->real)
         ((real_sub:real->real->real) (x:real) (f:real))
        ((real_sub:real->real->real) (y:real) (g:real))))))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((real_abs:real->real) (f:real))
         (ey:real))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (ex:real)
         ((real_abs:real->real) (g:real)))
        ((real_mul:real->real->real) (ex:real) (ey:real)))) [34]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),3;
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (x:real) (f:real)))
    (ex:real) /\
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (y:real) (g:real)))
    (ey:real)
    ==> (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real)
         ((real_mul:real->real->real) (x:real) (y:real))
        ((real_mul:real->real->real) (f:real) (g:real))))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((real_abs:real->real) (f:real))
         (ey:real))
        ((real_add:real->real->real)
         ((real_mul:real->real->real) (ex:real)
         ((real_abs:real->real) (g:real)))
        ((real_mul:real->real->real) (ex:real) (ey:real)))) [35]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "(x*. y -. f*. g) = (f *.(y -. g) +. (x -. f)*.g +. (x-.f)*.(y-. g))")]),34;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [interval]),35;
qed by MIZ3_HOL_BRANCHES [] 1 (REP_GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------ *)
(*   INTERVAL BASIC OPERATIONS                                        *)
(* ------------------------------------------------------------------ *)


let INTERVAL_NUM = Miz3_inline.prove(
  `!n. (interval(&.n) (float(&:n) (&:0)) (float  (&: 0) (&:0)))`,
("@binding:Jordan/float.ml:742:4:INTERVAL_NUM:0", {miz|forall n. interval (&n) (float (&:n) (&:0)) (float (&:0) (&:0)) by REWRITE_TAC
  [interval;
  float;
  TWOPOW_POS;
  pow;
  REAL_MUL_RID;
  INT_NUM_REAL;
  REAL_SUB_REFL;
  REAL_ABS_0;
  REAL_LE_REFL];
|miz}));;

let INTERVAL_CENTER = Miz3_inline.prove(
  `!x f ex g. (interval x f ex) ==> (interval x g (abs(f-g)+.ex))`,
("@binding:Jordan/float.ml:746:4:INTERVAL_CENTER:0", {miz|!(x:real) (f:real) (ex:real) (g:real).
    (interval:real->real->real->bool) (x:real) (f:real) (ex:real)
    ==> (interval:real->real->real->bool) (x:real) (g:real)
        ((real_add:real->real->real)
         ((real_abs:real->real)
         ((real_sub:real->real->real) (f:real) (g:real)))
        (ex:real)) [1]
proof
  !(x:real) (f:real) (g:real) (ex:real).
      (real_le:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (x:real) (f:real)))
      (ex:real)
      ==> (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real) (x:real) (g:real)))
          ((real_add:real->real->real)
           ((real_abs:real->real)
           ((real_sub:real->real->real) (f:real) (g:real)))
          (ex:real)) [2]
  proof
    let x f g ex be real;
    assume (real_le:real->real->bool)
           ((real_abs:real->real)
           ((real_sub:real->real->real) (x:real) (f:real)))
           (ex:real) [3];
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (x:real) (g:real)))
    ((real_add:real->real->real)
     ((real_abs:real->real)
     ((real_sub:real->real->real) (f:real) (g:real)))
    ((real_abs:real->real)
    ((real_sub:real->real->real) (x:real) (f:real))))
    ==> (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) (x:real) (g:real)))
        ((real_add:real->real->real)
         ((real_abs:real->real)
         ((real_sub:real->real->real) (f:real) (g:real)))
        (ex:real)) [4]
    proof
      assume (real_le:real->real->bool)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (x:real) (g:real)))
             ((real_add:real->real->real)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (f:real) (g:real)))
             ((real_abs:real->real)
             ((real_sub:real->real->real) (x:real) (f:real)))) [5];
      (real_le:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (x:real) (g:real)))
      ((real_add:real->real->real)
       ((real_abs:real->real)
       ((real_sub:real->real->real) (f:real) (g:real)))
      (ex:real))
      ==> (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real) (x:real) (g:real)))
          ((real_add:real->real->real)
           ((real_abs:real->real)
           ((real_sub:real->real->real) (f:real) (g:real)))
          (ex:real)) [6]
      proof
        assume (real_le:real->real->bool)
               ((real_abs:real->real)
               ((real_sub:real->real->real) (x:real) (g:real)))
               ((real_add:real->real->real)
                ((real_abs:real->real)
                ((real_sub:real->real->real) (f:real) (g:real)))
               (ex:real)) [7];
      qed by MIZ3_HOL_CONTEXT ["Z-0"; ""; ""] (ASM_REWRITE_TAC []),3,5,7;
    qed
      by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (H_VAL2 IWRITE_REAL_LE_RHS (HYP_INT 1) (HYP_INT 0)),3,5,6;
  qed
    by MIZ3_HOL_BRANCHES ["Z-0"] 1 (ASSUME_TAC
  (REAL_ARITH (parse_term "abs(x -. g) <=. abs(f-.g) +. abs(x -. f)"))),3,4;
  !(x:real) (f:real) (ex:real) (g:real).
      (real_le:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (x:real) (f:real)))
      (ex:real)
      ==> (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real) (x:real) (g:real)))
          ((real_add:real->real->real)
           ((real_abs:real->real)
           ((real_sub:real->real->real) (f:real) (g:real)))
          (ex:real)) [8] by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [interval]),8;
|miz}));;

let INTERVAL_WIDTH = Miz3_inline.prove(
  `!x f ex ex'. (ex <=. ex') ==> (interval x f ex) ==> (interval x f ex')`,
("@binding:Jordan/float.ml:754:4:INTERVAL_WIDTH:0", {miz|!(x:real) (f:real) (ex:real) (ex':real).
    (real_le:real->real->bool) (ex:real) (ex':real)
    ==> (interval:real->real->real->bool) (x:real) (f:real) (ex:real)
    ==> (interval:real->real->real->bool) (x:real) (f:real) (ex':real) [1]
proof
  !(ex:real) (x:real) (f:real) (ex':real).
      (real_le:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real) (x:real) (f:real)))
      (ex:real)
      ==> (real_le:real->real->bool) (ex:real) (ex':real)
      ==> (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real) (x:real) (f:real)))
          (ex':real) [2]
  proof
    let ex x f ex' be real;
    assume (real_le:real->real->bool)
           ((real_abs:real->real)
           ((real_sub:real->real->real) (x:real) (f:real)))
           (ex:real) [3];
    assume (real_le:real->real->bool) (ex:real) (ex':real) [4];
    (real_le:real->real->bool)
    ((real_abs:real->real)
    ((real_sub:real->real->real) (x:real) (f:real)))
    (ex':real)
    ==> (real_le:real->real->bool)
        ((real_abs:real->real)
        ((real_sub:real->real->real) (x:real) (f:real)))
        (ex':real) [5]
    proof
      assume (real_le:real->real->bool)
             ((real_abs:real->real)
             ((real_sub:real->real->real) (x:real) (f:real)))
             (ex':real) [6];
    qed
      by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"; ""] (ASM_REWRITE_TAC []),4,3,6;
  qed
    by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (H_VAL2 IWRITE_REAL_LE_RHS (HYP_INT 1) (HYP_INT 0)),4,3,5;
  !(x:real) (f:real) (ex:real) (ex':real).
      (real_le:real->real->bool) (ex:real) (ex':real)
      ==> (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real) (x:real) (f:real)))
          (ex:real)
      ==> (real_le:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real) (x:real) (f:real)))
          (ex':real) [7] by MIZ3_HOL_BRANCHES [] 1 (DISCH_ALL_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [interval]),7;
|miz}));;

let INTERVAL_MAX = Miz3_inline.prove(
  `!x f ex. interval x f ex ==> (x <=. f+.ex)`,
("@binding:Jordan/float.ml:761:4:INTERVAL_MAX:0", {miz|forall x f ex. interval x f ex ==> x <= f + ex by (REWRITE_TAC [interval] THEN REAL_ARITH_TAC);
|miz}));;

let INTERVAL_MIN = Miz3_inline.prove(
  `!x f ex. interval x f ex ==> (f-. ex <=. x)`,
("@binding:Jordan/float.ml:765:4:INTERVAL_MIN:0", {miz|forall x f ex. interval x f ex ==> f - ex <= x by (REWRITE_TAC [interval] THEN REAL_ARITH_TAC);
|miz}));;

let INTERVAL_ABS_MIN = Miz3_inline.prove(
  `!x f ex. interval x f ex ==> (abs(f)-. ex <=. abs(x))`,
  ("@binding:Jordan/float.ml:769:4:INTERVAL_ABS_MIN:0", {miz|forall x f ex. interval x f ex ==> abs f - ex <= abs x by (REWRITE_TAC [interval] THEN REAL_ARITH_TAC);
|miz})
);;

let INTERVAL_ABS_MAX = Miz3_inline.prove(
  `!x f ex. interval x f ex ==> (abs(x) <=. abs(f)+. ex)`,
  ("@binding:Jordan/float.ml:774:4:INTERVAL_ABS_MAX:0", {miz|forall x f ex. interval x f ex ==> abs x <= abs f + ex by (REWRITE_TAC [interval] THEN REAL_ARITH_TAC);
|miz})
);;

let REAL_RINV_2 = Miz3_inline.prove(
  `&.2 *. (inv (&.2 )) = &. 1`,
("@binding:Jordan/float.ml:779:4:REAL_RINV_2:0", {miz|&2 * inv (&2) = &1 by EVERY [MATCH_MP_TAC REAL_MUL_RINV; REAL_ARITH_TAC];
|miz}));;

let INTERVAL_MK = Miz3_inline.prove(
   `let half = float(&:1)(--:(&:1)) in
    !x xmin xmax. ((xmin <=. x) /\ (x <=. xmax)) ==>
      interval x
         ((xmin+.xmax)*.half)
         ((xmax-.xmin)*.half)`,
("@binding:Jordan/float.ml:785:4:INTERVAL_MK:0", {miz|let half = float (&:1) (--: (&:1)) in
forall x xmin xmax.
    xmin <= x /\ x <= xmax
    ==> interval x ((xmin + xmax) * half) ((xmax - xmin) * half)
proof
  now [first]
    let xmax xmin x be real;
    assume x <= xmax [hyp];
    assume xmin <= x [hyp2];
    thus (xmin + xmax) * inv (&2) - (xmax - xmin) * inv (&2) <= x by EVERY
      [REWRITE_TAC [GSYM REAL_SUB_RDISTRIB];
      REWRITE_TAC
        [REAL_ARITH (parse_term "(b+.a)-.(a-.b)=b*.(&.2)"); GSYM REAL_MUL_ASSOC];
      ASM_REWRITE_TAC [REAL_RINV_2; REAL_MUL_RID]], hyp, hyp2;
  end;
  now [second]
    let x xmax xmin be real;
    assume x <= xmax [hyp3];
    assume xmin <= x [hyp4];
    thus x <= (xmin + xmax) * inv (&2) + (xmax - xmin) * inv (&2) by EVERY
      [REWRITE_TAC [GSYM REAL_ADD_RDISTRIB];
      REWRITE_TAC
        [REAL_ARITH (parse_term "(b+.a)+. a -. b=a*.(&.2)"); GSYM REAL_MUL_ASSOC];
      ASM_REWRITE_TAC [REAL_RINV_2; REAL_MUL_RID]], hyp3, hyp4;
  end;
qed by EVERY
  [REWRITE_TAC [LET_DEF; LET_END_DEF];
  DISCH_ALL_TAC;
  REWRITE_TAC
    [interval; float; TWOPOW_NEG; INT_NUM_REAL; REAL_POW_1; REAL_MUL_LID];
  REWRITE_TAC [GSYM INTERVAL_ABS];
  CONJ_TAC], first, second;
|miz}));;

let INTERVAL_EPS_POS = Miz3_inline.prove(`!x f ex.
  (interval x f ex) ==> (&.0 <=. ex)`,
("@binding:Jordan/float.ml:811:4:INTERVAL_EPS_POS:0", {miz|forall x f ex. interval x f ex ==> &0 <= ex by EVERY
  [REWRITE_TAC [interval];
  REPEAT GEN_TAC;
  DISCH_THEN
    (fun x -> MP_TAC (CONJ (SPEC (parse_term "x-.f") REAL_ABS_POS) x));
  MATCH_ACCEPT_TAC REAL_LE_TRANS];
|miz}));;

let INTERVAL_EPS_0 = Miz3_inline.prove(
  `!x f n. (interval x f (float (&:0) n)) ==> (x = f)`,
("@binding:Jordan/float.ml:819:4:INTERVAL_EPS_0:0", {miz|forall x f n. interval x f (float (&:0) n) ==> x = f by EVERY
  [REWRITE_TAC [interval; float; int_of_num_th; REAL_MUL_LZERO];
  REAL_ARITH_TAC];
|miz}));;



let REAL_EQ_RCANCEL_IMP' = Miz3_inline.prove(`!x y z.(x * z = y * z) ==> (~(z = &0) ==> (x=y))`,
  ("@binding:Jordan/float.ml:827:4:REAL_EQ_RCANCEL_IMP':0", {miz|forall x y z. x * z = y * z ==> ~(z = &0) ==> x = y by MESON_TAC [REAL_EQ_RCANCEL_IMP];
|miz}));;

(* renamed from REAL_ABS_POS *)
let REAL_MK_POS_ABS_' = Miz3_inline.prove (`!x. (~(x=(&.0))) ==> (&.0 < abs(x))`,
  ("@binding:Jordan/float.ml:831:4:REAL_MK_POS_ABS_':0", {miz|forall x. ~(x = &0) ==> &0 < abs x by MESON_TAC [REAL_PROP_NZ_ABS; ABS_POS; REAL_LT_LE];
|miz}));;

(* ------------------------------------------------------------------ *)
(*   INTERVAL DIVIDE                                                  *)
(* ------------------------------------------------------------------ *)

let INTERVAL_DIV = Miz3_inline.prove(`!x f ex y g ey h ez.
  (((interval x f ex) /\ (interval y g ey) /\ (ey <. (abs g)) /\
  ((ex +. (abs (f -. (h*.g))) +. (abs h)*. ey) <=. (ez*.((abs g) -. ey))))
  ==> (interval (x / y) h ez))`,

("@binding:Jordan/float.ml:838:4:INTERVAL_DIV:0", {miz|!(x:real) (f:real) (ex:real) (y:real) (g:real) (ey:real) (h:real) (ez:real).
    (interval:real->real->real->bool) (x:real) (f:real) (ex:real) /\
    (interval:real->real->real->bool) (y:real) (g:real) (ey:real) /\
    (real_lt:real->real->bool) (ey:real)
    ((real_abs:real->real) (g:real)) /\
    (real_le:real->real->bool)
    ((real_add:real->real->real) (ex:real)
    ((real_add:real->real->real)
     ((real_abs:real->real)
     ((real_sub:real->real->real) (f:real)
     ((real_mul:real->real->real) (h:real) (g:real))))
    ((real_mul:real->real->real) ((real_abs:real->real) (h:real))
    (ey:real))))
    ((real_mul:real->real->real) (ez:real)
    ((real_sub:real->real->real) ((real_abs:real->real) (g:real))
    (ey:real)))
    ==> (interval:real->real->real->bool)
        ((real_div:real->real->real) (x:real) (y:real))
        (h:real)
        (ez:real) [1] by exec_tactic "let lemma1 =\n  prove\n    ((parse_term \"&.0 < u /\\\\ ||. z <=. e*. u ==> (&.0) <=. e\"),\n      (EVERY\n         [DISCH_ALL_TAC;\n         ASSUME_TAC (SPEC (parse_term \"z:real\") REAL_MK_NN_ABS);\n         H_MATCH_MP (THM REAL_LE_TRANS)\n           (H_RULE2 CONJ (HYP_INT 0) (HYP_INT 2));\n         H_MATCH_MP (THM REAL_PROP_NN_RCANCEL)\n           (H_RULE2 CONJ (HYP_INT 2) (HYP_INT 0));\n         ASM_REWRITE_TAC []])) in\nEVERY\n  [DISCH_ALL_TAC;\n  thenl_ (SUBGOAL_TAC (parse_term \"~(y= (&.0))\"))\n    [EVERY [UNDISCH_LIST [1; 2]; REWRITE_TAC [interval]; REAL_ARITH_TAC];\n    EVERY\n      [REWRITE_TAC [interval];\n      then_ (then_ DISCH_TAC (H I (HYP_INT 0))) (UNDISCH_EL_TAC 0);\n      DISCH_THEN (fun th -> MP_TAC (MATCH_MP REAL_MK_POS_ABS_' th));\n      MATCH_MP_TAC REAL_MUL_RTIMES_LE;\n      REWRITE_TAC\n        [GSYM ABS_MUL; REAL_SUB_RDISTRIB; real_div; GSYM REAL_MUL_ASSOC];\n      ASM_SIMP_TAC [REAL_MUL_LINV; REAL_MUL_RID];\n      H (REWRITE_RULE [interval]) (HYP_INT 1);\n      H (REWRITE_RULE [interval]) (HYP_INT 3);\n      H (MATCH_MP INTERVAL_ABS_MIN) (HYP_INT 4);\n      POPL_TAC [3; 4; 5];\n      H_VAL2 IWRITE_REAL_LE_LHS (HYP_INT 2) (HYP_INT 4);\n      H (REWRITE_RULE [REAL_ADD_ASSOC]) (HYP_INT 0);\n      H_VAL2 IWRITE_REAL_LE_LHS\n        (THM\n           (SPEC (parse_term \"f-. h*g\")\n              (SPEC (parse_term \"x-.f\") ABS_TRIANGLE))) (HYP_INT 0);\n      H (ONCE_REWRITE_RULE [REAL_ABS_SUB]) (HYP_INT 4);\n      H (MATCH_MP (SPEC (parse_term \"h:real\") REAL_PROP_LE_LABS)) (HYP_INT 0);\n      H (REWRITE_RULE [GSYM ABS_MUL]) (HYP_INT 0);\n      H_VAL2 IWRITE_REAL_LE_LHS (HYP_INT 0) (HYP_INT 3);\n      H_VAL2 IWRITE_REAL_LE_LHS\n        (THM\n           (SPEC (parse_term \"h*.(g-.y)\")\n              (SPEC (parse_term \"(x-.f)+(f-. h*g)\") ABS_TRIANGLE)))\n        (HYP_INT 0);\n      POPL_TAC [1; 2; 3; 4; 5; 6; 7; 9; 10; 12];\n      H\n        (ONCE_REWRITE_RULE\n           [REAL_ARITH\n              (parse_term\n                 \"((x-.f) +. (f -. h*. g)) +. h*.(g-. y) = x -. h*. y \")])\n        (HYP_INT 0);\n      ABBREV_TAC (parse_term \"z = x -. h*.y\");\n      H (ONCE_REWRITE_RULE [GSYM REAL_SUB_LT]) (HYP_INT 4);\n      ABBREV_TAC (parse_term \"u = abs(g) -. ey\");\n      POPL_TAC [0; 2; 4; 6];\n      H (MATCH_MP lemma1) (H_RULE2 CONJ (HYP_INT 0) (HYP_INT 1));\n      H (MATCH_MP REAL_PROP_LE_LMUL) (H_RULE2 CONJ (HYP_INT 0) (HYP_INT 3));\n      H (MATCH_MP REAL_LE_TRANS) (H_RULE2 CONJ (HYP_INT 3) (HYP_INT 0));\n      ASM_REWRITE_TAC []]]]";
|miz}));;

(* ------------------------------------------------------------------ *)
(*   INTERVAL ABS VALUE                                               *)
(* ------------------------------------------------------------------ *)

let INTERVAL_ABSV = Miz3_inline.prove(`!x f ex. interval x f ex ==> (interval (abs x) (abs f) ex)`,
("@binding:Jordan/float.ml:896:4:INTERVAL_ABSV:0", {miz|forall x f ex. interval x f ex ==> interval (abs x) (abs f) ex by EVERY
  [REWRITE_TAC [interval];
  DISCH_ALL_TAC;
  ASSUME_TAC
    (SPECL [parse_term "x:real"; parse_term "f:real"] REAL_ABS_SUB_ABS);
  ASM_MESON_TAC [REAL_LE_TRANS]];
|miz}));;  (* 7 minutes *)

(* ------------------------------------------------------------------ *)
(*   INTERVAL SQRT                                                    *)
(*   This requires some preliminaries. Extend sqrt by 0 on negatives  *)
(* ------------------------------------------------------------------ *)

let ssqrt = new_definition `ssqrt x = if (x <. (&.0)) then (&.0) else sqrt x`;; (*2m*)

let LET_TAC = REWRITE_TAC[LET_DEF;LET_END_DEF];;


let REAL_SSQRT_NEG = Miz3_inline.prove(`!x. (x <. (&.0)) ==> (ssqrt x = (&.0))`,
  ("@binding:Jordan/float.ml:914:4:REAL_SSQRT_NEG:0", {miz|forall x. x < &0 ==> ssqrt x = &0 by EVERY
  [DISCH_ALL_TAC;
  REWRITE_TAC [ssqrt];
  thenl_ COND_CASES_TAC
    [ACCEPT_TAC (REFL (parse_term "&.0")); ASM_MESON_TAC []]];
|miz}));;
(* 5 min*)

let REAL_SSQRT_NN = Miz3_inline.prove(`!x. (&.0) <=. x ==> (ssqrt x = (sqrt x))`,
  ("@binding:Jordan/float.ml:926:4:REAL_SSQRT_NN:0", {miz|forall x. &0 <= x ==> ssqrt x = sqrt x by EVERY
  [DISCH_ALL_TAC;
  REWRITE_TAC [ssqrt];
  thenl_ COND_CASES_TAC
    [ASM_MESON_TAC [real_lt]; ACCEPT_TAC (REFL (parse_term "sqrt x"))]];
|miz}));;  (* 12 min, mostly spent loading *index-shell* *)


(*17 minutes*)
let REAL_MK_NN_SSQRT = Miz3_inline.prove(`!x. (&.0) <=. (ssqrt x)`,
  ("@binding:Jordan/float.ml:939:4:REAL_MK_NN_SSQRT:0", {miz|forall x. &0 <= ssqrt x by EVERY
  [GEN_TAC;
  thenl_
    (DISJ_CASES_TAC
       (SPECL [parse_term "x:real"; parse_term "&.0"] REAL_LTE_TOTAL))
    [then_ (POP_ASSUM (fun th -> MP_TAC (MATCH_MP REAL_SSQRT_NEG th)))
       (MESON_TAC [REAL_LE_REFL]);
    then_
      (POP_ASSUM (fun th -> ASSUME_TAC (CONJ th (MATCH_MP REAL_SSQRT_NN th))))
      (ASM_MESON_TAC [REAL_PROP_NN_SQRT])]];
|miz}));;

let REAL_SV_SSQRT_0  = Miz3_inline.prove(`!x. ssqrt (&.0) = (&.0)`,
  ("@binding:Jordan/float.ml:951:4:REAL_SV_SSQRT_0:0", {miz|!(x:?203308). (ssqrt (&0) = &0) by EVERY
  [GEN_TAC;
  MP_TAC (SPEC (parse_term "&.0") REAL_LE_REFL);
  DISCH_THEN (fun th -> REWRITE_TAC [MATCH_MP REAL_SSQRT_NN th]);
  ACCEPT_TAC REAL_SV_SQRT_0];
|miz}));; (* 6 minutes *)


let REAL_SSQRT_EQ_0 = Miz3_inline.prove(`!(x:real). (ssqrt(x) = (&.0)) ==> (x <=. (&.0))`,
  ("@binding:Jordan/float.ml:960:4:REAL_SSQRT_EQ_0:0", {miz|forall x. ssqrt x = &0 ==> x <= &0 by EVERY
  [GEN_TAC;
  thenl_
    (DISJ_CASES_TAC
       (SPECL [parse_term "x:real"; parse_term "&.0"] REAL_LTE_TOTAL))
    [ASM_MESON_TAC [REAL_LT_IMP_LE];
    then_ (ASM_SIMP_TAC [REAL_SSQRT_NN])
      (ASM_MESON_TAC [SQRT_EQ_0; REAL_EQ_IMP_LE])]];
|miz}));;  (* 15 minutes *)


let REAL_SSQRT_MONO = Miz3_inline.prove(`!x. (x<=. y) ==> (ssqrt x <=. (ssqrt y))`,
  ("@binding:Jordan/float.ml:972:4:REAL_SSQRT_MONO:0", {miz|parameter y be real;
forall x. x <= y ==> ssqrt x <= ssqrt y by EVERY
  [GEN_TAC;
  thenl_
    (DISJ_CASES_TAC
       (SPECL [parse_term "x:real"; parse_term "&.0"] REAL_LTE_TOTAL))
    [ASM_MESON_TAC [REAL_SSQRT_NEG; REAL_MK_NN_SSQRT];
    ASM_MESON_TAC [REAL_LE_TRANS; REAL_SSQRT_NN; REAL_PROP_LE_SQRT]]];
|miz}));;  (* 5 minutes *)

let REAL_SSQRT_CHAR = Miz3_inline.prove(`!x t. (&.0 <=. t /\ (t*t = x)) ==> (t = (ssqrt x))`,
  ("@binding:Jordan/float.ml:982:4:REAL_SSQRT_CHAR:0", {miz|forall x t. &0 <= t /\ t * t = x ==> t = ssqrt x by EVERY
  [DISCH_ALL_TAC;
  H_ASSUME_TAC
    (H_RULE_LIST REWRITE_RULE [HYP_INT 1]
       (THM (SPEC (parse_term "t:real") REAL_MK_NN_SQUARE)));
  ASM_MESON_TAC
    [REAL_SSQRT_NN; SQRT_MUL; POW_2_SQRT_ABS; REAL_POW_2; REAL_ABS_REFL]];
|miz}));;  (* 13 minutes *)

let REAL_SSQRT_SQUARE = Miz3_inline.prove(`!x. (&.0 <=. x) ==> ((ssqrt x)*.(ssqrt x) = x)`,
  ("@binding:Jordan/float.ml:989:4:REAL_SSQRT_SQUARE:0", {miz|forall x. &0 <= x ==> ssqrt x * ssqrt x = x by MESON_TAC [REAL_SSQRT_NN; POW_2; SQRT_POW_2];
|miz}));;(* 7min *)

let REAL_SSQRT_SQUARE' = Miz3_inline.prove(`!x. (&.0<=. x) ==> (ssqrt (x*.x) = x)`,
  ("@binding:Jordan/float.ml:992:4:REAL_SSQRT_SQUARE':0", {miz|forall x. &0 <= x ==> ssqrt (x * x) = x
proof
  let x be real;
  assume &0 <= x [hyp];
  sqrt (x * x) = x [sufficient] by ASM_SIMP_TAC [SQRT_MUL; GSYM POW_2; SQRT_POW_2], hyp;
qed by REWRITE_TAC
  [MATCH_MP REAL_SSQRT_NN (SPEC (parse_term "x:real") REAL_MK_NN_SQUARE)], hyp, sufficient;
|miz}));; (*20min*)


(* an alternate proof appears in RCS *)
let INTERVAL_SSQRT = Miz3_inline.prove(`!x f ex u ey ez v. (interval x f ex) /\ (interval (u*.u) f ey) /\
  (ex +.ey <=. ez*.(v+.u)) /\ (v*.v <=. f-.ex) /\ (&.0 <. u) /\ (&.0 <=. v) ==>
  (interval (ssqrt x) u ez)`,
("@binding:Jordan/float.ml:999:4:INTERVAL_SSQRT:0", {miz|forall x f ex u ey ez v.
    interval x f ex /\
    interval (u * u) f ey /\
    ex + ey <= ez * (v + u) /\
    v * v <= f - ex /\
    &0 < u /\
    &0 <= v
    ==> interval (ssqrt x) u ez by EVERY
  [DISCH_ALL_TAC;
  H (MATCH_MP REAL_LE_TRANS)
    (H_RULE2 CONJ (THM (SPEC (parse_term "v:real") REAL_MK_NN_SQUARE))
       (HYP_INT 3));
  H (MATCH_MP INTERVAL_MIN) (HYP_INT 1);
  H (MATCH_MP REAL_LE_TRANS) (H_RULE2 CONJ (HYP_INT 1) (HYP_INT 0));
  H (MATCH_MP INTERVAL_EPS_POS) (HYP_INT 3);
  H (MATCH_MP INTERVAL_EPS_POS) (HYP_INT 5);
  H (MATCH_MP REAL_PROP_NN_ADD2) (H_RULE2 CONJ (HYP_INT 1) (HYP_INT 0));
  H (MATCH_MP REAL_PROP_POS_LADD) (H_RULE2 CONJ (HYP_INT 11) (HYP_INT 10));
  H (MATCH_MP REAL_PROP_POS_LADD)
    (H_RULE2 CONJ (THM (SPEC (parse_term "x:real") REAL_MK_NN_SSQRT))
       (HYP_INT 11));
  H (MATCH_MP REAL_PROP_POS_INV) (HYP_INT 0);
  ASSUME_TAC
    (REAL_ARITH (parse_term "(ssqrt x -. u) = (ssqrt x -. u)*.(&.1)"));
  H (MATCH_MP REAL_MK_NZ_POS) (HYP_INT 2);
  H (MATCH_MP REAL_MUL_RINV) (HYP_INT 0);
  H_REWRITE_RULE [H_RULE GSYM (HYP_INT 0)] (HYP_INT 2);
  POPL_TAC [1; 2; 3];
  H (REWRITE_RULE [REAL_MUL_ASSOC]) (HYP_INT 0);
  H (REWRITE_RULE [ONCE_REWRITE_RULE [REAL_MUL_SYM] REAL_DIFFSQ]) (HYP_INT 0);
  POPL_TAC [1; 2];
  H_SIMP_RULE [HYP_INT 7; THM REAL_SSQRT_SQUARE] (HYP_INT 0);
  ASSUME_TAC
    (REAL_ARITH (parse_term "abs(x -. u*.u) <=. abs(x -. f) + abs(f-. u*.u)"));
  H (REWRITE_RULE [interval]) (HYP_INT 12);
  H (ONCE_REWRITE_RULE [interval]) (HYP_INT 14);
  H (ONCE_REWRITE_RULE [REAL_ABS_SUB]) (HYP_INT 0);
  POPL_TAC [1; 5; 15; 16];
  H (MATCH_MP REAL_LE_ADD2) (H_RULE2 CONJ (HYP_INT 1) (HYP_INT 0));
  H (MATCH_MP REAL_LE_TRANS) (H_RULE2 CONJ (HYP_INT 3) (HYP_INT 0));
  POPL_TAC [1; 2; 3; 4];
  H (AP_TERM (parse_term "||.")) (HYP_INT 1);
  H (REWRITE_RULE [ABS_MUL]) (HYP_INT 0);
  H (MATCH_MP REAL_LT_IMP_LE) (HYP_INT 4);
  H (REWRITE_RULE [GSYM REAL_ABS_REFL]) (HYP_INT 0);
  H_REWRITE_RULE [HYP_INT 0] (HYP_INT 2);
  H (MATCH_MP REAL_LE_RMUL) (H_RULE2 CONJ (HYP_INT 5) (HYP_INT 2));
  H_REWRITE_RULE [H_RULE GSYM (HYP_INT 1)] (HYP_INT 0);
  POPL_TAC [1; 2; 3; 5; 6; 7; 8];
  H (MATCH_MP REAL_LE_TRANS) (H_RULE2 CONJ (HYP_INT 12) (HYP_INT 9));
  H (MATCH_MP REAL_SSQRT_MONO) (HYP_INT 0);
  H (MATCH_MP REAL_SSQRT_SQUARE') (HYP_INT 16);
  H_REWRITE_RULE [HYP_INT 0] (HYP_INT 1);
  H
    (ONCE_REWRITE_RULE
       [GSYM
          (SPECL
             [parse_term "v:real"; parse_term "ssqrt x"; parse_term "u:real"]
             REAL_LE_RADD)]) (HYP_INT 0);
  H (MATCH_MP REAL_LE_INV2) (H_RULE2 CONJ (HYP_INT 9) (HYP_INT 0));
  POPL_TAC [1; 2; 3; 4; 5; 7; 8; 9; 12; 13];
  H (MATCH_MP REAL_LE_LMUL) (H_RULE2 CONJ (HYP_INT 3) (HYP_INT 0));
  H (MATCH_MP REAL_LE_TRANS) (H_RULE2 CONJ (HYP_INT 2) (HYP_INT 0));
  H (MATCH_MP REAL_PROP_POS_INV) (HYP_INT 4);
  H (MATCH_MP REAL_LT_IMP_LE) (HYP_INT 0);
  H (MATCH_MP REAL_LE_RMUL) (H_RULE2 CONJ (HYP_INT 11) (HYP_INT 0));
  H (REWRITE_RULE [GSYM REAL_MUL_ASSOC]) (HYP_INT 0);
  H (MATCH_MP REAL_MK_NZ_POS) (HYP_INT 8);
  H (MATCH_MP REAL_MUL_RINV) (HYP_INT 0);
  H_REWRITE_RULE [HYP_INT 0; THM REAL_MUL_RID] (HYP_INT 2);
  H (MATCH_MP REAL_LE_TRANS) (H_RULE2 CONJ (HYP_INT 7) (HYP_INT 0));
  ASM_REWRITE_TAC [interval]];
|miz}));;



test();;


(* conversion for interval *)

(* ------------------------------------------------------------------ *)
(*   Take a term x of type real.  Convert to a thm of the form        *)
(*   interval x f eps                                                 *)
(*                                                                    *)
(* ------------------------------------------------------------------ *)

let DOUBLE_CONV_FILE=true;;

let add_test,test = new_test_suite();;

(* Num package docs at http://caml.inria.fr/ocaml/htmlman/libref/Num.html *)

(* ------------------------------------------------------------------ *)
(* num_exponent
   Take the absolute value of input.
   Write it as a*2^k, where 1 <= a < 2, return k.

   Except:
   num_exponent (num 0) is -1.
*)
let (num_exponent:Num.num -> Num.num) =
  fun a ->
    let afloat = float_of_num (abs_num a) in
    num ((snd (frexp afloat)) - 1);;

(*test*)let f (u,v) = ((num_exponent u) =(num v)) in
    add_test("num_exponenwt",
                forall f
    [num 1,0; num 65,6; num (-65),6;
     num 0,-1; (num 3)//(num 4),-1]);;
(* ------------------------------------------------------------------ *)

let dest_unary op tm =
  try let xop,r = dest_comb tm in
      if xop = op then r else fail()
  with Failure _ -> failwith "dest_unary";;


(* ------------------------------------------------------------------ *)


(* finds a nearby (outward-rounded) num with only prec_b significant bits *)
let (round_outward: int -> Num.num -> Num.num) =
  fun prec_b a ->
    let b = abs_num a in
    let sign = if (a =/ b) then I else minus_num in
    let throw_bits = Num.max_num (num 0) ((num_exponent b)-/ (num prec_b)) in
    let twoexp = power_num (num 2) throw_bits  in
    (sign (ceiling_num (b // twoexp)))*/twoexp;;

let (round_inward: int-> Num.num -> Num.num) =
  fun prec_b a ->
    let b = abs_num a in
    let sign = if (a=/b) then I else minus_num in
    let throw_bits = Num.max_num (num 0) ((num_exponent b)-/ (num prec_b)) in
    let twoexp = power_num (num 2) throw_bits  in
    (sign (floor_num (b // twoexp)))*/twoexp;;

let round_rat bprec n =
  let b = abs_num n in
  let sign = if (b =/ n) then I else minus_num in
  let powt  = ((num 2) **/ (num bprec)) in
  sign ((round_outward bprec (Num.ceiling_num (b */ powt)))//powt);;

let round_inward_rat bprec n =
  let b = abs_num n in
  let sign = if (b =/ n) then I else minus_num in
  let powt  = ((num 2) **/ (num bprec)) in
  sign ((round_inward bprec (Num.floor_num (b */ powt)))//powt);;

let (round_outward_float: int -> float -> Num.num) =
 fun  bprec f ->
  if (f=0.0) then (num 0) else
  begin
    let b = float_fabs f in
    let sign = if (f >= 0.0) then I else minus_num in
    let (x,n) = frexp b in
    let u = int_of_float( ceil (ldexp x bprec)) in
    sign ((num u)*/ ((num 2) **/ (num (n - bprec))))
  end;;

let (round_inward_float: int -> float -> Num.num) =
 fun  bprec f ->
  if (f=0.0) then (num 0) else
  begin
    (* avoid overflow on 30 bit integers *)
    let bprec = if (bprec > 25) then 25 else bprec in
    let b = float_fabs f in
    let sign = if (f >= 0.0) then I else minus_num in
    let (x,n) = frexp b in
    let u = int_of_float( floor (ldexp x bprec)) in
    sign ((num u)*/ ((num 2) **/ (num (n - bprec))))
  end;;

(* ------------------------------------------------------------------ *)

(* This doesn't belong here.  A general term substitution function *)
let SUBST_TERM sublist tm =
  rhs (concl ((SPECL (map fst sublist)) (GENL (map snd sublist)
                                          (REFL tm))));;

add_test("SUBST_TERM",
 SUBST_TERM [(`#1`,`a:real`);(`#2`,`b:real`)] (`a +. b +. c`) =
 `#1 + #2 + c`);;

(* ------------------------------------------------------------------ *)

(* take a term of the form `interval x f ex` and clean up the f and ex *)

let INTERVAL_CLEAN_CONV:conv =
  fun interv ->
    let (ixf,ex) = dest_comb interv in
    let (ix,f) = dest_comb ixf in
    let fthm = FLOAT_CONV f in
    let exthm = FLOAT_CONV ex in
    let ixfthm = AP_TERM ix fthm in
    MK_COMB (ixfthm, exthm);;

(*test*) add_test("INTERVAL_CLEAN_CONV",
  let testval = INTERVAL_CLEAN_CONV `interval ((&.1) +. (&.1))
       (float (&:3) (&:4) +. (float (&:2) (--: (&:3))))
       (float (&:1) (&:2) *. (float (&:3) (--: (&:2))))` in
  let hypval = hyp testval in
  let concval = concl testval in
        (length hypval = 0) &&
        concval =
     `interval (&1 + &1) (float (&:3) (&:4) + float (&:2) (--: (&:3)))
     (float (&:1) (&:2) * float (&:3) (--: (&:2))) =
     interval (&1 + &1) (float (&:386) (--: (&:3))) (float (&:3) (&:0))`
                  );;

(* ------------------------------------------------------------------ *)
(*   GENERAL lemmas                                                   *)
(* ------------------------------------------------------------------ *)


(* verifies statement of the form `float a b = float a' b'` *)

let FLOAT_EQ = Miz3_inline.prove(
  `!a b a' b'.  (float a b = (float a'  b')) <=>
        ((float a b) -. (float a' b') = (&.0))`,("@binding:Jordan/float.ml:1203:4:FLOAT_EQ:0", {miz|forall a b a' b'.
    float a b = float a' b' <=> float a b - float a' b' = &0 by MESON_TAC [REAL_SUB_0];
|miz}));;

let FLOAT_LT = Miz3_inline.prove(
  `!a b a' b'. (float a b <. (float a' b')) <=>
        ((&.0) <. (float a' b') -. (float a b))`,("@binding:Jordan/float.ml:1207:4:FLOAT_LT:0", {miz|forall a b a' b'.
    float a b < float a' b' <=> &0 < float a' b' - float a b by MESON_TAC [REAL_SUB_LT];
|miz}));;

let FLOAT_LE = Miz3_inline.prove(
  `!a b a' b'. (float a b <=. (float a' b')) <=>
        ((&.0) <=. (float a' b') -. (float a b))`,("@binding:Jordan/float.ml:1211:4:FLOAT_LE:0", {miz|forall a b a' b'.
    float a b <= float a' b' <=> &0 <= float a' b' - float a b by MESON_TAC [REAL_SUB_LE];
|miz}));;

let TWOPOW_MK_POS = Miz3_inline.prove(
  `!a. (&.0 <. ( twopow a))`,
("@binding:Jordan/float.ml:1215:4:TWOPOW_MK_POS:0", {miz|forall a. &0 < twopow a by EVERY
  [GEN_TAC;
  CHOOSE_TAC (SPEC (parse_term "a:int") INT_REP2);
  POP_ASSUM DISJ_CASES_TAC;
  ASM_REWRITE_TAC [TWOPOW_POS; TWOPOW_NEG];
  TRY (MATCH_MP_TAC REAL_INV_POS);
  MATCH_MP_TAC REAL_POW_LT;
  REAL_ARITH_TAC];
|miz}));;

let TWOPOW_NZ = Miz3_inline.prove(
  `!a. ~(twopow a = (&.0))`,
  ("@binding:Jordan/float.ml:1227:4:TWOPOW_NZ:0", {miz|forall a. ~(twopow a = &0)
proof
  let a be int;
qed by ACCEPT_TAC
  (MATCH_MP REAL_MK_NZ_POS (SPEC (parse_term "a:int") TWOPOW_MK_POS));
|miz}));;

let FLOAT_ZERO = Miz3_inline.prove(
  `!a b. (float a b = (&.0)) <=> (a = (&:0))`,
("@binding:Jordan/float.ml:1232:4:FLOAT_ZERO:0", {miz|forall a b. float a b = &0 <=> a = &:0 by EVERY
  [REWRITE_TAC [float; REAL_ENTIRE; INT_OF_NUM_DEST]; MESON_TAC [TWOPOW_NZ]];
|miz}));;

let INT_ZERO = Miz3_inline.prove(
  `!n. ((&:n = (&:0)) = (n=0))`,("@binding:Jordan/float.ml:1239:4:INT_ZERO:0", {miz|forall n. &:n = &:0 <=> n = 0 by REWRITE_TAC [INT_OF_NUM_EQ];
|miz}));;

let INT_ZERO_NEG=Miz3_inline.prove(
  `!n. ((--: (&:n) = (&:0))) <=> (n=0)`,
    ("@binding:Jordan/float.ml:1242:4:INT_ZERO_NEG:0", {miz|forall n. --: (&:n) = &:0 <=> n = 0 by REWRITE_TAC [INT_NEG_EQ_0; INT_ZERO];
|miz}));;

let FLOAT_NN = Miz3_inline.prove(
  `!a b. ((&.0) <=. (float a b)) <=> (&:0 <=: a)`,
("@binding:Jordan/float.ml:1246:4:FLOAT_NN:0", {miz|forall a b. &0 <= float a b <=> &:0 <=: a by EVERY
  [REWRITE_TAC [float; INT_OF_NUM_DEST];
  REP_GEN_TAC;
  thenl_ EQ_TAC
    [EVERY
       [DISCH_ALL_TAC;
       INPUT_COMBO
         [THM REAL_PROP_NN_RCANCEL;
         (THM (SPEC (parse_term "b:int") TWOPOW_MK_POS)) &&& (HYP "0")];
       ASM_MESON_TAC [int_le; int_of_num_th]];
    EVERY
      [DISCH_ALL_TAC;
      INPUT_COMBO
        [THM REAL_PROP_NN_POS; THM (SPEC (parse_term "b:int") TWOPOW_MK_POS)];
      INPUT_COMBO [THM int_of_num_th; THM int_le; HYP "0"];
      INPUT_COMBO [THM REAL_PROP_NN_MUL2; (HYP "2") &&& (HYP "1")];
      ASM_REWRITE_TAC []]]];
|miz}));;

let INT_NN = (Miz3_inline.theorem "@binding:Jordan/float.ml:1263:4:INT_NN:0" {miz|!(n:num).
    (int_le:int->int->bool) ((int_of_num:num->int)0)
    ((int_of_num:num->int)(n:num)) [1] by ACCEPT_TAC (INT_POS);
|miz});;

let INT_NN_NEG = Miz3_inline.prove(`!n. ((&:0) <=: (--:(&:n))) <=> (n = 0)`,
  ("@binding:Jordan/float.ml:1265:4:INT_NN_NEG:0", {miz|forall n. &:0 <=: --: (&:n) <=> n = 0 by (REWRITE_TAC [INT_NEG_GE0; INT_OF_NUM_LE] THEN ARITH_TAC);
|miz})
                      );;

let FLOAT_POS = Miz3_inline.prove(`!a b. ((&.0) <. (float a b)) <=> (&:0 <: a)`,
  ("@binding:Jordan/float.ml:1269:4:FLOAT_POS:0", {miz|forall a b. &0 < float a b <=> &:0 <: a by MESON_TAC [FLOAT_NN; FLOAT_ZERO; INT_LT_LE; REAL_LT_LE];
|miz}));;

let INT_POS' = Miz3_inline.prove(`!n. (&:0) <: (&:n) <=> (~(n=0) )`,
  ("@binding:Jordan/float.ml:1272:4:INT_POS':0", {miz|forall n. &:0 <: &:n <=> ~(n = 0) by (REWRITE_TAC [INT_OF_NUM_LT] THEN ARITH_TAC);
|miz}));;

let INT_POS_NEG =Miz3_inline.prove(`!n. ((&:0) <: (--:(&:n))) <=> F`,
  ("@binding:Jordan/float.ml:1275:4:INT_POS_NEG:0", {miz|forall n. &:0 <: --: (&:n) <=> false by (REWRITE_TAC [INT_OF_NUM_LT] THEN ARITH_TAC);
|miz}));;

let RAT_LEMMA1_SUB = Miz3_inline.prove(`~(y1 = &0) /\ ~(y2 = &0) ==>
      ((x1 / y1) - (x2 / y2) = (x1 * y2 - x2 * y1) * inv(y1) * inv(y2))`,
  ("@binding:Jordan/float.ml:1278:4:RAT_LEMMA1_SUB:0", {miz|parameter x1 x2 y1 y2 be real;
~(y1 = &0) /\ ~(y2 = &0)
==> x1 / y1 - x2 / y2 = (x1 * y2 - x2 * y1) * inv y1 * inv y2 by EVERY
  [REWRITE_TAC [real_div];
  REWRITE_TAC [real_sub; GSYM REAL_MUL_LNEG];
  REWRITE_TAC [GSYM real_div];
  SIMP_TAC [RAT_LEMMA1];
  DISCH_TAC;
  MESON_TAC [real_div]];
|miz}));;

let INTERVAL_0 = Miz3_inline.prove(`! a f ex. (interval a f ex <=> (&.0 <= (ex - (abs (a -. f)))))`,
   ("@binding:Jordan/float.ml:1287:4:INTERVAL_0:0", {miz|forall a f ex. interval a f ex <=> &0 <= ex - abs (a - f) by MESON_TAC [interval; REAL_SUB_LE];
|miz}));;



let ABS_NUM = Miz3_inline.prove (`!m n. abs (&. n -. (&. m)) = &.((m-|n) + (n-|m))`,
  ("@binding:Jordan/float.ml:1292:4:ABS_NUM:0", {miz|!(m:num) (n:num).
    (real_abs:real->real)
    ((real_sub:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_of_num:num->real)(m:num))) =
    (real_of_num:num->real)((m:num) - (n:num) + (n:num) - (m:num)) [1]
proof
  !(n:num) (m:num).
      (real_abs:real->real)
      ((real_sub:real->real->real) ((real_of_num:num->real)(n:num))
      ((real_of_num:num->real)(m:num))) =
      (real_of_num:num->real)((m:num) - (n:num) + (n:num) - (m:num)) [2]
  proof
    let n m be num;
    (m:num) < (n:num)
    ==> (real_abs:real->real)
        ((real_sub:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)(m:num))) =
        (real_of_num:num->real)((m:num) - (n:num) + (n:num) - (m:num)) [3]
    proof
      assume (m:num) < (n:num) [4];
    qed by MIZ3_HOL_CONTEXT [""] (EVERY
  [LABEL_ALL_TAC;
  H_REWRITE_RULE [THM (GSYM REAL_OF_NUM_LT)] (HYP "0");
  LABEL_ALL_TAC;
  H_ONCE_REWRITE_RULE [THM (GSYM REAL_SUB_LT)] (HYP "1");
  LABEL_ALL_TAC;
  H_MATCH_MP (THM REAL_LT_IMP_LE) (HYP "2");
  LABEL_ALL_TAC;
  H_REWRITE_RULE [THM (GSYM ABS_REFL)] (HYP "3");
  ASM_REWRITE_TAC [];
  H_MATCH_MP (THM LT_IMP_LE) (HYP "0");
  ASM_SIMP_TAC [REAL_OF_NUM_SUB];
  REWRITE_TAC [REAL_OF_NUM_EQ];
  ONCE_REWRITE_TAC
    [ARITH_RULE (parse_term "!x:num y:num. (x = y) = (y  = x)")];
  REWRITE_TAC [EQ_ADD_RCANCEL_0];
  ASM_REWRITE_TAC [SUB_EQ_0]]),4;
    (n:num) <= (m:num)
    ==> (real_abs:real->real)
        ((real_sub:real->real->real) ((real_of_num:num->real)(n:num))
        ((real_of_num:num->real)(m:num))) =
        (real_of_num:num->real)((m:num) - (n:num) + (n:num) - (m:num)) [5]
    proof
      assume (n:num) <= (m:num) [6];
    qed by MIZ3_HOL_CONTEXT [""] (EVERY
  [LABEL_ALL_TAC;
  H_REWRITE_RULE [THM (GSYM REAL_OF_NUM_LE)] (HYP "0");
  LABEL_ALL_TAC;
  H_ONCE_REWRITE_RULE [THM (GSYM REAL_SUB_LE)] (HYP "1");
  LABEL_ALL_TAC;
  H_REWRITE_RULE [THM (GSYM ABS_REFL)] (HYP "2");
  ONCE_REWRITE_TAC [GSYM REAL_ABS_NEG];
  REWRITE_TAC [REAL_ARITH (parse_term "!x y. --.(x -. y) = (y-x)")];
  ASM_REWRITE_TAC [];
  ASM_SIMP_TAC [REAL_OF_NUM_SUB];
  REWRITE_TAC [REAL_OF_NUM_EQ];
  ONCE_REWRITE_TAC
    [ARITH_RULE (parse_term "!x:num y:num. (x = y) <=> (y  = x)")];
  REWRITE_TAC [EQ_ADD_LCANCEL_0];
  ASM_REWRITE_TAC [SUB_EQ_0]]),6;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (DISJ_CASES_TAC (SPECL [parse_term "m:num"; parse_term "n:num"] LTE_CASES)),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let INTERVAL_TO_LESS = Miz3_inline.prove(
  `!a f ex b g ey. ((interval a f ex) /\ (interval b g ey) /\
      (&.0 <. (g -. (ey +. ex +. f)))) ==> (a <. b)`,
   ("@binding:Jordan/float.ml:1327:4:INTERVAL_TO_LESS:0", {miz|!(a:real) (f:real) (ex:real) (b:real) (g:real) (ey:real).
    (interval:real->real->real->bool) (a:real) (f:real) (ex:real) /\
    (interval:real->real->real->bool) (b:real) (g:real) (ey:real) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_sub:real->real->real) (g:real)
    ((real_add:real->real->real) (ey:real)
    ((real_add:real->real->real) (ex:real) (f:real))))
    ==> (real_lt:real->real->bool) (a:real) (b:real) [1] by exec_tactic "let lemma1 =\n  REAL_ARITH\n    (parse_term\n       \"!ex ey f g. (&.0 <.\\n     (g -. (ey +. ex +. f))) ==> ((f +. ex)<. (g -. ey)) \") in\nEVERY\n  [REPEAT GEN_TAC;\n  DISCH_ALL_TAC;\n  H_MATCH_MP (THM lemma1) (HYP \"2\");\n  H_MATCH_MP (THM INTERVAL_MAX) (HYP \"0\");\n  H_MATCH_MP (THM INTERVAL_MIN) (HYP \"1\");\n  LABEL_ALL_TAC;\n  H_MATCH_MP (THM REAL_LET_TRANS) (H_RULE2 CONJ (HYP \"4\") (HYP \"5\"));\n  LABEL_ALL_TAC;\n  H_MATCH_MP (THM REAL_LTE_TRANS) (H_RULE2 CONJ (HYP \"6\") (HYP \"3\"));\n  ASM_REWRITE_TAC []]";
|miz}));;

let ABS_TO_INTERVAL = Miz3_inline.prove(
  `!c u k. (abs (c - u) <=. k) ==> (!f g ex ey.((interval u f ex) /\ (interval k g ey) ==> (interval c f (g+.ey+.ex))))`,
   ("@binding:Jordan/float.ml:1345:4:ABS_TO_INTERVAL:0", {miz|forall c u k.
    abs (c - u) <= k
    ==> (forall f g ex ey.
             interval u f ex /\ interval k g ey
             ==> interval c f (g + ey + ex)) by EVERY
  [REWRITE_TAC [interval];
  DISCH_ALL_TAC;
  REPEAT GEN_TAC;
  DISCH_ALL_TAC;
  ONCE_REWRITE_TAC [REAL_ARITH (parse_term "c -. f = (c-. u) + (u-. f)")];
  ONCE_REWRITE_TAC [REAL_ADD_ASSOC];
  ASSUME_TAC (SPECL [parse_term "c-.u"; parse_term "u-.f"] ABS_TRIANGLE);
  IMP_RES_THEN ASSUME_TAC
    (REAL_ARITH (parse_term "||.(k-.g) <=. ey ==> (k <=. (g +. ey))"));
  MATCH_MP_TAC
    (REAL_ARITH
       (parse_term
          "(?a b.((x <=. (a+.b)) /\\ (a <=. u) /\\ (b <=. v)))  ==> (x <=. (u +. v))"));
  EXISTS_TAC (parse_term "abs (c-.u)");
  EXISTS_TAC (parse_term "abs(u-.f)");
  ASM_REWRITE_TAC [];
  ASM_MESON_TAC [REAL_LE_TRANS]];
|miz}));;


(* end of general lemmas *)
(* ------------------------------------------------------------------ *)


(* ------------------------------------------------------------------ *)
(* Cache of computed constants (abs (c - u) <= k)  *)
(* ------------------------------------------------------------------ *)

let calculated_constants = ref ([]:(term*thm) list);;

let add_real_constant ineq =
  try(
  let (abst,k) = dest_binop `(<=.)` (concl ineq) in
  let (absh,cmu) = dest_comb abst in
  let (c,u) = dest_binop `(-.)` cmu in
  calculated_constants := (c,ineq)::(!calculated_constants))
  with _ ->
  (try(
  let (c,f,ex) = dest_interval (concl ineq) in
  calculated_constants :=  (c,ineq)::(!calculated_constants))
  with _ -> failwith "calculated_constants format : abs(c - u) <= k");;

let get_real_constant tm =
  assoc tm !calculated_constants;;

let remove_real_constant tm =
  calculated_constants :=
    filter (fun t -> not ((fst t) = tm)) !calculated_constants;;



(* ------------------------------------------------------------------ *)

(* term of the form '&.n'. Assume error checking done already. *)
let INTERVAL_OF_NUM:conv =
  fun tm ->
    let tm1 = snd (dest_comb tm) in
    let th1 = (ARITH_REWRITE_CONV[] tm1) in
    ONCE_REWRITE_RULE[AP_TERM `&.` (GSYM th1)]
      (SPEC (rhs (concl th1)) INTERVAL_NUM);;

add_test("INTERVAL_OF_NUM",
   dest_thm (INTERVAL_OF_NUM `&.3`) = ([],
   `interval (&3) (float (&:3) (&:0)) (float (&:0) (&:0))`));;

(* term of the form `--. (&.n)`.  Assume format checking already done. *)
let INTERVAL_OF_NEG:conv =
  fun tm ->
    let (sign,u) = dest_comb tm in
    let _ = assert(sign = `--.`) in
    let (amp,tm1) = (dest_comb u) in
    let _ = assert(amp = `&.`) in
    let th1 = (ARITH_REWRITE_CONV[] tm1) in
    ONCE_REWRITE_RULE[FLOAT_NEG] (
    ONCE_REWRITE_RULE[INTERVAL_NEG] (
    ONCE_REWRITE_RULE[AP_TERM `&.` (GSYM th1)] (
       (SPEC (rhs (concl th1)) INTERVAL_NUM))));;

add_test("INTERVAL_OF_NEG",
   dest_thm (INTERVAL_OF_NEG `--.(&. (3+4))`) =
   ([],`interval( --.(&.(3 + 4)) )
      (float (--: (&:7)) (&:0)) (float (&:0) (&:0))`));;

(* ------------------------------------------------------------------ *)

let INTERVAL_TO_LESS_CONV = fun thm1 thm2 ->
   let (a,f,ex) = dest_interval (concl thm1) in
   let (b,g,ey) = dest_interval (concl thm2) in
   let rthm = ASSUME `!f g ex ey. (&.0 <. (g -. (ey +. ex +. f)))` in
   let rspec = concl (SPECL [f;g;ex;ey] rthm) in
   let rspec_simp = FLOAT_CONV (snd (dest_binop `(<.)` rspec)) in
   let rthm2 = prove (rspec,REWRITE_TAC[rspec_simp;FLOAT_POS;INT_POS';
                                        INT_POS_NEG] THEN ARITH_TAC) in
   let fthm = CONJ thm1 (CONJ thm2 rthm2) in
   MATCH_MP INTERVAL_TO_LESS fthm;;

add_test("INTERVAL_TO_LESS_CONV",
  let thm1 = ASSUME
   `interval (#0.1) (float (&:1) (--: (&:1))) (float (&:1) (--: (&:2)))` in
  let thm2 = ASSUME `interval (#7) (float (&:4) (&:1)) (float (&:1) (&:0))` in
  let thm3 = INTERVAL_TO_LESS_CONV thm1 thm2 in
    concl thm3 = `#0.1 <. (#7)`);;

add_test("INTERVAL_TO_LESS_CONV2",
   let (h,c) = dest_thm (INTERVAL_TO_LESS_CONV
     (INTERVAL_OF_NUM `&.3`) (INTERVAL_OF_NUM `&.8`)) in
     (h=[]) && (c = `&.3 <. (&.8)`));;

(* ------------------------------------------------------------------ *)

(* conversion for DEC <= posfloat and posfloat <= DEC *)

let lemma1 = Miz3_inline.prove(
  `!n m p. ((&.p/(&.m)) <= (&.n)) <=> ((&.p/(&.m)) <= (&.n)/(&.1))`,
  ("@binding:Jordan/float.ml:1456:4:lemma1:0", {miz|forall n m p. &p / &m <= &n <=> &p / &m <= &n / &1 by MESON_TAC [REAL_DIV_1];
|miz}));;

let lemma2 = Miz3_inline.prove(
  `!n m p. ((&.p) <= ((&.n)/(&.m))) <=> ((&.p/(&.1)) <= (&.n)/(&.m))`,
  ("@binding:Jordan/float.ml:1460:4:lemma2:0", {miz|forall n m p. &p <= &n / &m <=> &p / &1 <= &n / &m by MESON_TAC [REAL_DIV_1];
|miz}));;

let lemma3 = Miz3_inline.prove(`!a b c d. (
   ((0<b) /\ (0<d) /\ (a*d <=| c*b))
    ==> (&.a/(&.b) <=. ((&.c)/(&.d))))`,
   ("@binding:Jordan/float.ml:1464:4:lemma3:0", {miz|forall a b c d. 0 < b /\ 0 < d /\ a * d <= c * b ==> &a / &b <= &c / &d by EVERY
  [REPEAT GEN_TAC;
  DISCH_ALL_TAC;
  ASM_SIMP_TAC [RAT_LEMMA4; REAL_LT; REAL_OF_NUM_MUL; REAL_LE]];
|miz}));;

let DEC_FLOAT = EQT_ELIM o
   ARITH_SIMP_CONV[DECIMAL;float;TWOPOW_POS;TWOPOW_NEG;GSYM real_div;
       REAL_OF_NUM_POW;INT_NUM_REAL;REAL_OF_NUM_MUL;
       lemma1;lemma2;lemma3];;

add_test("DEC_FLOAT",
   let f c x =
      dest_thm (c x) = ([],x) in
   ((f DEC_FLOAT `#10.0 <= (float (&:3) (&:2))`) &&
    (f DEC_FLOAT `#10 <= (float (&:3) (&:2))`) &&
    (f DEC_FLOAT `#0.1 <= (float (&:1) (--: (&:2)))`) &&
    (f DEC_FLOAT `float (&:3) (&:2) <= (#13.0)`) &&
    (f DEC_FLOAT `float (&:3) (&:2) <= (#13)`) &&
    (f DEC_FLOAT `float (&:1) (--: (&:2)) <= (#0.3)`)));;
(* ------------------------------------------------------------------ *)
(* conversion for float inequalities *)

let FLOAT_INEQ_CONV t =
  let thm1=  (ONCE_REWRITE_CONV[GSYM REAL_SUB_LT;GSYM REAL_SUB_LE] t) in
  let rhsx= rhs (concl thm1) in
  let thm2= prove(rhsx,REWRITE_TAC[FLOAT_CONV (snd (dest_comb rhsx))] THEN
                    REWRITE_TAC[FLOAT_NN;FLOAT_POS;INT_NN;INT_NN_NEG;
                       INT_POS';INT_POS_NEG] THEN ARITH_TAC) in
  REWRITE_RULE[GSYM thm1] thm2;;

let t1 = `(float (&:3) (&:0)) +. (float (&:4) (&:0)) <. (float (&:8) (&:1))`;;


add_test("FLOAT_INEQ_CONV",
  let f c x =
    dest_thm (c x) = ([],x) in
  let t1 =
   `(float (&:3) (&:0)) +. (float (&:4) (&:0)) <. (float (&:8) (&:1))` in
    ((f FLOAT_INEQ_CONV t1)));;




(* ------------------------------------------------------------------ *)

(* converts a DECIMAL TO A THEOREM *)

let INTERVAL_MINMAX = Miz3_inline.prove(`!x f ex.
   ((f -. ex) <= x) /\ (x <=. (f +. ex)) ==> (interval x f ex)`,
   ("@binding:Jordan/float.ml:1513:4:INTERVAL_MINMAX:0", {miz|forall x f ex. f - ex <= x /\ x <= f + ex ==> interval x f ex by EVERY [REPEAT GEN_TAC; REWRITE_TAC [interval; ABS_BOUNDS]; REAL_ARITH_TAC];
|miz}));;


let INTERVAL_OF_DECIMAL bprec dec =
  let a_num = dest_decimal dec in
  let f_num = round_rat bprec a_num in
  let ex_num = round_rat bprec (Num.abs_num (f_num -/ a_num)) in
  let _ = assert (ex_num <=/ f_num) in
  let f = mk_float f_num in
  let ex= mk_float ex_num in
  let fplus_ex = FLOAT_CONV (mk_binop `(+.)` f ex) in
  let fminus_ex= FLOAT_CONV (mk_binop `(-.)` f ex) in
  let fplus_term = rhs (concl fplus_ex) in
  let fminus_term = rhs (concl fminus_ex) in
  let th1 = DEC_FLOAT (mk_binop `(<=.)` fminus_term dec) in
  let th2 = DEC_FLOAT (mk_binop `(<=.)` dec fplus_term) in
  let intv = mk_interval dec f ex in
  EQT_ELIM (SIMP_CONV[INTERVAL_MINMAX;fplus_ex;fminus_ex;th1;th2] intv);;

add_test("INTERVAL_OF_DECIMAL",
  let (h,c) = dest_thm (INTERVAL_OF_DECIMAL 4 `#36.1`) in
  let (x,f,ex) = dest_interval c in
   (h=[]) && (x = `#36.1`));;

add_test("INTERVAL_OF_DECIMAL2",
 can (fun() -> INTERVAL_TO_LESS_CONV (INTERVAL_OF_DECIMAL 4 `#33.33`)
  (INTERVAL_OF_DECIMAL 4 `#36.1`)) ());;

(*--------------------------------------------------------------------*)
(*   functions to check format.                                       *)
(*   There are various implicit rules:                                *)
(*   NUMERAL is followed by bits and no other kind of num, etc.       *)
(*   FLOAT a b, both a and b are &:NUMERAL or --:&:NUMERAL, etc.      *)
(*--------------------------------------------------------------------*)


(* converts exceptions to false *)
let falsify_ex f x = try (f x) with _ -> false;;

let is_bits_format  =
    let rec format x =
    if (x = `_0`) then true
    else let (h,t) = dest_comb x  in
      (((h = `BIT1`) || (h = `BIT0`)) && (format t))
    in falsify_ex format;;

let is_numeral_format =
    let fn x =
    let (h,t) = dest_comb x in
      ((h = `NUMERAL`) && (is_bits_format t)) in
    falsify_ex fn;;

let is_decimal_format  =
    let fn x =
      let (t1,t2) = dest_binop `DECIMAL` x in
        ((is_numeral_format t1) && (is_numeral_format t2)) in
    falsify_ex fn;;

let is_pos_int_format =
    let fn x =
      let (h,t) = dest_comb x in
       (h = ` &: `) && (is_numeral_format t) in
    falsify_ex fn;;

let is_neg_int_format =
    let fn x =
      let (h,t) = dest_comb x in
        (h = ` --: `) && (is_pos_int_format t) in
      falsify_ex fn;;

let is_int_format x =
  (is_neg_int_format x) || (is_pos_int_format x);;

let is_float_format =
    let fn x =
      let (t1,t2) = dest_binop `float` x in
      (is_int_format t1) && (is_int_format t2) in
    falsify_ex fn;;

let is_interval_format =
  let fn x =
    let (a,b,c) = dest_interval x in
      (is_float_format b) && (is_float_format c) in
    falsify_ex fn;;

let is_neg_real =
  let fn x =
     let (h,t) = dest_comb x in
      (h= `--.`) in
    falsify_ex fn;;

let is_real_num_format =
  let fn x =
    let (h,t) = dest_comb x in
      (h=`&.`) && (is_numeral_format t) in
  falsify_ex fn;;

let is_comb_of t u =
  let fn t u =
    t = (fst (dest_comb u)) in
  try (fn t u) with failure -> false;;

(* ------------------------------------------------------------------ *)
(* Heron's formula for the square root of A
   Return a value x that is always at most the actual square root
   and such that abs (x  - A/x ) < epsilon *)

let rec heron_sqrt depth A x eps =
    let half = (num 1)//(num 2) in
    if (depth <= 0) then raise (Failure "sqrt recursion depth exceeded") else
    if (Num.abs_num (x -/ (A//x) ) </ eps) && (x*/ x >=/ A)  then (A//x) else
    let x' = half */ (x +/ (A//x)) in
    heron_sqrt (depth -1) A x' eps;;

let INTERVAL_OF_TWOPOW = Miz3_inline.prove(
   `!n. interval (twopow n) (float (&:1) n) (float (&:0) (&:0))`,
   ("@binding:Jordan/float.ml:1631:4:INTERVAL_OF_TWOPOW:0", {miz|forall n. interval (twopow n) (float (&:1) n) (float (&:0) (&:0)) by (REWRITE_TAC [interval; float; int_of_num_th] THEN REAL_ARITH_TAC);
|miz})
   );;

(* ------------------------------------------------------------------ *)

let rec INTERVAL_OF_TERM bprec tm =
  (* treat cached values first *)
  if (can get_real_constant tm) then
    begin
    try(
    let int_thm = get_real_constant tm in
    if (can dest_interval (concl int_thm)) then int_thm
    else (
    let absthm = get_real_constant tm in
    let (abst,k) = dest_binop `(<=.)` (concl absthm) in
    let (absh,cmu) = dest_comb abst in
    let (c,u) = dest_binop `(-.)` cmu in
    let intk = INTERVAL_OF_TERM bprec k in
    let intu = INTERVAL_OF_TERM bprec u in
    let thm1 = MATCH_MP ABS_TO_INTERVAL absthm in
    let thm2 = MATCH_MP thm1 (CONJ intu intk) in
    let (_,f,ex)= dest_interval (concl thm2) in
    let fthm = FLOAT_CONV f in
    let exthm = FLOAT_CONV ex in
    let thm3 = REWRITE_RULE[fthm;exthm] thm2 in
    (add_real_constant thm3; thm3)
    ))
    with _ -> failwith "INTERVAL_OF_TERM : CONSTANT"
    end
  else if (is_real_num_format tm) then (INTERVAL_OF_NUM tm)
  else if (is_decimal_format tm) then (INTERVAL_OF_DECIMAL bprec tm)
  (* treat negative terms *)
  else if (is_neg_real tm) then
    begin
    try(
    let (_,t) = dest_comb tm in
    let int1 = INTERVAL_OF_TERM bprec t in
    let (_,b,_) = dest_interval (concl int1) in
    let thm1  = FLOAT_CONV (mk_comb (`--.`, b)) in
    REWRITE_RULE[thm1] (ONCE_REWRITE_RULE[INTERVAL_NEG] int1))
    with _ -> failwith "INTERVAL_OF_TERM : NEG"
    end
  (* treat abs value *)
  else if (is_comb_of `||.` tm) then
    begin
      try(
      let (_,b) = dest_comb tm in
      let b_int = MATCH_MP INTERVAL_ABSV (INTERVAL_OF_TERM bprec b) in
      let (_,f,_) = dest_interval (concl b_int) in
      let thm1 = FLOAT_CONV f in
      REWRITE_RULE[thm1] b_int)
      with _ -> failwith "INTERVAL_OF_TERM : ABS"
    end
  (* treat twopow *)
  else if (is_comb_of `twopow` tm) then
    begin
      try(
      let (_,b) = dest_comb tm in
      SPEC b INTERVAL_OF_TWOPOW
      )
      with _ -> failwith "INTERVAL_OF_TERM : TWOPOW"
    end
  (* treat addition *)
  else if (can (dest_binop `(+.)`) tm) then
    begin
    try(
    let (a,b) = dest_binop `(+.)` tm in
    let a_int = INTERVAL_OF_TERM bprec a in
    let b_int = INTERVAL_OF_TERM bprec b in
    let c_int = MATCH_MP INTERVAL_ADD (CONJ a_int b_int) in
    let (_,f,ex) = dest_interval (concl c_int) in
    let thm1 = FLOAT_CONV f and thm2 = FLOAT_CONV ex in
    REWRITE_RULE[thm1;thm2] c_int)
    with _ -> failwith "INTERVAL_OF_TERM : ADD"
    end
  (* treat subtraction *)
  else if (can (dest_binop `(-.)`) tm) then
    begin
    try(
    let (a,b) = dest_binop `(-.)` tm in
    let a_int = INTERVAL_OF_TERM bprec a in
    let b_int = INTERVAL_OF_TERM bprec b in
    let c_int = MATCH_MP INTERVAL_SUB (CONJ a_int b_int) in
    let (_,f,ex) = dest_interval (concl c_int) in
    let thm1 = FLOAT_CONV f and thm2 = FLOAT_CONV ex in
    REWRITE_RULE[thm1;thm2] c_int)
    with _ -> failwith "INTERVAL_OF_TERM : SUB"
    end
  (* treat multiplication *)
  else if (can (dest_binop `( *. )`) tm) then
    begin
    try(
    let (a,b) = dest_binop `( *. )` tm in
    let a_int = INTERVAL_OF_TERM bprec a in
    let b_int = INTERVAL_OF_TERM bprec b in
    let c_int = MATCH_MP INTERVAL_MUL (CONJ a_int b_int) in
    let (_,f,ex) = dest_interval (concl c_int) in
    let thm1 = FLOAT_CONV f and thm2 = FLOAT_CONV ex in
    REWRITE_RULE[thm1;thm2] c_int)
    with _ -> failwith "INTERVAL_OF_TERM : MUL"
    end
  (* treat division : instantiate INTERVAL_DIV *)
  else if (can (dest_binop `( / )`) tm) then
    begin
    try(
    let (a,b) = dest_binop `( / )` tm in
    let a_int = INTERVAL_OF_TERM bprec a in
    let b_int = INTERVAL_OF_TERM bprec b in
    let (_,f,ex) = dest_interval (concl a_int) in
    let (_,g,ey) = dest_interval (concl b_int) in
    let f_num = dest_float f in
    let ex_num = dest_float ex in
    let g_num = dest_float g in
    let ey_num = dest_float ey in
    let h_num = round_rat bprec (f_num//g_num) in
    let h = mk_float h_num in
    let ez_rat = (ex_num +/ abs_num (f_num -/ (h_num*/ g_num))
        +/ (abs_num h_num */ ey_num))//((abs_num g_num) -/ (ey_num)) in
    let ez_num = round_rat bprec (ez_rat) in
    let _ = assert((ez_num >=/ (num 0))) in
    let ez = mk_float ez_num in
    let hyp1 = a_int in
    let hyp2 = b_int in
    let hyp3 = FLOAT_INEQ_CONV (mk_binop `(<.)` ey (mk_comb (`||.`,g))) in
    let thm = SPECL [a;f;ex;b;g;ey;h;ez] INTERVAL_DIV in
    let conj2 x = snd (dest_conj x) in
    let hyp4t = (conj2 (conj2 (conj2 (fst(dest_imp (concl thm)))))) in
    let hyp4 = FLOAT_INEQ_CONV hyp4t in
    let hyp_all = end_itlist CONJ [hyp1;hyp2;hyp3;hyp4] in
    MATCH_MP thm hyp_all)
    with _ -> failwith "INTERVAL_OF_TERM :DIV"
    end
  (* treat sqrt : instantiate INTERVAL_SSQRT *)
  else if (can (dest_unary `ssqrt`) tm) then
    begin
    try(
    let x = dest_unary `ssqrt` tm in
    let x_int = INTERVAL_OF_TERM bprec x in
    let (_,f,ex)  = dest_interval (concl x_int) in
    let f_num = dest_float f in
    let ex_num = dest_float ex in
    let fd_num = f_num -/ ex_num in
    let fe_f = Num.float_of_num fd_num in
    let apprx_sqrt = float_sqrt fe_f in
    (* put in heron's formula *)
    let v_num1 = round_inward_float 25 (apprx_sqrt) in
    let v_num = round_inward_rat bprec
         (heron_sqrt 10 fd_num v_num1 ((num 2) **/ (num (-bprec-4)))) in
    let u_num1 = round_inward_float 25
        (float_sqrt (float_of_num f_num)) in
    let u_num = round_inward_rat bprec
        (heron_sqrt 10 f_num u_num1 ((num 2) **/ (num (-bprec-4)))) in
    let ey_num = round_rat bprec (abs_num (f_num -/ (u_num */ u_num))) in
    let ez_num = round_rat bprec ((ex_num +/ ey_num)//(u_num +/ v_num)) in
    let (v,u) = (mk_float v_num,mk_float u_num) in
    let (ey,ez) = (mk_float ey_num,mk_float ez_num) in
    let thm = SPECL [x;f;ex;u;ey;ez;v] INTERVAL_SSQRT in
    let conjhyp = fst (dest_imp (concl thm)) in
    let [hyp6;hyp5;hyp4;hyp3;hyp2;hyp1] =
      let rec break_conj c acc =
        if (not(is_conj c)) then (c::acc) else
        let (u,v) = dest_conj c in break_conj v (u::acc) in
       (break_conj conjhyp []) in
    let thm2 = prove(hyp2,REWRITE_TAC[interval] THEN
                       (CONV_TAC FLOAT_INEQ_CONV)) in
    let thm3 = FLOAT_INEQ_CONV hyp3 in
    let thm4 = FLOAT_INEQ_CONV hyp4 in
    let float_tac = REWRITE_TAC[FLOAT_NN;FLOAT_POS;INT_NN;INT_NN_NEG;
                       INT_POS';INT_POS_NEG] THEN ARITH_TAC in
    let thm5 = prove( hyp5,float_tac) in
    let thm6 = prove( hyp6,float_tac) in
    let ant  = end_itlist CONJ[x_int;thm2;thm3;thm4;thm5;thm6] in
    MATCH_MP thm ant
    )
    with _ -> failwith "INTERVAL_OF_TERM : SSQRT"
    end
  else failwith "INTERVAL_OF_TERM : case not installed";;


let real_ineq bprec tm =
  let (t1,t2) = dest_binop `(<.)` tm in
  let int1 = INTERVAL_OF_TERM bprec t1 in
  let int2 = INTERVAL_OF_TERM bprec t2 in
  INTERVAL_TO_LESS_CONV int1 int2;;

pop_priority();;



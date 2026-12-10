(* ------------------------------------------------------------------------- *)
(* Condense subdivision by removing points with no relevant zeros.           *)
(* ------------------------------------------------------------------------- *)

let real_cases = Miz3_inline.prove(`!x y. x < y \/ (x = y) \/ y < x`,("@binding:Rqe/condense_thms.ml:5:4:real_cases:0", {miz|!(x:real) (y:real).
    (real_lt:real->real->bool) (x:real) (y:real) \/
    (x:real) = (y:real) \/
    (real_lt:real->real->bool) (y:real) (x:real) [1] by REAL_ARITH_TAC;
|miz}));;

let gt_aux = Miz3_inline.prove(
  `!x. (x1 < x2 /\ x2 < x3) /\ ((x1 < x /\ x < x2) \/ (x = x2) \/ (x2 < x /\ x < x3)) ==> x1 < x /\ x < x3`,
   ("@binding:Rqe/condense_thms.ml:7:4:gt_aux:0", {miz|parameter x2 x1 x3 be real;
!(x:real).
    ((real_lt:real->real->bool) (x1:real) (x2:real) /\
     (real_lt:real->real->bool) (x2:real) (x3:real)) /\
    ((real_lt:real->real->bool) (x1:real) (x:real) /\
     (real_lt:real->real->bool) (x:real) (x2:real) \/
     (x:real) = (x2:real) \/
     (real_lt:real->real->bool) (x2:real) (x:real) /\
     (real_lt:real->real->bool) (x:real) (x3:real))
    ==> (real_lt:real->real->bool) (x1:real) (x:real) /\
        (real_lt:real->real->bool) (x:real) (x3:real) [1] by REAL_ARITH_TAC;
|miz}));;

let gen_thm = prove_by_refinement(
 `!P x1 x2 x3.
      (x1 < x3) ==>
      (!x. x1 < x /\ x < x2 ==> P x) ==>
      (!x. (x = x2) ==> P x) ==>
      (!x. x2 < x /\ x < x3 ==> P x) ==>
        (!x. x1 < x /\ x < x3 ==> P x)`,
(* {{{ Proof *)

[
  MESON_TAC[real_cases;gt_aux;DE_MORGAN_THM;REAL_NOT_LT;REAL_LE_LT];
]);;

(* }}} *)

let gen_thm_noleft = Miz3_inline.prove(
 `!P x2 x3.
      (x2 < x3) ==>
      (!x. x < x2 ==> P x) ==>
      (!x. (x = x2) ==> P x) ==>
      (!x. x2 < x /\ x < x3 ==> P x) ==>
        (!x. x < x3 ==> P x)`,
  ("@binding:Rqe/condense_thms.ml:26:4:gen_thm_noleft:0", {miz|!(P:real->bool) (x2:real) (x3:real).
    (real_lt:real->real->bool) (x2:real) (x3:real)
    ==> (!(x:real).
             (real_lt:real->real->bool) (x:real) (x2:real)
             ==> (P:real->bool) (x:real))
    ==> (!(x:real). (x:real) = (x2:real) ==> (P:real->bool) (x:real))
    ==> (!(x:real).
             (real_lt:real->real->bool) (x2:real) (x:real) /\
             (real_lt:real->real->bool) (x:real) (x3:real)
             ==> (P:real->bool) (x:real))
    ==> (!(x:real).
             (real_lt:real->real->bool) (x:real) (x3:real)
             ==> (P:real->bool) (x:real)) [1] by MESON_TAC [real_cases; gt_aux];
|miz}));;

let gen_thm_noright = Miz3_inline.prove(
 `!P x1 x2.
      (x1 < x2) ==>
      (!x. x1 < x /\ x < x2 ==> P x) ==>
      (!x. (x = x2) ==> P x) ==>
      (!x. x2 < x ==> P x) ==>
        (!x. x1 < x ==> P x)`,
  ("@binding:Rqe/condense_thms.ml:35:4:gen_thm_noright:0", {miz|!(P:real->bool) (x1:real) (x2:real).
    (real_lt:real->real->bool) (x1:real) (x2:real)
    ==> (!(x:real).
             (real_lt:real->real->bool) (x1:real) (x:real) /\
             (real_lt:real->real->bool) (x:real) (x2:real)
             ==> (P:real->bool) (x:real))
    ==> (!(x:real). (x:real) = (x2:real) ==> (P:real->bool) (x:real))
    ==> (!(x:real).
             (real_lt:real->real->bool) (x2:real) (x:real)
             ==> (P:real->bool) (x:real))
    ==> (!(x:real).
             (real_lt:real->real->bool) (x1:real) (x:real)
             ==> (P:real->bool) (x:real)) [1] by MESON_TAC [real_cases; gt_aux];
|miz}));;

let gen_thm_noboth = Miz3_inline.prove(
 `!P Q x2.
       Q ==>
      (!x. x < x2 ==> P x) ==>
      (!x. (x = x2) ==> P x) ==>
      (!x. x2 < x ==> P x) ==>
        (!x. T ==> P x)`,
  ("@binding:Rqe/condense_thms.ml:44:4:gen_thm_noboth:0", {miz|!(P:real->bool) (Q:bool) (x2:real).
    (Q:bool)
    ==> (!(x:real).
             (real_lt:real->real->bool) (x:real) (x2:real)
             ==> (P:real->bool) (x:real))
    ==> (!(x:real). (x:real) = (x2:real) ==> (P:real->bool) (x:real))
    ==> (!(x:real).
             (real_lt:real->real->bool) (x2:real) (x:real)
             ==> (P:real->bool) (x:real))
    ==> (!(x:real). (T:bool) ==> (P:real->bool) (x:real)) [1] by MESON_TAC [real_cases; gt_aux];
|miz}));;

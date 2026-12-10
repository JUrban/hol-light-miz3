(* ------------------------------------------------------------------------- *)
(* Condense subdivision by removing points with no relevant zeros.           *)
(* ------------------------------------------------------------------------- *)

let real_cases = Miz3_inline.prove(`!x y. x < y \/ (x = y) \/ y < x`,("@binding:Rqe/condense_thms.ml:5:4:real_cases:0", {miz|forall x y. x < y \/ x = y \/ y < x by REAL_ARITH_TAC;
|miz}));;

let gt_aux = Miz3_inline.prove(
  `!x. (x1 < x2 /\ x2 < x3) /\ ((x1 < x /\ x < x2) \/ (x = x2) \/ (x2 < x /\ x < x3)) ==> x1 < x /\ x < x3`,
   ("@binding:Rqe/condense_thms.ml:7:4:gt_aux:0", {miz|parameter x2 x1 x3 be real;
!(x:real). ((x1 < x2 /\ x2 < x3) /\
(x1 < x /\ x < x2 \/ x = x2 \/ x2 < x /\ x < x3)
==> x1 < x /\ x < x3) by REAL_ARITH_TAC;
|miz}));;

let gen_thm = prove_by_refinement(
 `!P x1 x2 x3.
      (x1 < x3) ==>
      (!x. x1 < x /\ x < x2 ==> P x) ==>
      (!x. (x = x2) ==> P x) ==>
      (!x. x2 < x /\ x < x3 ==> P x) ==>
        (!x. x1 < x /\ x < x3 ==> P x)`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/condense_thms.ml:11:4:gen_thm:0", {miz|forall P x1 x2 x3.
    x1 < x3
    ==> (forall x. x1 < x /\ x < x2 ==> P x)
    ==> (forall x. x = x2 ==> P x)
    ==> (forall x. x2 < x /\ x < x3 ==> P x)
    ==> (forall x. x1 < x /\ x < x3 ==> P x) by MESON_TAC [real_cases; gt_aux; DE_MORGAN_THM; REAL_NOT_LT; REAL_LE_LT];
|miz}))]);;

(* }}} *)

let gen_thm_noleft = Miz3_inline.prove(
 `!P x2 x3.
      (x2 < x3) ==>
      (!x. x < x2 ==> P x) ==>
      (!x. (x = x2) ==> P x) ==>
      (!x. x2 < x /\ x < x3 ==> P x) ==>
        (!x. x < x3 ==> P x)`,
  ("@binding:Rqe/condense_thms.ml:26:4:gen_thm_noleft:0", {miz|forall P x2 x3.
    x2 < x3
    ==> (forall x. x < x2 ==> P x)
    ==> (forall x. x = x2 ==> P x)
    ==> (forall x. x2 < x /\ x < x3 ==> P x)
    ==> (forall x. x < x3 ==> P x) by MESON_TAC [real_cases; gt_aux];
|miz}));;

let gen_thm_noright = Miz3_inline.prove(
 `!P x1 x2.
      (x1 < x2) ==>
      (!x. x1 < x /\ x < x2 ==> P x) ==>
      (!x. (x = x2) ==> P x) ==>
      (!x. x2 < x ==> P x) ==>
        (!x. x1 < x ==> P x)`,
  ("@binding:Rqe/condense_thms.ml:35:4:gen_thm_noright:0", {miz|forall P x1 x2.
    x1 < x2
    ==> (forall x. x1 < x /\ x < x2 ==> P x)
    ==> (forall x. x = x2 ==> P x)
    ==> (forall x. x2 < x ==> P x)
    ==> (forall x. x1 < x ==> P x) by MESON_TAC [real_cases; gt_aux];
|miz}));;

let gen_thm_noboth = Miz3_inline.prove(
 `!P Q x2.
       Q ==>
      (!x. x < x2 ==> P x) ==>
      (!x. (x = x2) ==> P x) ==>
      (!x. x2 < x ==> P x) ==>
        (!x. T ==> P x)`,
  ("@binding:Rqe/condense_thms.ml:44:4:gen_thm_noboth:0", {miz|forall P Q x2.
    Q
    ==> (forall x. x < x2 ==> P x)
    ==> (forall x. x = x2 ==> P x)
    ==> (forall x. x2 < x ==> P x)
    ==> (forall x. true ==> P x) by MESON_TAC [real_cases; gt_aux];
|miz}));;

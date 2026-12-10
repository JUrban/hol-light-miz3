(* ------------------------------------------------------------------------- *)
(* Evaluate a quantifier-free formula given a sign matrix row for its polys. *)
(* ------------------------------------------------------------------------- *)

(*
let rec testform pmat fm =
  match fm with
      Atom(R(a,[p;Fn("0",[])])) ->
        let s = assoc p pmat in
          if a = "=" then s = Zero
          else if a = "<=" then s = Zero || s = Negative
          else if a = ">=" then s = Zero || s = Positive
          else if a = "<" then s = Negative
          else if a = ">" then s = Positive
          else failwith "testform: unknown literal"
    | False -> false
    | True -> true
    | Not(p) -> not(testform pmat p)
    | And(p,q) -> testform pmat p && testform pmat q
    | Or(p,q) -> testform pmat p || testform pmat q
    | Imp(p,q) -> not(testform pmat p) || testform pmat q
    | Iff(p,q) -> (testform pmat p = testform pmat q)
    | _ -> failwith "testform: non-propositional formula";;

The model version of testform takes a row of the sign matrix in the form
 (p_1,s_1),(p_2,s_2),...,(p_n,s_n)
The corresponding argument of TESTFORM is a theorem representing
an `interpsigns` proposition.  This is natural.  The next argument,
the formula to be tested, is the same.

*)

(* ====================================================================== *)
(*  Theorems                                                              *)
(* ====================================================================== *)

(* --------------------------------  T   -------------------------------- *)

let t_thm = Miz3_inline.prove(`!set:real->bool. (!x. set x ==> T)`,("@binding:Rqe/testform_thms.ml:39:4:t_thm:0", {miz|!(set':real->bool) (x:real). (set' x ==> true) by MESON_TAC [];
|miz}));;

(* --------------------------------  F  --------------------------------- *)

let f_thm = Miz3_inline.prove(`!set:real->bool. ~(?x. set x /\ F)`,("@binding:Rqe/testform_thms.ml:43:4:f_thm:0", {miz|!(set':real->bool). (~(exists x. set' x /\ false)) by MESON_TAC [];
|miz}));;

(* --------------------------------  ~  --------------------------------- *)

let neg_thm_p = Miz3_inline.prove(
  `!P set. (!x. set x ==> P x) ==> (~ ?x. set x /\ ~ P x)`,("@binding:Rqe/testform_thms.ml:47:4:neg_thm_p:0", {miz|!(P:?187350->bool) (set':?187350->bool). ((forall x. set' x ==> P x) ==> ~(exists x. set' x /\ ~P x)) by MESON_TAC [];
|miz}));;

let neg_thm_n = Miz3_inline.prove(
  `!P set. (~ ?x. set x /\ P x) ==> (!x. set x ==> ~ P x)`,("@binding:Rqe/testform_thms.ml:50:4:neg_thm_n:0", {miz|!(P:?187379->bool) (set':?187379->bool). (~(exists x. set' x /\ P x) ==> (forall x. set' x ==> ~P x)) by MESON_TAC [];
|miz}));;

(* --------------------------------  /\  -------------------------------- *)

let and_thm_pp = Miz3_inline.prove(
  `!P Q set. (?x. set x) ==> (!x. set x ==> P x) ==> (!x. set x ==> Q x) ==>
        (!x. set x ==> (P x /\ Q x))`,("@binding:Rqe/testform_thms.ml:55:4:and_thm_pp:0", {miz|!(P:?187430->bool) (Q:?187430->bool) (set':?187430->bool). ((exists x. set' x)
==> (forall x. set' x ==> P x)
==> (forall x. set' x ==> Q x)
==> (forall x. set' x ==> P x /\ Q x)) by MESON_TAC [];
|miz}));;

let and_thm_pn = Miz3_inline.prove(
  `!P Q set. (?x. set x) ==> (!x. set x ==> P x) ==>
     (~ ?x. set x /\ Q x) ==> (~ ?x. set x /\ P x /\ Q x)`,("@binding:Rqe/testform_thms.ml:59:4:and_thm_pn:0", {miz|!(P:?187483->bool) (Q:?187483->bool) (set':?187483->bool). ((exists x. set' x)
==> (forall x. set' x ==> P x)
==> ~(exists x. set' x /\ Q x)
==> ~(exists x. set' x /\ P x /\ Q x)) by MESON_TAC [];
|miz}));;

let and_thm_np = Miz3_inline.prove(
  `!P Q set. (?x. set x) ==> (~ ?x. set x /\ P x) ==>
          (!x. set x ==> Q x) ==> (~ ?x. set x /\ P x /\ Q x)`,("@binding:Rqe/testform_thms.ml:63:4:and_thm_np:0", {miz|!(P:?187536->bool) (Q:?187536->bool) (set':?187536->bool). ((exists x. set' x)
==> ~(exists x. set' x /\ P x)
==> (forall x. set' x ==> Q x)
==> ~(exists x. set' x /\ P x /\ Q x)) by MESON_TAC [];
|miz}));;

let and_thm_nn = Miz3_inline.prove(
  `!P Q set. (?x. set x) ==> (~ ?x. set x /\ P x) ==>
    (~ ?x. set x /\ Q x) ==> (~ ?x. set x /\ P x /\ Q x)`,("@binding:Rqe/testform_thms.ml:67:4:and_thm_nn:0", {miz|!(P:?187590->bool) (Q:?187590->bool) (set':?187590->bool). ((exists x. set' x)
==> ~(exists x. set' x /\ P x)
==> ~(exists x. set' x /\ Q x)
==> ~(exists x. set' x /\ P x /\ Q x)) by MESON_TAC [];
|miz}));;

(* --------------------------------  \/  -------------------------------- *)

let or_thm_p = Miz3_inline.prove(
`!P Q set. (?x. set x) ==> (!x. set x ==> P x) ==> (!x. set x ==> (P x \/ Q x))`,
  ("@binding:Rqe/testform_thms.ml:73:4:or_thm_p:0", {miz|!(P:?187631->bool) (Q:?187631->bool) (set':?187631->bool). ((exists x. set' x)
==> (forall x. set' x ==> P x)
==> (forall x. set' x ==> P x \/ Q x)) by MESON_TAC [];
|miz}));;

let or_thm_q = Miz3_inline.prove(
  `!P Q set. (?x. set x) ==> (!x. set x ==> Q x) ==> (!x. set x ==> (P x \/ Q x))`,
  ("@binding:Rqe/testform_thms.ml:77:4:or_thm_q:0", {miz|!(P:?187672->bool) (Q:?187672->bool) (set':?187672->bool). ((exists x. set' x)
==> (forall x. set' x ==> Q x)
==> (forall x. set' x ==> P x \/ Q x)) by MESON_TAC [];
|miz}));;

let or_thm_nn =
  Miz3_inline.prove(`!P Q set. (?x. set x) ==> (~ ?x. set x /\ P x) ==>
          (~ ?x. set x /\ Q x) ==> (~ ?x. set x /\ (P x \/ Q x))`,("@binding:Rqe/testform_thms.ml:81:4:or_thm_nn:0", {miz|!(P:?187726->bool) (Q:?187726->bool) (set':?187726->bool). ((exists x. set' x)
==> ~(exists x. set' x /\ P x)
==> ~(exists x. set' x /\ Q x)
==> ~(exists x. set' x /\ (P x \/ Q x))) by MESON_TAC [];
|miz}));;

(* -------------------------------  ==>  -------------------------------- *)

let imp_thm_pp =
  Miz3_inline.prove(`!P Q set. (?x. set x) ==> (!x. set x ==> Q x) ==>
        (!x. set x ==> (P x ==> Q x))`,("@binding:Rqe/testform_thms.ml:87:4:imp_thm_pp:0", {miz|!(P:?187767->bool) (Q:?187767->bool) (set':?187767->bool). ((exists x. set' x)
==> (forall x. set' x ==> Q x)
==> (forall x. set' x ==> P x ==> Q x)) by MESON_TAC [];
|miz}));;

let imp_thm_pn =
  Miz3_inline.prove(`!P Q set. (?x. set x) ==> (!x. set x ==> P x) ==>
        (~ ?x. set x /\ Q x) ==> (~ ?x. set x /\ (P x ==> Q x))`,("@binding:Rqe/testform_thms.ml:91:4:imp_thm_pn:0", {miz|!(P:?187820->bool) (Q:?187820->bool) (set':?187820->bool). ((exists x. set' x)
==> (forall x. set' x ==> P x)
==> ~(exists x. set' x /\ Q x)
==> ~(exists x. set' x /\ (P x ==> Q x))) by MESON_TAC [];
|miz}));;

let imp_thm_n =
  Miz3_inline.prove(`!P Q set. (?x. set x) ==> (~ ?x. set x /\ P x) ==>
     (!x. set x ==> (P x ==> Q x))`,("@binding:Rqe/testform_thms.ml:95:4:imp_thm_n:0", {miz|!(P:?187862->bool) (Q:?187862->bool) (set':?187862->bool). ((exists x. set' x)
==> ~(exists x. set' x /\ P x)
==> (forall x. set' x ==> P x ==> Q x)) by MESON_TAC [];
|miz}));;

(* --------------------------------  =  --------------------------------- *)

let iff_thm_pp = Miz3_inline.prove(
  `!P Q set. (?x. set x) ==> (!x. set x ==> P x) ==> (!x. set x ==> Q x) ==>
        (!x. set x ==> (P x <=> Q x))`,("@binding:Rqe/testform_thms.ml:101:4:iff_thm_pp:0", {miz|!(P:?187913->bool) (Q:?187913->bool) (set':?187913->bool). ((exists x. set' x)
==> (forall x. set' x ==> P x)
==> (forall x. set' x ==> Q x)
==> (forall x. set' x ==> (P x <=> Q x))) by MESON_TAC [];
|miz}));;

let iff_thm_pn = Miz3_inline.prove(
  `!P Q set. (?x. set x) ==> (!x. set x ==> P x) ==>
     (~ ?x. set x /\ Q x) ==> (~ ?x. set x /\ (P x <=> Q x))`,("@binding:Rqe/testform_thms.ml:105:4:iff_thm_pn:0", {miz|!(P:?187966->bool) (Q:?187966->bool) (set':?187966->bool). ((exists x. set' x)
==> (forall x. set' x ==> P x)
==> ~(exists x. set' x /\ Q x)
==> ~(exists x. set' x /\ (P x <=> Q x))) by MESON_TAC [];
|miz}));;

let iff_thm_np = Miz3_inline.prove(
  `!P Q set. (?x. set x) ==> (~ ?x. set x /\ P x) ==>
          (!x. set x ==> Q x) ==> (~ ?x. set x /\ (P x <=> Q x))`,("@binding:Rqe/testform_thms.ml:109:4:iff_thm_np:0", {miz|!(P:?188019->bool) (Q:?188019->bool) (set':?188019->bool). ((exists x. set' x)
==> ~(exists x. set' x /\ P x)
==> (forall x. set' x ==> Q x)
==> ~(exists x. set' x /\ (P x <=> Q x))) by MESON_TAC [];
|miz}));;

let iff_thm_nn = Miz3_inline.prove(
  `!P Q set. (?x. set x) ==> (~ ?x. set x /\ P x) ==>
    (~ ?x. set x /\ Q x) ==> (!x. set x ==> (P x <=> Q x))`,("@binding:Rqe/testform_thms.ml:113:4:iff_thm_nn:0", {miz|!(P:?188072->bool) (Q:?188072->bool) (set':?188072->bool). ((exists x. set' x)
==> ~(exists x. set' x /\ P x)
==> ~(exists x. set' x /\ Q x)
==> (forall x. set' x ==> (P x <=> Q x))) by MESON_TAC [];
|miz}));;

(* ---------------------------------------------------------------------- *)
(*  Atoms                                                                 *)
(* ---------------------------------------------------------------------- *)

(* ---------------------------  ?x. p x < &0  --------------------------- *)

let eq_lt_thm = Miz3_inline.prove(
  `!P set. (!x. set x ==> (P x = &0)) ==> ~ ?x. set x /\ P x < &0`,
  ("@binding:Rqe/testform_thms.ml:123:4:eq_lt_thm:0", {miz|!(P:?188108->real) (set':?188108->bool). ((forall x. set' x ==> P x = &0) ==> ~(exists x. set' x /\ P x < &0)) by MESON_TAC [REAL_LT_LE];
|miz}));;

let gt_lt_thm = Miz3_inline.prove(
  `!P set. (!x. set x ==> (P x > &0)) ==> ~ ?x. set x /\ P x < &0`,
  ("@binding:Rqe/testform_thms.ml:127:4:gt_lt_thm:0", {miz|!(P:?188146->real) (set':?188146->bool). ((forall x. set' x ==> P x > &0) ==> ~(exists x. set' x /\ P x < &0)) by MESON_TAC [real_gt; REAL_LT_REFL; REAL_LT_TRANS];
|miz}));;

(* ---------------------------  ?x. p x = &0  --------------------------- *)

let lt_eq_thm = Miz3_inline.prove(
  `!P set. (!x. set x ==> (P x < &0)) ==> ~ ?x. set x /\ (P x = &0)`,
  ("@binding:Rqe/testform_thms.ml:133:4:lt_eq_thm:0", {miz|!(P:?188184->real) (set':?188184->bool). ((forall x. set' x ==> P x < &0) ==> ~(exists x. set' x /\ P x = &0)) by MESON_TAC [REAL_LT_LE];
|miz}));;

let gt_eq_thm = Miz3_inline.prove(
  `!P set. (!x. set x ==> (P x > &0)) ==> ~ ?x. set x /\ (P x = &0)`,
  ("@binding:Rqe/testform_thms.ml:137:4:gt_eq_thm:0", {miz|!(P:?188222->real) (set':?188222->bool). ((forall x. set' x ==> P x > &0) ==> ~(exists x. set' x /\ P x = &0)) by MESON_TAC [real_gt; REAL_LT_LE];
|miz}));;

(* ---------------------------  ?x. p x > &0  --------------------------- *)

let eq_gt_thm = Miz3_inline.prove(
  `!P set. (!x. set x ==> (P x = &0)) ==> ~ ?x. set x /\ (P x > &0)`,
  ("@binding:Rqe/testform_thms.ml:143:4:eq_gt_thm:0", {miz|!(P:?188260->real) (set':?188260->bool). ((forall x. set' x ==> P x = &0) ==> ~(exists x. set' x /\ P x > &0)) by MESON_TAC [real_gt; REAL_LT_LE];
|miz}));;

let lt_gt_thm = Miz3_inline.prove(
  `!P set. (!x. set x ==> (P x < &0)) ==> ~ ?x. set x /\ (P x > &0)`,
  ("@binding:Rqe/testform_thms.ml:147:4:lt_gt_thm:0", {miz|!(P:?188298->real) (set':?188298->bool). ((forall x. set' x ==> P x < &0) ==> ~(exists x. set' x /\ P x > &0)) by MESON_TAC [real_gt; REAL_LT_LE; REAL_LT_TRANS];
|miz}));;

(* --------------------------  ?x. p x <= &0  --------------------------- *)

let lt_le_thm = Miz3_inline.prove(
  `!P set. (!x. set x ==> (P x < &0)) ==> !x. set x ==> (P x <= &0)`,
  ("@binding:Rqe/testform_thms.ml:153:4:lt_le_thm:0", {miz|!(P:?188335->real) (set':?188335->bool). ((forall x. set' x ==> P x < &0) ==> (forall x. set' x ==> P x <= &0)) by MESON_TAC [real_gt; REAL_LT_LE; REAL_LT_TRANS];
|miz}));;

let eq_le_thm = Miz3_inline.prove(
  `!P set. (!x. set x ==> (P x = &0)) ==> (!x. set x ==> (P x <= &0))`,
  ("@binding:Rqe/testform_thms.ml:157:4:eq_le_thm:0", {miz|!(P:?188372->real) (set':?188372->bool). ((forall x. set' x ==> P x = &0) ==> (forall x. set' x ==> P x <= &0)) by MESON_TAC [real_gt; REAL_LT_LE; REAL_LT_TRANS; real_le];
|miz}));;

let gt_le_thm = Miz3_inline.prove(
  `!P set. (!x. set x ==> (P x > &0)) ==> ~ ?x. set x /\ (P x <= &0)`,
  ("@binding:Rqe/testform_thms.ml:161:4:gt_le_thm:0", {miz|!(P:?188410->real) (set':?188410->bool). ((forall x. set' x ==> P x > &0) ==> ~(exists x. set' x /\ P x <= &0)) by MESON_TAC [real_gt; REAL_LT_LE; REAL_LT_TRANS; real_le];
|miz}));;

(* --------------------------  ?x. p x >= &0  --------------------------- *)

let lt_ge_thm = Miz3_inline.prove(
  `!P set. (!x. set x ==> (P x < &0)) ==> ~ ?x. set x /\ (P x >= &0)`,
  ("@binding:Rqe/testform_thms.ml:167:4:lt_ge_thm:0", {miz|!(P:?188448->real) (set':?188448->bool). ((forall x. set' x ==> P x < &0) ==> ~(exists x. set' x /\ P x >= &0)) by MESON_TAC [real_gt; REAL_LT_LE; REAL_LT_TRANS; real_ge];
|miz}));;

let eq_ge_thm = Miz3_inline.prove(
  `!P set. (!x. set x ==> (P x = &0)) ==> (!x. set x ==> (P x >= &0))`,
  ("@binding:Rqe/testform_thms.ml:171:4:eq_ge_thm:0", {miz|!(P:?188485->real) (set':?188485->bool). ((forall x. set' x ==> P x = &0) ==> (forall x. set' x ==> P x >= &0)) by MESON_TAC [real_gt; REAL_LT_LE; REAL_LT_TRANS; real_ge; real_le];
|miz}));;

let gt_ge_thm = Miz3_inline.prove(
  `!P set. (!x. set x ==> (P x > &0)) ==> (!x. set x ==> (P x >= &0))`,
  ("@binding:Rqe/testform_thms.ml:175:4:gt_ge_thm:0", {miz|!(P:?188522->real) (set':?188522->bool). ((forall x. set' x ==> P x > &0) ==> (forall x. set' x ==> P x >= &0)) by MESON_TAC [real_gt; REAL_LT_LE; REAL_LT_TRANS; real_ge; real_le];
|miz}));;

(* let lookup_sign isigns_thm fm =  *)
(*   let asms,_ = dest_thm isigns_thm in *)
(*   let    *)


let NOT_EXISTS_CONJ_THM = prove_by_refinement(
  `~(?x. P x /\ Q x) ==> (!x. P x ==> ~Q x)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/testform_thms.ml:184:4:NOT_EXISTS_CONJ_THM:0", {miz|parameter P Q be ?188545->bool;
~(exists x. P x /\ Q x) ==> (forall x. P x ==> ~Q x) by MESON_TAC [];
|miz}))]);;
(* }}} *)

let testform_itlem = prove_by_refinement(
  `(!x. P x ==> ~Q x) ==> (!x. P2 x ==> ~Q x) ==> (!x. P x \/ P2 x ==> ~ Q x)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/testform_thms.ml:192:4:testform_itlem:0", {miz|parameter P P2 Q be ?188580->bool;
(forall x. P x ==> ~Q x)
==> (forall x. P2 x ==> ~Q x)
==> (forall x. P x \/ P2 x ==> ~Q x) by MESON_TAC [];
|miz}))]);;
(* }}} *)

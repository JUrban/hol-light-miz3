
let matinsert_lem0 = prove_by_refinement(
  `!S. (!x. P x) ==> (!x. S x ==> P x)`,
(* {{{ Proof *)
  [(Miz3_inline.tactic ("@binding:Rqe/matinsert_thms.ml:2:4:matinsert_lem0:0", {miz|parameter P be ?334398->bool;
forall S. (forall x. P x) ==> (forall x. S x ==> P x) by MESON_TAC [];
|miz}))]);;
(* }}} *)

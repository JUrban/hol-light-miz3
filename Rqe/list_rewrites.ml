(* ---------------------------------------------------------------------- *)
(*  List                                                                  *)
(* ---------------------------------------------------------------------- *)

let NOT_NIL = prove_by_refinement(
  `!l. ~(l = []) <=> ?(h:A) t. l = CONS h t`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/list_rewrites.ml:5:4:NOT_NIL:0", {miz|!(l:(A)list). (~(l = []) <=> (exists h t. l = CONS h t))
proof
  let l be (A)list;
  ~(l = []) ==> (exists h t. l = CONS h t) [forward] by MESON_TAC [list_CASES];
  (exists h t. l = CONS h t) ==> ~(l = []) [backward]
  proof
    assume exists h t. l = CONS h t [given];
    consider h t such that l = CONS h t [given_fact] by MESON_TAC, given;
  qed by ASM_MESON_TAC [NOT_CONS_NIL], given_fact;
qed by EQ_TAC, forward, backward;
|miz}))]);;

(* }}} *)

let LIST_REWRITES = ref [
NOT_CONS_NIL;
HD;
TL;
CONS_11;
LENGTH;
LAST;
list_CASES;
NOT_NIL;
];;

let LIST_SIMP_TAC = REWRITE_TAC (
  !LIST_REWRITES
);;

let extend_list_rewrites l =
  LIST_REWRITES := !LIST_REWRITES @ l;;

BASIC_REWRITES := !LIST_REWRITES @ !BASIC_REWRITES;;

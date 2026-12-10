let simple_conv t = NUM_REDUCE_CONV t;;
(* simple_conv2 won't appear as json trace because `e=e` is ignored by export fns *)
let simple_conv2 = fun (t:term) -> REFL t;;
(* JSON trace of these must have the 'term' input at arg_values, arg_exprs, etc. *)
let simple_conv3 = NUM_REDUCE_CONV;;
let simple_conv4 : conv =
  let tmp_conv : conv = fun tm -> NUM_REDUCE_CONV tm in
  tmp_conv;;

let thm = Miz3_inline.prove(`1+1=2`, ("@binding:TacticTrace/examples/conv.ml:10:4:thm:0", {miz|1 + 1 = 2 [1] by ACCEPT_TAC (simple_conv (parse_term "1+1"));
|miz}));;
let thm2 = (Miz3_inline.theorem "@binding:TacticTrace/examples/conv.ml:11:4:thm2:0" {miz|2 + 3 = 5 [1] by exec_tactic "ACCEPT_TAC (NUM_REDUCE_CONV (parse_term \"2+3\"))";
|miz});;
let thm3 = Miz3_inline.prove(`1+1=2`, ("@binding:TacticTrace/examples/conv.ml:12:4:thm3:0", {miz|1 + 1 = 2 [1] by CONV_TAC simple_conv4;
|miz}));;

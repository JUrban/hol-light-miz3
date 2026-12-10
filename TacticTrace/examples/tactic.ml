let simple_tac = ALL_TAC;;
let rec repeat_tac n = if n = 0 then ALL_TAC else repeat_tac (n-1) THEN ALL_TAC;;
let tac1,tac2 = ALL_TAC,ALL_TAC;;
let tac_arg =
  fun (t:term) -> ALL_TAC;;
let tac_in_let =
  let _ = () in
  fun (t:term) -> ALL_TAC;;

let thm = Miz3_inline.prove(`1=1`, ("@binding:TacticTrace/examples/tactic.ml:10:4:thm:0", {miz|1 = 1 [1] by REFL_TAC;
|miz}));;

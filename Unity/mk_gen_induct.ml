(* -*- Emacs Mode: sml -*- *)

(*---------------------------------------------------------------------------*)
(*
   File:         mk_gen_induct.sml

   Description:  This file proves the theorem of general induction on natural
                 numbers by using the theorem of primitive recursion.

   Author:       (c) Copyright 1990-2008 by Flemming Andersen
                 Modified by John Harrison to just pick up num_WF instead
   Date:         June 7. 1990
   Last Update:  January 18, 2008
*)
(*---------------------------------------------------------------------------*)

(*
        !P. (!(m:num). (!n. n < m ==> (P n)) ==> (P m)) ==> (!m. P m)
*)
let GEN_INDUCT_thm = prove_thm
  ("GEN_INDUCT_thm",
   (`!P. (!(m:num). (!n. n < m ==> (P n)) ==> (P m)) ==> (!m. P m)`),
    (Miz3_inline.tactic ("@binding:Unity/mk_gen_induct.ml:20:4:GEN_INDUCT_thm:0", {miz|!(P:num->bool).
    (!(m:num).
         (!(n:num). (n:num) < (m:num) ==> (P:num->bool) (n:num))
         ==> (P:num->bool) (m:num))
    ==> (!(m:num). (P:num->bool) (m:num)) [1] by MATCH_ACCEPT_TAC num_WF;
|miz})));;

(* Emacs editor information
|  Local variables:
|  mode:sml
|  sml-prog-name:"hol90"
|  End:
*)

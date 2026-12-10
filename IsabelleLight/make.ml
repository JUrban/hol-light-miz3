(* ========================================================================= *)
(*                              Isabelle Light                               *)
(*   Isabelle/Procedural style additions and other user-friendly shortcuts.  *)
(*                                                                           *)
(*                   Petros Papapanagiotou, Jacques Fleuriot                 *)
(*              Center of Intelligent Systems and their Applications         *)
(*                          University of Edinburgh                          *)
(*                                 2009-2012                                 *)
(* ========================================================================= *)
(* FILE         : make.ml                                                    *)
(* DESCRIPTION  : Makefile. Simply calls the loader but it was written to    *)
(*                match the rest of HOL Light's packages and for future use. *)
(* LAST MODIFIED: October 2010                                               *)
(* ========================================================================= *)

loads "IsabelleLight/isalight.ml";;

(* Some examples: *)

Miz3_inline.prove( `p/\q==>q`, ("@binding:IsabelleLight/make.ml:20:0:__miz3_expression_20_0:0", {miz|parameter p q be bool;
(p:bool) /\ (q:bool) ==> (q:bool) [1]
proof
  assume (p:bool) /\ (q:bool) [2];
  (p:bool) ==> (q:bool) ==> (q:bool) [3]
  proof
    assume (p:bool) [4];
    assume (q:bool) [5];
  qed by MIZ3_HOL_CONTEXT [""; ""] (assumption),5,4;
qed by MIZ3_HOL_BRANCHES [""] 1 (erule conjE),2,3;
|miz}));;
Miz3_inline.prove (`(!x. P x) ==> P (y+1)`, ("@binding:IsabelleLight/make.ml:21:0:__miz3_expression_21_0:0", {miz|parameter P be num->bool;
parameter y be num;
(!(x:num). (P:num->bool) (x:num)) ==> (P:num->bool) ((y:num) + 1) [1]
proof
  assume !(x:num). (P:num->bool) (x:num) [2];
  (P:num->bool) ((y:num) + 1) ==> (P:num->bool) ((y:num) + 1) [3]
  proof
    assume (P:num->bool) ((y:num) + 1) [4];
  qed by MIZ3_HOL_CONTEXT [""] (assumption),4;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (erule_tac [((parse_term "a"), (parse_term "y+1"))] allE),2,3;
|miz}));;
Miz3_inline.prove (`p\/q==>q\/p`, ("@binding:IsabelleLight/make.ml:22:0:__miz3_expression_22_0:0", {miz|parameter q p be bool;
(p:bool) \/ (q:bool) ==> (q:bool) \/ (p:bool) [1]
proof
  assume (p:bool) \/ (q:bool) [2];
  (p:bool) ==> (q:bool) \/ (p:bool) [3]
  proof
    assume (p:bool) [4];
  qed by MIZ3_HOL_BRANCHES [""] 1 (rule disjI2),4,4;
  (q:bool) ==> (q:bool) \/ (p:bool) [5]
  proof
    assume (q:bool) [6];
  qed by MIZ3_HOL_BRANCHES [""] 1 (rule disjI1),6,6;
qed by MIZ3_HOL_BRANCHES [""] 2 (erule disjE),2,3,5;
|miz}));;
Miz3_inline.prove (`p/\q ==> p\/q`, ("@binding:IsabelleLight/make.ml:23:0:__miz3_expression_23_0:0", {miz|parameter p q be bool;
(p:bool) /\ (q:bool) ==> (p:bool) \/ (q:bool) [1]
proof
  assume (p:bool) /\ (q:bool) [2];
  (p:bool) ==> (p:bool) [3]
  proof
    assume (p:bool) [4];
  qed by MIZ3_HOL_CONTEXT [""] (assumption),4;
  (p:bool) [5] by MIZ3_HOL_BRANCHES [""] 1 (drule conjunct1),2,3;
qed by MIZ3_HOL_BRANCHES [""] 1 (rule disjI1),2,5;
|miz}));;
Miz3_inline.prove (`p/\q ==> p\/q`, ("@binding:IsabelleLight/make.ml:24:0:__miz3_expression_24_0:0", {miz|parameter p q be bool;
(p:bool) /\ (q:bool) ==> (p:bool) \/ (q:bool) [1]
proof
  assume (p:bool) /\ (q:bool) [2];
  (p:bool) [3]
    by MIZ3_HOL_CONTEXT [""] (FIRST_ASSUM (CONJUNCTS_THEN ACCEPT_TAC)),2;
qed by MIZ3_HOL_BRANCHES [""] 1 (DISJ1_TAC),2,3;
|miz}));;
Miz3_inline.prove (`P x /\ x =0 ==> P 0`, ("@binding:IsabelleLight/make.ml:25:0:__miz3_expression_25_0:0", {miz|parameter x be num;
parameter P be num->bool;
(P:num->bool) (x:num) /\ (x:num) = 0 ==> (P:num->bool) 0 [1]
proof
  assume (P:num->bool) (x:num) /\ (x:num) = 0 [2];
  (P:num->bool) (x:num) ==> (x:num) = 0 ==> (P:num->bool) 0 [3]
  proof
    assume (P:num->bool) (x:num) [4];
    assume (x:num) = 0 [5];
  qed by MIZ3_HOL_CONTEXT [""; ""] (simp []),5,4;
qed by MIZ3_HOL_BRANCHES [""] 1 (erule conjE),2,3;
|miz}));;

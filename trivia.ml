(* ========================================================================= *)
(* Trivial odds and ends.                                                    *)
(*                                                                           *)
(*       John Harrison, University of Cambridge Computer Laboratory          *)
(*                                                                           *)
(*            (c) Copyright, University of Cambridge 1998                    *)
(*              (c) Copyright, John Harrison 1998-2007                       *)
(* ========================================================================= *)

needs "class.ml";;

(* ------------------------------------------------------------------------- *)
(* Combinators. We don't bother with S and K, which seem of little use.      *)
(* ------------------------------------------------------------------------- *)

parse_as_infix ("o",(26,"right"));;

let o_DEF = new_definition
 `(o) (f:B->C) g = \x:A. f(g(x))`;;

let I_DEF = new_definition
 `I = \x:A. x`;;

let o_THM = Miz3_inline.prove
 (`!f:B->C. !g:A->B. !x:A. (f o g) x = f(g(x))`,
  ("@binding:trivia.ml:24:4:o_THM:0", {miz|!(f:B->C) (g:A->B) (x:A).
    ((f:B->C) o (g:A->B)) (x:A) = (f:B->C) ((g:A->B) (x:A)) [1]
proof
  !(f:B->C) (g:A->B) (x:A).
      (f:B->C) ((g:A->B) (x:A)) = (f:B->C) ((g:A->B) (x:A)) [2]
  proof
    let f be B->C;
    let g be A->B;
    let x be A;
  qed by REFL_TAC;
  !(f:B->C) (g:A->B) (x:A).
      (\(x':A). (f:B->C) ((g:A->B) (x':A))) (x:A) =
      (f:B->C) ((g:A->B) (x:A)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (DEPTH_CONV BETA_CONV)),2;
qed by MIZ3_HOL_BRANCHES [] 1 (PURE_REWRITE_TAC [o_DEF]),3;
|miz}));;

let o_ASSOC = Miz3_inline.prove
 (`!f:C->D. !g:B->C. !h:A->B. f o (g o h) = (f o g) o h`,
  ("@binding:trivia.ml:30:4:o_ASSOC:0", {miz|!(f:C->D) (g:B->C) (h:A->B).
    (f:C->D) o (g:B->C) o (h:A->B) = ((f:C->D) o (g:B->C)) o (h:A->B) [1]
proof
  let f be C->D;
  let g be B->C;
  let h be A->B;
qed by REWRITE_TAC [o_DEF];
|miz}));;

let I_THM = Miz3_inline.prove
 (`!x:A. I x = x`,
  ("@binding:trivia.ml:36:4:I_THM:0", {miz|!(x:A). (I:A->A) (x:A) = (x:A) [1] by REWRITE_TAC [I_DEF];
|miz}));;

let I_O_ID = Miz3_inline.prove
 (`!f:A->B. (I o f = f) /\ (f o I = f)`,
  ("@binding:trivia.ml:40:4:I_O_ID:0", {miz|!(f:A->B).
    (I:B->B) o (f:A->B) = (f:A->B) /\ (f:A->B) o (I:A->A) = (f:A->B) [1]
proof
  !(f:A->B). (I:B->B) o (f:A->B) = (f:A->B) [2]
  proof
    let f be A->B;
  qed by REWRITE_TAC [FUN_EQ_THM; o_DEF; I_THM];
  !(f:A->B). (f:A->B) o (I:A->A) = (f:A->B) [3]
  proof
    let f be A->B;
  qed by REWRITE_TAC [FUN_EQ_THM; o_DEF; I_THM];
qed by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The theory "1" (a 1-element type).                                        *)
(* ------------------------------------------------------------------------- *)

let EXISTS_ONE_REP = Miz3_inline.prove
 (`?b:bool. b`,
  ("@binding:trivia.ml:49:4:EXISTS_ONE_REP:0", {miz|?(b:bool). (b:bool) [1]
proof
  (T:bool) [2] by BETA_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "T")),2;
|miz}));;

let one_tydef =
  new_type_definition "1" ("one_ABS","one_REP") EXISTS_ONE_REP;;

let one_DEF = new_definition
 `one = @x:1. T`;;

let one = Miz3_inline.prove
 (`!v:1. v = one`,
  ("@binding:trivia.ml:60:4:one:0", {miz|!(v:1). (v:1) = (one:1) [1]
proof
  (!(a:1). (one_REP:1->bool) (a:1)) ==> (!(v:1). (v:1) = (one:1)) [2]
  proof
    assume !(a:1). (one_REP:1->bool) (a:1) [3];
    !(v:1).
        (one_ABS:bool->1) ((one_REP:1->bool) (v:1)) =
        (one_ABS:bool->1) ((one_REP:1->bool) (one:1)) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [GSYM (CONJUNCT1 one_tydef)]),3,4;
  (!(a:1).
       (one_REP:1->bool) (a:1) =
       (one_REP:1->bool) ((one_ABS:bool->1) ((one_REP:1->bool) (a:1))) =
       (one_REP:1->bool) (a:1))
  ==> (!(v:1). (v:1) = (one:1)) [5]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CONJUNCT1 one_tydef]),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (GEN_ALL (SPEC (parse_term "one_REP a") (CONJUNCT2 one_tydef)))),5;
|miz}));;

let one_axiom = Miz3_inline.prove
 (`!f g. f = (g:A->1)`,
  ("@binding:trivia.ml:67:4:one_axiom:0", {miz|!(f:A->1) (g:A->1). (f:A->1) = (g:A->1) [1]
proof
  let f g be A->1;
  !(x:A). (f:A->1) (x:A) = (g:A->1) (x:A) [2]
  proof
    let x be A;
    (one:1) = (one:1) [3] by REFL_TAC;
  qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [one]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [FUN_EQ_THM]),2;
|miz}));;

let one_INDUCT = Miz3_inline.prove
 (`!P. P one ==> !x. P x`,
  ("@binding:trivia.ml:72:4:one_INDUCT:0", {miz|!(P:1->bool). (P:1->bool) (one:1) ==> (!(x:1). (P:1->bool) (x:1)) [1]
proof
  !(P:1->bool). (P:1->bool) (one:1) ==> (!(x:1). (P:1->bool) (one:1)) [2]
    by REWRITE_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [one]),2;
|miz}));;

let one_RECURSION = Miz3_inline.prove
 (`!e:A. ?fn. fn one = e`,
  ("@binding:trivia.ml:76:4:one_RECURSION:0", {miz|!(e:A). ?(fn:1->A). (fn:1->A) (one:1) = (e:A) [1]
proof
  let e be A;
  (e:A) = (e:A) [2] by REFL_TAC;
  (\(x:1). (e:A)) (one:1) = (e:A) [3]
    by MIZ3_HOL_BRANCHES [] 1 (BETA_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "\\x:1. e:A")),3;
|miz}));;

let one_Axiom = Miz3_inline.prove
 (`!e:A. ?!fn. fn one = e`,
  ("@binding:trivia.ml:80:4:one_Axiom:0", {miz|!(e:A). ?!(fn:1->A). (fn:1->A) (one:1) = (e:A) [1]
proof
  let e be A;
  !(fn:1->A) (x':1->A).
      (x':1->A) (one:1) = (e:A)
      ==> (fn:1->A) (one:1) = (e:A)
      ==> (fn:1->A) = (x':1->A) [2]
  proof
    let fn x' be 1->A;
    assume (x':1->A) (one:1) = (e:A) [3];
    assume (fn:1->A) (one:1) = (e:A) [4];
    !(x:1). (fn:1->A) (one:1) = (x':1->A) (one:1) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,3;
    !(x:1). (fn:1->A) (x:1) = (x':1->A) (x:1) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [one]),4,3,5;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [FUN_EQ_THM]),4,3,6;
  !(fn:1->A) (x':1->A).
      (fn:1->A) (one:1) = (e:A) /\ (x':1->A) (one:1) = (e:A)
      ==> (fn:1->A) = (x':1->A) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXISTS_UNIQUE_THM; one_RECURSION]),7;
|miz}));;

let FORALL_ONE_THM = Miz3_inline.prove
 (`(!x. P x) <=> P one`,
  ("@binding:trivia.ml:86:4:FORALL_ONE_THM:0", {miz|parameter P be 1->bool;
(!(x:1). (P:1->bool) (x:1)) = (P:1->bool) (one:1) [1]
proof
  (!(x:1). (P:1->bool) (x:1)) ==> (P:1->bool) (one:1) [2]
    by DISCH_THEN MATCH_ACCEPT_TAC;
  (P:1->bool) (one:1) ==> (!(x:1). (P:1->bool) (x:1)) [3]
    by REWRITE_TAC [one_INDUCT];
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,3;
|miz}));;

let EXISTS_ONE_THM = Miz3_inline.prove
 (`(?x. P x) <=> P one`,
  ("@binding:trivia.ml:90:4:EXISTS_ONE_THM:0", {miz|parameter P be 1->bool;
(?(x:1). (P:1->bool) (x:1)) = (P:1->bool) (one:1) [1]
proof
  ~(?(x:1). (P:1->bool) (x:1)) = ~(P:1->bool) (one:1) [2]
    by REWRITE_TAC [NOT_EXISTS_THM; FORALL_ONE_THM];
qed
  by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC I [TAUT (parse_term "(p <=> q) <=> (~p <=> ~q)")]),2;
|miz}));;

let ETA_ONE = Miz3_inline.prove
 (`!f:1->A. (\x. f one) = f`,
  ("@binding:trivia.ml:95:4:ETA_ONE:0", {miz|!(f:1->A). (\(x:1). (f:1->A) (one:1)) = (f:1->A) [1]
proof
  !(f:1->A) (x:1). (f:1->A) (one:1) = (f:1->A) (x:1) [2]
  proof
    let f be 1->A;
    let x be 1;
    (f:1->A) (one:1) = (f:1->A) (one:1) [3] by REFL_TAC;
  qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [one]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUN_EQ_THM]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Add the type "1" to the inductive type store.                             *)
(* ------------------------------------------------------------------------- *)

inductive_type_store :=
  ("1",(1,one_INDUCT,one_RECURSION))::(!inductive_type_store);;

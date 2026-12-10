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
  ("@binding:trivia.ml:24:4:o_THM:0", {miz|!(f:B->C) (g:A->B) x. ((f o g) x = f (g x))
proof
  forall (f :B->C) (g :A->B) x.
      (\x. (f :B->C) ((g :A->B) x)) x = (f :B->C) ((g :A->B) x) [sufficient]
  proof
    forall (f :B->C) (g :A->B) x.
        (f :B->C) ((g :A->B) x) = (f :B->C) ((g :A->B) x) [sufficient2]
    proof
      let f be B->C;
      let g be A->B;
      let x be A;
    qed by REFL_TAC;
  qed by CONV_TAC (DEPTH_CONV BETA_CONV), sufficient2;
qed by PURE_REWRITE_TAC [o_DEF], sufficient;
|miz}));;

let o_ASSOC = Miz3_inline.prove
 (`!f:C->D. !g:B->C. !h:A->B. f o (g o h) = (f o g) o h`,
  ("@binding:trivia.ml:30:4:o_ASSOC:0", {miz|!(f:C->D) g (h:A->B). (f o g o h = (f o g) o h)
proof
  let f be C->D;
  let g be B->C;
  let h be A->B;
qed by REWRITE_TAC [o_DEF];
|miz}));;

let I_THM = Miz3_inline.prove
 (`!x:A. I x = x`,
  ("@binding:trivia.ml:36:4:I_THM:0", {miz|!(x:A). (I x = x) by REWRITE_TAC [I_DEF];
|miz}));;

let I_O_ID = Miz3_inline.prove
 (`!f:A->B. (I o f = f) /\ (f o I = f)`,
  ("@binding:trivia.ml:40:4:I_O_ID:0", {miz|!(f:A->B). (I o f = f /\ f o I = f)
proof
  now [first]
    let f be A->B;
    thus I o f = f by REWRITE_TAC [FUN_EQ_THM; o_DEF; I_THM];
  end;
  now [second]
    let f be A->B;
    thus f o I = f by REWRITE_TAC [FUN_EQ_THM; o_DEF; I_THM];
  end;
qed by REPEAT STRIP_TAC, first, second;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The theory "1" (a 1-element type).                                        *)
(* ------------------------------------------------------------------------- *)

let EXISTS_ONE_REP = Miz3_inline.prove
 (`?b:bool. b`,
  ("@binding:trivia.ml:49:4:EXISTS_ONE_REP:0", {miz|exists b. b
proof
  take true;
qed by BETA_TAC;
|miz}));;

let one_tydef =
  new_type_definition "1" ("one_ABS","one_REP") EXISTS_ONE_REP;;

let one_DEF = new_definition
 `one = @x:1. T`;;

let one = Miz3_inline.prove
 (`!v:1. v = one`,
  ("@binding:trivia.ml:60:4:one:0", {miz|!v. (v = one)
proof
  (forall a. one_REP a <=> one_REP (one_ABS (one_REP a)) <=> one_REP a)
  ==> (forall v. v = one) [sufficient]
  proof
    (forall a. one_REP a) ==> (forall v. v = one) [sufficient2]
    proof
      assume forall a. one_REP a [hyp];
    qed by (ONCE_REWRITE_TAC [GSYM (CONJUNCT1 one_tydef)] THEN ASM_REWRITE_TAC []), hyp;
  qed by REWRITE_TAC [CONJUNCT1 one_tydef], sufficient2;
qed by MP_TAC (GEN_ALL (SPEC `one_REP a` (CONJUNCT2 one_tydef))), sufficient;
|miz}));;

let one_axiom = Miz3_inline.prove
 (`!f g. f = (g:A->1)`,
  ("@binding:trivia.ml:67:4:one_axiom:0", {miz|!(f:A->1) g. (f = g)
proof
  let f g be A->1;
  forall x. f x = g x [sufficient]
  proof
    let x be A;
    one = one [sufficient2] by REFL_TAC;
  qed by ONCE_REWRITE_TAC [one], sufficient2;
qed by ONCE_REWRITE_TAC [FUN_EQ_THM], sufficient;
|miz}));;

let one_INDUCT = Miz3_inline.prove
 (`!P. P one ==> !x. P x`,
  ("@binding:trivia.ml:72:4:one_INDUCT:0", {miz|forall P. P one ==> (forall x. P x) by (ONCE_REWRITE_TAC [one] THEN REWRITE_TAC []);
|miz}));;

let one_RECURSION = Miz3_inline.prove
 (`!e:A. ?fn. fn one = e`,
  ("@binding:trivia.ml:76:4:one_RECURSION:0", {miz|!(e:A). (exists fn. fn one = e)
proof
  let e be A;
  take (\(x :1). (e :A));
qed by (BETA_TAC THEN REFL_TAC);
|miz}));;

let one_Axiom = Miz3_inline.prove
 (`!e:A. ?!fn. fn one = e`,
  ("@binding:trivia.ml:80:4:one_Axiom:0", {miz|!(e:A). (existsunique fn. fn one = e)
proof
  let e be A;
  forall fn x'. fn one = e /\ x' one = e ==> fn = x' [sufficient]
  proof
    let fn x' be 1->A;
    assume fn one = e /\ x' one = e [hyp];
    forall x. fn x = x' x [sufficient2] by (ONCE_REWRITE_TAC [one] THEN ASM_REWRITE_TAC []), hyp;
  qed by ONCE_REWRITE_TAC [FUN_EQ_THM], sufficient2;
qed by REWRITE_TAC [EXISTS_UNIQUE_THM; one_RECURSION], sufficient;
|miz}));;

let FORALL_ONE_THM = Miz3_inline.prove
 (`(!x. P x) <=> P one`,
  ("@binding:trivia.ml:86:4:FORALL_ONE_THM:0", {miz|parameter P be 1->bool;
(forall x. P x) <=> P one
proof
  (forall x. P x) ==> P one [forward] by DISCH_THEN MATCH_ACCEPT_TAC;
  P one ==> (forall x. P x) [backward] by REWRITE_TAC [one_INDUCT];
qed by EQ_TAC, forward, backward;
|miz}));;

let EXISTS_ONE_THM = Miz3_inline.prove
 (`(?x. P x) <=> P one`,
  ("@binding:trivia.ml:90:4:EXISTS_ONE_THM:0", {miz|parameter P be 1->bool;
(exists x. P x) <=> P one by (GEN_REWRITE_TAC I [TAUT `(p <=> q) <=> (~p <=> ~q)`] THEN REWRITE_TAC [NOT_EXISTS_THM; FORALL_ONE_THM]);
|miz}));;

let ETA_ONE = Miz3_inline.prove
 (`!f:1->A. (\x. f one) = f`,
  ("@binding:trivia.ml:95:4:ETA_ONE:0", {miz|!(f:1->A). ((\x. f one) = f)
proof
  forall (f :1->A) x. (f :1->A) one = (f :1->A) x [sufficient]
  proof
    let f be 1->A;
    let x be 1;
    f one = f one [sufficient2] by REFL_TAC;
  qed by ONCE_REWRITE_TAC [one], sufficient2;
qed by REWRITE_TAC [FUN_EQ_THM], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Add the type "1" to the inductive type store.                             *)
(* ------------------------------------------------------------------------- *)

inductive_type_store :=
  ("1",(1,one_INDUCT,one_RECURSION))::(!inductive_type_store);;

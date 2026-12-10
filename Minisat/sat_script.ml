
let AND_IMP = Miz3_inline.prove
  (`!a b c. a /\ b ==> c <=> a ==> b ==> c`,("@binding:Minisat/sat_script.ml:2:4:AND_IMP:0", {miz|!(a:bool) (b:bool) (c:bool).
    ((a:bool) /\ (b:bool) ==> (c:bool)) =
    ((a:bool) ==> (b:bool) ==> (c:bool)) [1] by CONV_TAC TAUT;
|miz}));;
let AND_IMP2 = Miz3_inline.prove
  (`!a b c. a /\ b ==> c <=> (a<=>T) ==> b ==> c`,("@binding:Minisat/sat_script.ml:4:4:AND_IMP2:0", {miz|!(a:bool) (b:bool) (c:bool).
    ((a:bool) /\ (b:bool) ==> (c:bool)) =
    ((a:bool) = (T:bool) ==> (b:bool) ==> (c:bool)) [1] by CONV_TAC TAUT;
|miz}));;
let AND_IMP3 = Miz3_inline.prove
  (`!a b c. ~a /\ b ==> c <=> (a<=>F) ==> b ==> c`,("@binding:Minisat/sat_script.ml:6:4:AND_IMP3:0", {miz|!(a:bool) (b:bool) (c:bool).
    (~(a:bool) /\ (b:bool) ==> (c:bool)) =
    ((a:bool) = (F:bool) ==> (b:bool) ==> (c:bool)) [1] by CONV_TAC TAUT;
|miz}));;

let NOT_NOT = (Miz3_inline.theorem "@binding:Minisat/sat_script.ml:9:4:NOT_NOT:0" {miz|!(t:bool). ~ ~(t:bool) = (t:bool) [1] by ACCEPT_TAC (GEN_ALL (hd (CONJUNCTS (SPEC_ALL NOT_CLAUSES))));
|miz});;

let AND_INV = Miz3_inline.prove
  (`!a. (~a /\ a) <=> F`,("@binding:Minisat/sat_script.ml:11:4:AND_INV:0", {miz|!(a:bool). (~(a:bool) /\ (a:bool)) = (F:bool) [1] by CONV_TAC TAUT;
|miz}));;

let AND_INV_IMP = Miz3_inline.prove
  (`!a. a ==> ~a ==> F`,("@binding:Minisat/sat_script.ml:14:4:AND_INV_IMP:0", {miz|!(a:bool). (a:bool) ==> ~(a:bool) ==> (F:bool) [1] by CONV_TAC TAUT;
|miz}));;

let OR_DUAL = Miz3_inline.prove
  (`(~(a \/ b) ==> F) = (~a ==> ~b ==> F)`,("@binding:Minisat/sat_script.ml:17:4:OR_DUAL:0", {miz|parameter a b be bool;
(~((a:bool) \/ (b:bool)) ==> (F:bool)) =
(~(a:bool) ==> ~(b:bool) ==> (F:bool)) [1] by CONV_TAC TAUT;
|miz}));;

let OR_DUAL2 = Miz3_inline.prove
  (`(~(a \/ b) ==> F) = ((a==>F) ==> ~b ==> F)`,("@binding:Minisat/sat_script.ml:20:4:OR_DUAL2:0", {miz|parameter a b be bool;
(~((a:bool) \/ (b:bool)) ==> (F:bool)) =
(((a:bool) ==> (F:bool)) ==> ~(b:bool) ==> (F:bool)) [1] by CONV_TAC TAUT;
|miz}));;

let OR_DUAL3 = Miz3_inline.prove
  (`(~(~a \/ b) ==> F) = (a ==> ~b ==> F)`,("@binding:Minisat/sat_script.ml:23:4:OR_DUAL3:0", {miz|parameter a b be bool;
(~(~(a:bool) \/ (b:bool)) ==> (F:bool)) =
((a:bool) ==> ~(b:bool) ==> (F:bool)) [1] by CONV_TAC TAUT;
|miz}));;

let AND_INV2 = Miz3_inline.prove
  (`(~a ==> F) ==> (a==>F) ==> F`,("@binding:Minisat/sat_script.ml:26:4:AND_INV2:0", {miz|parameter a be bool;
(~(a:bool) ==> (F:bool)) ==> ((a:bool) ==> (F:bool)) ==> (F:bool) [1] by CONV_TAC TAUT;
|miz}))

let NOT_ELIM2 = Miz3_inline.prove
(`(~a ==> F) <=> a`,("@binding:Minisat/sat_script.ml:29:4:NOT_ELIM2:0", {miz|parameter a be bool;
(~(a:bool) ==> (F:bool)) = (a:bool) [1] by CONV_TAC TAUT;
|miz}))

let IMP_F_EQ_F = Miz3_inline.prove
  (`!t. (t ==> F) <=> (t <=> F)`,("@binding:Minisat/sat_script.ml:32:4:IMP_F_EQ_F:0", {miz|!(t:bool). ((t:bool) ==> (F:bool)) = (t:bool) = (F:bool) [1] by CONV_TAC TAUT;
|miz}));;

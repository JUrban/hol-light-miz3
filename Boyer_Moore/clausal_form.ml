(******************************************************************************)
(* FILE          : clausal_form.ml                                            *)
(* DESCRIPTION   : Functions for putting a formula into clausal form.         *)
(*                                                                            *)
(* READS FILES   : <none>                                                     *)
(* WRITES FILES  : <none>                                                     *)
(*                                                                            *)
(* AUTHOR        : R.J.Boulton                                                *)
(* DATE          : 13th May 1991                                              *)
(*                                                                            *)
(* LAST MODIFIED : R.J.Boulton                                                *)
(* DATE          : 12th October 1992                                          *)
(*                                                                            *)
(* LAST MODIFIED : P. Papapanagiotou (University of Edinburgh)                *)
(* DATE          : 2008                                                       *)
(******************************************************************************)

let IMP_DISJ_THM = (Miz3_inline.theorem "@binding:Boyer_Moore/clausal_form.ml:18:4:IMP_DISJ_THM:0" {miz|!(t1:bool) (t2:bool).
    ((t1:bool) ==> (t2:bool)) = (~(t1:bool) \/ (t2:bool)) [1] by ACCEPT_TAC (TAUT (parse_term "!t1 t2. t1 ==> t2 <=> ~t1 \\/ t2"));
|miz});;
let RIGHT_OR_OVER_AND = (Miz3_inline.theorem "@binding:Boyer_Moore/clausal_form.ml:19:4:RIGHT_OR_OVER_AND:0" {miz|!(t1:bool) (t2:bool) (t3:bool).
    ((t2:bool) /\ (t3:bool) \/ (t1:bool)) =
    (((t2:bool) \/ (t1:bool)) /\ ((t3:bool) \/ (t1:bool))) [1] by ACCEPT_TAC (TAUT
  (parse_term "!t1 t2 t3. t2 /\\ t3 \\/ t1 <=> (t2 \\/ t1) /\\ (t3 \\/ t1)"));
|miz});;
let LEFT_OR_OVER_AND = (Miz3_inline.theorem "@binding:Boyer_Moore/clausal_form.ml:20:4:LEFT_OR_OVER_AND:0" {miz|!(t1:bool) (t2:bool) (t3:bool).
    ((t1:bool) \/ (t2:bool) /\ (t3:bool)) =
    (((t1:bool) \/ (t2:bool)) /\ ((t1:bool) \/ (t3:bool))) [1] by ACCEPT_TAC (TAUT
  (parse_term "!t1 t2 t3. t1 \\/ t2 /\\ t3 <=> (t1 \\/ t2) /\\ (t1 \\/ t3)"));
|miz});;

(*============================================================================*)
(* Theorems for normalizing Boolean terms                                     *)
(*============================================================================*)

(*----------------------------------------------------------------------------*)
(* EQ_EXPAND = |- (x = y) = ((~x \/ y) /\ (~y \/ x))                          *)
(*----------------------------------------------------------------------------*)

let EQ_EXPAND =
 Miz3_inline.prove
  (`(x = y) = ((~x \/ y) /\ (~y \/ x))`,
   ("@binding:Boyer_Moore/clausal_form.ml:30:4:EQ_EXPAND:0", {miz|parameter y x be bool;
((x:bool) = (y:bool)) =
((~(x:bool) \/ (y:bool)) /\ (~(y:bool) \/ (x:bool))) [1]
proof
  ((T:bool) = (T:bool)) =
  ((~(T:bool) \/ (T:bool)) /\ (~(T:bool) \/ (T:bool))) [2]
    by REWRITE_TAC [];
  ((T:bool) = (F:bool)) =
  ((~(T:bool) \/ (F:bool)) /\ (~(F:bool) \/ (T:bool))) [3]
    by REWRITE_TAC [];
  ((T:bool) = (y:bool)) =
  ((~(T:bool) \/ (y:bool)) /\ (~(y:bool) \/ (T:bool))) [4]
    by MIZ3_HOL_BRANCHES [] 2 (BOOL_CASES_TAC (parse_term "y:bool")),2,3;
  ((F:bool) = (T:bool)) =
  ((~(F:bool) \/ (T:bool)) /\ (~(T:bool) \/ (F:bool))) [5]
    by REWRITE_TAC [];
  ((F:bool) = (F:bool)) =
  ((~(F:bool) \/ (F:bool)) /\ (~(F:bool) \/ (F:bool))) [6]
    by REWRITE_TAC [];
  ((F:bool) = (y:bool)) =
  ((~(F:bool) \/ (y:bool)) /\ (~(y:bool) \/ (F:bool))) [7]
    by MIZ3_HOL_BRANCHES [] 2 (BOOL_CASES_TAC (parse_term "y:bool")),5,6;
qed by MIZ3_HOL_BRANCHES [] 2 (BOOL_CASES_TAC (parse_term "x:bool")),4,7;
|miz}));;

(*----------------------------------------------------------------------------*)
(* IMP_EXPAND = |- (x ==> y) = (~x \/ y)                                      *)
(*----------------------------------------------------------------------------*)

let IMP_EXPAND = (Miz3_inline.theorem "@binding:Boyer_Moore/clausal_form.ml:41:4:IMP_EXPAND:0" {miz|parameter x y be bool;
((x:bool) ==> (y:bool)) = (~(x:bool) \/ (y:bool)) [1] by ACCEPT_TAC (SPEC (parse_term "y:bool") (SPEC (parse_term "x:bool") IMP_DISJ_THM));
|miz});;

(*----------------------------------------------------------------------------*)
(* COND_EXPAND = |- (x => y | z) = ((~x \/ y) /\ (x \/ z))                    *)
(*----------------------------------------------------------------------------*)

let COND_EXPAND =
 Miz3_inline.prove
  (`(if x then y else z) = ((~x \/ y) /\ (x \/ z))`,
   ("@binding:Boyer_Moore/clausal_form.ml:47:4:COND_EXPAND:0", {miz|parameter y x z be bool;
(if (x:bool) then (y:bool) else (z:bool)) =
((~(x:bool) \/ (y:bool)) /\ ((x:bool) \/ (z:bool))) [1]
proof
  (if (T:bool) then (T:bool) else (T:bool)) =
  ((~(T:bool) \/ (T:bool)) /\ ((T:bool) \/ (T:bool))) [2]
    by REWRITE_TAC [];
  (if (T:bool) then (T:bool) else (F:bool)) =
  ((~(T:bool) \/ (T:bool)) /\ ((T:bool) \/ (F:bool))) [3]
    by REWRITE_TAC [];
  (if (T:bool) then (T:bool) else (z:bool)) =
  ((~(T:bool) \/ (T:bool)) /\ ((T:bool) \/ (z:bool))) [4]
    by MIZ3_HOL_BRANCHES [] 2 (BOOL_CASES_TAC (parse_term "z:bool")),2,3;
  (if (T:bool) then (F:bool) else (T:bool)) =
  ((~(T:bool) \/ (F:bool)) /\ ((T:bool) \/ (T:bool))) [5]
    by REWRITE_TAC [];
  (if (T:bool) then (F:bool) else (F:bool)) =
  ((~(T:bool) \/ (F:bool)) /\ ((T:bool) \/ (F:bool))) [6]
    by REWRITE_TAC [];
  (if (T:bool) then (F:bool) else (z:bool)) =
  ((~(T:bool) \/ (F:bool)) /\ ((T:bool) \/ (z:bool))) [7]
    by MIZ3_HOL_BRANCHES [] 2 (BOOL_CASES_TAC (parse_term "z:bool")),5,6;
  (if (T:bool) then (y:bool) else (z:bool)) =
  ((~(T:bool) \/ (y:bool)) /\ ((T:bool) \/ (z:bool))) [8]
    by MIZ3_HOL_BRANCHES [] 2 (BOOL_CASES_TAC (parse_term "y:bool")),4,7;
  (if (F:bool) then (T:bool) else (T:bool)) =
  ((~(F:bool) \/ (T:bool)) /\ ((F:bool) \/ (T:bool))) [9]
    by REWRITE_TAC [];
  (if (F:bool) then (T:bool) else (F:bool)) =
  ((~(F:bool) \/ (T:bool)) /\ ((F:bool) \/ (F:bool))) [10]
    by REWRITE_TAC [];
  (if (F:bool) then (T:bool) else (z:bool)) =
  ((~(F:bool) \/ (T:bool)) /\ ((F:bool) \/ (z:bool))) [11]
    by MIZ3_HOL_BRANCHES [] 2 (BOOL_CASES_TAC (parse_term "z:bool")),9,10;
  (if (F:bool) then (F:bool) else (T:bool)) =
  ((~(F:bool) \/ (F:bool)) /\ ((F:bool) \/ (T:bool))) [12]
    by REWRITE_TAC [];
  (if (F:bool) then (F:bool) else (F:bool)) =
  ((~(F:bool) \/ (F:bool)) /\ ((F:bool) \/ (F:bool))) [13]
    by REWRITE_TAC [];
  (if (F:bool) then (F:bool) else (z:bool)) =
  ((~(F:bool) \/ (F:bool)) /\ ((F:bool) \/ (z:bool))) [14]
    by MIZ3_HOL_BRANCHES [] 2 (BOOL_CASES_TAC (parse_term "z:bool")),12,13;
  (if (F:bool) then (y:bool) else (z:bool)) =
  ((~(F:bool) \/ (y:bool)) /\ ((F:bool) \/ (z:bool))) [15]
    by MIZ3_HOL_BRANCHES [] 2 (BOOL_CASES_TAC (parse_term "y:bool")),11,14;
qed
  by MIZ3_HOL_BRANCHES [] 2 (BOOL_CASES_TAC (parse_term "x:bool")),8,15;
|miz}));;

(*----------------------------------------------------------------------------*)
(* NOT_NOT_NORM = |- ~~x = x                                                  *)
(*----------------------------------------------------------------------------*)

let NOT_NOT_NORM = (Miz3_inline.theorem "@binding:Boyer_Moore/clausal_form.ml:59:4:NOT_NOT_NORM:0" {miz|parameter x be bool;
~ ~(x:bool) = (x:bool) [1] by ACCEPT_TAC (SPEC (parse_term "x:bool") (CONJUNCT1 NOT_CLAUSES));
|miz});;

(*----------------------------------------------------------------------------*)
(* NOT_CONJ_NORM = |- ~(x /\ y) = (~x \/ ~y)                                  *)
(*----------------------------------------------------------------------------*)

let NOT_CONJ_NORM = (Miz3_inline.theorem "@binding:Boyer_Moore/clausal_form.ml:65:4:NOT_CONJ_NORM:0" {miz|parameter x y be bool;
~((x:bool) /\ (y:bool)) = (~(x:bool) \/ ~(y:bool)) [1] by ACCEPT_TAC (CONJUNCT1
  (SPEC (parse_term "y:bool") (SPEC (parse_term "x:bool") DE_MORGAN_THM)));
|miz});;

(*----------------------------------------------------------------------------*)
(* NOT_DISJ_NORM = |- ~(x \/ y) = (~x /\ ~y)                                  *)
(*----------------------------------------------------------------------------*)

let NOT_DISJ_NORM = (Miz3_inline.theorem "@binding:Boyer_Moore/clausal_form.ml:71:4:NOT_DISJ_NORM:0" {miz|parameter x y be bool;
~((x:bool) \/ (y:bool)) = (~(x:bool) /\ ~(y:bool)) [1] by ACCEPT_TAC (CONJUNCT2
  (SPEC (parse_term "y:bool") (SPEC (parse_term "x:bool") DE_MORGAN_THM)));
|miz});;

(*----------------------------------------------------------------------------*)
(* LEFT_DIST_NORM = |- x \/ (y /\ z) = (x \/ y) /\ (x \/ z)                   *)
(*----------------------------------------------------------------------------*)

let LEFT_DIST_NORM =
 (Miz3_inline.theorem "@binding:Boyer_Moore/clausal_form.ml:77:4:LEFT_DIST_NORM:0" {miz|parameter y x z be bool;
((x:bool) \/ (y:bool) /\ (z:bool)) =
(((x:bool) \/ (y:bool)) /\ ((x:bool) \/ (z:bool))) [1] by ACCEPT_TAC (SPEC (parse_term "z:bool")
  (SPEC (parse_term "y:bool") (SPEC (parse_term "x:bool") LEFT_OR_OVER_AND)));
|miz});;

(*----------------------------------------------------------------------------*)
(* RIGHT_DIST_NORM = |- (x /\ y) \/ z = (x \/ z) /\ (y \/ z)                  *)
(*----------------------------------------------------------------------------*)

let RIGHT_DIST_NORM =
 (Miz3_inline.theorem "@binding:Boyer_Moore/clausal_form.ml:84:4:RIGHT_DIST_NORM:0" {miz|parameter x y z be bool;
((x:bool) /\ (y:bool) \/ (z:bool)) =
(((x:bool) \/ (z:bool)) /\ ((y:bool) \/ (z:bool))) [1] by ACCEPT_TAC (SPEC (parse_term "y:bool")
  (SPEC (parse_term "x:bool") (SPEC (parse_term "z:bool") RIGHT_OR_OVER_AND)));
|miz});;

(*----------------------------------------------------------------------------*)
(* CONJ_ASSOC_NORM = |- (x /\ y) /\ z = x /\ (y /\ z)                         *)
(*----------------------------------------------------------------------------*)

let CONJ_ASSOC_NORM =
 (Miz3_inline.theorem "@binding:Boyer_Moore/clausal_form.ml:91:4:CONJ_ASSOC_NORM:0" {miz|parameter x y z be bool;
(((x:bool) /\ (y:bool)) /\ (z:bool)) =
((x:bool) /\ (y:bool) /\ (z:bool)) [1] by ACCEPT_TAC (SYM
  (SPEC (parse_term "z:bool")
     (SPEC (parse_term "y:bool") (SPEC (parse_term "x:bool") CONJ_ASSOC))));
|miz});;

(*----------------------------------------------------------------------------*)
(* DISJ_ASSOC_NORM = |- (x \/ y) \/ z = x \/ (y \/ z)                         *)
(*----------------------------------------------------------------------------*)

let DISJ_ASSOC_NORM =
 (Miz3_inline.theorem "@binding:Boyer_Moore/clausal_form.ml:98:4:DISJ_ASSOC_NORM:0" {miz|parameter x y z be bool;
(((x:bool) \/ (y:bool)) \/ (z:bool)) =
((x:bool) \/ (y:bool) \/ (z:bool)) [1] by ACCEPT_TAC (SYM
  (SPEC (parse_term "z:bool")
     (SPEC (parse_term "y:bool") (SPEC (parse_term "x:bool") DISJ_ASSOC))));
|miz});;

(*============================================================================*)
(* Conversions for rewriting Boolean terms                                    *)
(*============================================================================*)

let COND_EXPAND_CONV = REWR_CONV COND_EXPAND;;
let CONJ_ASSOC_NORM_CONV = REWR_CONV CONJ_ASSOC_NORM;;
let DISJ_ASSOC_NORM_CONV = REWR_CONV DISJ_ASSOC_NORM;;
let EQ_EXPAND_CONV = REWR_CONV EQ_EXPAND;;
let IMP_EXPAND_CONV = REWR_CONV IMP_EXPAND;;
let LEFT_DIST_NORM_CONV = REWR_CONV LEFT_DIST_NORM;;
let NOT_CONJ_NORM_CONV = REWR_CONV NOT_CONJ_NORM;;
let NOT_DISJ_NORM_CONV = REWR_CONV NOT_DISJ_NORM;;
let NOT_NOT_NORM_CONV = REWR_CONV NOT_NOT_NORM;;
let RIGHT_DIST_NORM_CONV = REWR_CONV RIGHT_DIST_NORM;;

(*----------------------------------------------------------------------------*)
(* NOT_CONV : conv                                                            *)
(*                                                                            *)
(*    |- !t. ~~t = t                                                          *)
(*    |- ~T = F                                                               *)
(*    |- ~F = T                                                               *)
(*----------------------------------------------------------------------------*)

let NOT_CONV =
try (
 let [th1;th2;th3] = CONJUNCTS NOT_CLAUSES
 in fun tm ->
 (let arg = dest_neg tm
  in  if (is_T arg) then th2
      else if (is_F arg) then th3
      else SPEC (dest_neg arg) th1
 )
) with Failure _ -> failwith "NOT_CONV";;

(*----------------------------------------------------------------------------*)
(* AND_CONV : conv                                                            *)
(*                                                                            *)
(*    |- T /\ t = t                                                           *)
(*    |- t /\ T = t                                                           *)
(*    |- F /\ t = F                                                           *)
(*    |- t /\ F = F                                                           *)
(*    |- t /\ t = t                                                           *)
(*----------------------------------------------------------------------------*)

let AND_CONV =
try (
 let [th1;th2;th3;th4;th5] = map GEN_ALL (CONJUNCTS (SPEC_ALL AND_CLAUSES))
 in fun tm ->
 (let (arg1,arg2) = dest_conj tm
  in  if (is_T arg1) then SPEC arg2 th1
      else if (is_T arg2) then SPEC arg1 th2
      else if (is_F arg1) then SPEC arg2 th3
      else if (is_F arg2) then SPEC arg1 th4
      else if (arg1 = arg2) then SPEC arg1 th5
      else failwith ""
  )
 ) with Failure _ -> failwith "AND_CONV" ;;

(*----------------------------------------------------------------------------*)
(* OR_CONV : conv                                                             *)
(*                                                                            *)
(*    |- T \/ t = T                                                           *)
(*    |- t \/ T = T                                                           *)
(*    |- F \/ t = t                                                           *)
(*    |- t \/ F = t                                                           *)
(*    |- t \/ t = t                                                           *)
(*----------------------------------------------------------------------------*)

let OR_CONV =
try (
 let [th1;th2;th3;th4;th5] = map GEN_ALL (CONJUNCTS (SPEC_ALL OR_CLAUSES))
 in fun tm ->
 (let (arg1,arg2) = dest_disj tm
  in  if (is_T arg1) then SPEC arg2 th1
      else if (is_T arg2) then SPEC arg1 th2
      else if (is_F arg1) then SPEC arg2 th3
      else if (is_F arg2) then SPEC arg1 th4
      else if (arg1 = arg2) then SPEC arg1 th5
      else failwith ""
 )
) with Failure _ -> failwith "OR_CONV";;

(*============================================================================*)
(* Conversions for obtaining `clausal' form                                   *)
(*============================================================================*)

(*----------------------------------------------------------------------------*)
(* EQ_IMP_COND_ELIM_CONV : (term -> bool) -> conv                             *)
(*                                                                            *)
(* Eliminates Boolean equalities, Boolean conditionals, and implications from *)
(* terms consisting of =,==>,COND,/\,\/,~ and atoms. The atoms are specified  *)
(* by the predicate that the conversion takes as its first argument.          *)
(*----------------------------------------------------------------------------*)

let rec EQ_IMP_COND_ELIM_CONV is_atom tm =
try
 (if (is_atom tm) then ALL_CONV tm
  else if (is_neg tm) then (RAND_CONV (EQ_IMP_COND_ELIM_CONV is_atom)) tm
  else if (is_eq tm) then
     ((RATOR_CONV (RAND_CONV (EQ_IMP_COND_ELIM_CONV is_atom))) THENC
      (RAND_CONV (EQ_IMP_COND_ELIM_CONV is_atom)) THENC
      EQ_EXPAND_CONV) tm
  else if (is_imp tm) then
     ((RATOR_CONV (RAND_CONV (EQ_IMP_COND_ELIM_CONV is_atom))) THENC
      (RAND_CONV (EQ_IMP_COND_ELIM_CONV is_atom)) THENC
      IMP_EXPAND_CONV) tm
  else if (is_cond tm) then
     ((RATOR_CONV
        (RATOR_CONV (RAND_CONV (EQ_IMP_COND_ELIM_CONV is_atom)))) THENC
      (RATOR_CONV (RAND_CONV (EQ_IMP_COND_ELIM_CONV is_atom))) THENC
      (RAND_CONV (EQ_IMP_COND_ELIM_CONV is_atom)) THENC
      COND_EXPAND_CONV) tm
  else ((RATOR_CONV (RAND_CONV (EQ_IMP_COND_ELIM_CONV is_atom))) THENC
        (RAND_CONV (EQ_IMP_COND_ELIM_CONV is_atom))) tm
 ) with Failure _ -> failwith "EQ_IMP_COND_ELIM_CONV";;

(*----------------------------------------------------------------------------*)
(* MOVE_NOT_DOWN_CONV : (term -> bool) -> conv -> conv                        *)
(*                                                                            *)
(* Moves negations down through a term consisting of /\,\/,~ and atoms. The   *)
(* atoms are specified by a predicate (first argument). When a negation has   *)
(* reached an atom, the conversion `conv' (second argument) is applied to the *)
(* negation of the atom. `conv' is also applied to any non-negated atoms      *)
(* encountered. T and F are eliminated.                                       *)
(*----------------------------------------------------------------------------*)

let rec MOVE_NOT_DOWN_CONV is_atom conv tm =
try
 (if (is_atom tm) then (conv tm)
  else if (is_neg tm)
  then ((let tm' = rand tm
         in  if (is_atom tm') then ((conv THENC (TRY_CONV NOT_CONV)) tm)
             else if (is_neg tm') then (NOT_NOT_NORM_CONV THENC
                                   (MOVE_NOT_DOWN_CONV is_atom conv)) tm
             else if (is_conj tm') then
                (NOT_CONJ_NORM_CONV THENC
                 (RATOR_CONV (RAND_CONV (MOVE_NOT_DOWN_CONV is_atom conv)))
                                                                          THENC
                 (RAND_CONV (MOVE_NOT_DOWN_CONV is_atom conv)) THENC
                 (TRY_CONV AND_CONV)) tm
             else if (is_disj tm') then
                (NOT_DISJ_NORM_CONV THENC
                 (RATOR_CONV (RAND_CONV (MOVE_NOT_DOWN_CONV is_atom conv)))
                                                                          THENC
                 (RAND_CONV (MOVE_NOT_DOWN_CONV is_atom conv)) THENC
                 (TRY_CONV OR_CONV)) tm
             else failwith ""))
  else if (is_conj tm) then
     ((RATOR_CONV (RAND_CONV (MOVE_NOT_DOWN_CONV is_atom conv))) THENC
      (RAND_CONV (MOVE_NOT_DOWN_CONV is_atom conv)) THENC
      (TRY_CONV AND_CONV)) tm
  else if (is_disj tm) then
     ((RATOR_CONV (RAND_CONV (MOVE_NOT_DOWN_CONV is_atom conv))) THENC
      (RAND_CONV (MOVE_NOT_DOWN_CONV is_atom conv)) THENC
      (TRY_CONV OR_CONV)) tm
  else failwith ""
 ) with Failure _ -> failwith "MOVE_NOT_DOWN_CONV";;

(*----------------------------------------------------------------------------*)
(* CONJ_LINEAR_CONV : conv                                                    *)
(*                                                                            *)
(* Linearizes conjuncts using the following conversion applied recursively:   *)
(*                                                                            *)
(*    "(x /\ y) /\ z"                                                         *)
(*    ================================                                        *)
(*    |- (x /\ y) /\ z = x /\ (y /\ z)                                        *)
(*----------------------------------------------------------------------------*)

let rec CONJ_LINEAR_CONV tm =
try
 (if ((is_conj tm) && (is_conj (rand (rator tm))))
  then (CONJ_ASSOC_NORM_CONV THENC
        (RAND_CONV (TRY_CONV CONJ_LINEAR_CONV)) THENC
        (TRY_CONV CONJ_LINEAR_CONV)) tm
  else failwith ""
 ) with Failure _ -> failwith "CONJ_LINEAR_CONV";;

(*----------------------------------------------------------------------------*)
(* CONJ_NORM_FORM_CONV : conv                                                 *)
(*                                                                            *)
(* Puts a term involving /\ and \/ into conjunctive normal form. Anything     *)
(* other than /\ and \/ is taken to be an atom and is not processed.          *)
(*                                                                            *)
(* The conjunction returned is linear, i.e. the conjunctions are associated   *)
(* to the right. Each conjunct is a linear disjunction.                       *)
(*----------------------------------------------------------------------------*)

let rec CONJ_NORM_FORM_CONV tm =
try
 (if (is_disj tm) then
     (if (is_conj (rand (rator tm))) then
         ((RATOR_CONV
              (RAND_CONV ((RATOR_CONV (RAND_CONV CONJ_NORM_FORM_CONV)) THENC
                          (RAND_CONV CONJ_NORM_FORM_CONV)))) THENC
          (RAND_CONV CONJ_NORM_FORM_CONV) THENC
          RIGHT_DIST_NORM_CONV THENC
          (RATOR_CONV (RAND_CONV CONJ_NORM_FORM_CONV)) THENC
          (RAND_CONV CONJ_NORM_FORM_CONV) THENC
          (TRY_CONV CONJ_LINEAR_CONV)) tm
      else if (is_conj (rand tm)) then
         ((RATOR_CONV (RAND_CONV CONJ_NORM_FORM_CONV)) THENC
          (RAND_CONV ((RATOR_CONV (RAND_CONV CONJ_NORM_FORM_CONV)) THENC
                      (RAND_CONV CONJ_NORM_FORM_CONV))) THENC
          LEFT_DIST_NORM_CONV THENC
          (RATOR_CONV (RAND_CONV CONJ_NORM_FORM_CONV)) THENC
          (RAND_CONV CONJ_NORM_FORM_CONV) THENC
          (TRY_CONV CONJ_LINEAR_CONV)) tm
      else if (is_disj (rand (rator tm))) then
         (DISJ_ASSOC_NORM_CONV THENC CONJ_NORM_FORM_CONV) tm
      else (let th = RAND_CONV CONJ_NORM_FORM_CONV tm
            in  let tm' = rhs (concl th)
            in  if (is_conj (rand tm'))
                then (TRANS th (CONJ_NORM_FORM_CONV tm'))
                else th))
  else if (is_conj tm) then
     ((RATOR_CONV (RAND_CONV CONJ_NORM_FORM_CONV)) THENC
      (RAND_CONV CONJ_NORM_FORM_CONV) THENC
      (TRY_CONV CONJ_LINEAR_CONV)) tm
  else ALL_CONV tm
 ) with Failure _ -> failwith "CONJ_NORM_FORM_CONV";;

(*----------------------------------------------------------------------------*)
(* has_boolean_args_and_result : term -> bool                                 *)
(*                                                                            *)
(* Yields true if and only if the term is of type ":bool", and if it is a     *)
(* function application, all the arguments are of type ":bool".               *)
(*----------------------------------------------------------------------------*)

let has_boolean_args_and_result tm =
try
 (let args = snd (strip_comb tm)
  in  let types = (type_of tm)::(map type_of args)
  in  (subtract (setify types) [`:bool`]) = [] )
 with Failure _ -> (type_of tm = `:bool`);;

(*----------------------------------------------------------------------------*)
(* CLAUSAL_FORM_CONV : conv                                                   *)
(*                                                                            *)
(* Puts into clausal form terms consisting of =,==>,COND,/\,\/,~ and atoms.   *)
(*----------------------------------------------------------------------------*)

let CLAUSAL_FORM_CONV tm =
try (
 let is_atom tm =
    (not (has_boolean_args_and_result tm)) || (is_var tm) || (is_const tm)
 in
 ((EQ_IMP_COND_ELIM_CONV is_atom) THENC
  (MOVE_NOT_DOWN_CONV is_atom ALL_CONV) THENC
  CONJ_NORM_FORM_CONV) tm
 ) with Failure _ -> failwith "CLAUSAL_FORM_CONV";;

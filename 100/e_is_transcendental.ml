(*
 *  HOL Light proof that e is transcendental.
 *
 *  This HOL Light proof and its relationship to the informal proof is
 *  described in :
 *
 *  "Formalizing a Proof that e is Transcendental", Journal of Formal
 *  Reasoning, Vol 4, No 1. 2011.
 *
 *  It follows the informal proof provided by the good folks at the
 *  planetmath website:
 *
 *  http://planetmath.org/encyclopedia/EIsTranscendental2.html
 *
 *  Note: the original proof script linked to in the above paper
 *  partitioned the proofs amongst several files, each encapsulated
 *  in an Ocaml module.  This file has simply concatenated those files
 *  and hence the module structure persists.
 *
 *  Jesse Bingham, Jan 2012
 *  jesse.d.bingham@intel.com
 *  jesse.bingham@gmail.com
 *)

(* Added 2022-07-29: use the original version of the prove function,
 * which did not complain about additional assumptions in the result,
 * though or clarity, give it a different name PROVE (uppercase).
 * Theorems with extra assumptions are used in a few places here so
 * it seemed easier to do this rather than modify the proofs.
 *)

let PROVE(t,tac) =
  let th = TAC_PROOF(([],t),tac) in
  let t' = concl th in
  if t' = t then th else
  try EQ_MP (ALPHA t' t) th
  with Failure _ -> failwith "PROVE: justification generated wrong theorem";;

(* this is needed since the sum from the HOL core (iter.ml, i think)
 * which is used below, gets overwritten when Library/analysis.ml is loaded.
 *)
let OLD_SUM = (Miz3_inline.theorem "@binding:100/e_is_transcendental.ml:42:4:OLD_SUM:0" {miz|(sum :(A->bool)->(A->real)->real) = iterate (+) by MIZ3_HOL_DEFINITION "sum";
|miz});;

(* required stuff from HOL Light library... *)
needs "Library/binomial.ml";;
needs "Library/analysis.ml";;
needs "Library/transc.ml";;
needs "Library/prime.ml";;
needs "Library/iter.ml";;
needs "Library/integer.ml";;
needs "Library/floor.ml";;
(* get def of transcendental from Harrison's Liouville proof  *)
needs "100/liouville.ml";;

prioritize_real();;

(*
 *  A few misculaneous proof utility functions
 *)

(* A listified version of ADD_ASSUM *)
let ADD_ASSUMS lst thm =
    let f x y = ADD_ASSUM y x in
    List.fold_left f thm lst
;;
(* A tactic that takes a goal with an assumption A /\ B and replaces
 * it with a goal with the two assumptions A and B
 *)
let SPLIT_CONJOINED_ASSUMPT_TAC t =
    (UNDISCH_TAC t) THEN
    (ONCE_REWRITE_TAC [TAUT `(X /\ Y ==> Z) <=> (X ==> Y ==> Z)`]) THEN
    (DISCH_TAC THEN DISCH_TAC)
;;
(* Adds an assumption and discharges it in one fell swoop *)
let ADD_ASSUM_DISCH ass thm = DISCH ass (ADD_ASSUM ass thm);;
(* BRW = Bolean ReWrite *)
let BRW t f = ONCE_REWRITE_RULE [TAUT t] f;;
(* Those two boolean rewrites come in handy *)
let BRW0 f = BRW `(X ==> Y ==> Z) <=> (X /\ Y ==> Z)` f;;
let BRW1 f = BRW `(X /\ Y ==> Z) <=> (X ==> Y ==> Z)` f;;
(* a bunch of trivial real theorems that are useful for
 * rewriting/simplifying/mesoning
 *)
let rewrites0 = map REAL_ARITH [`&0 + (y:real) = y`;`(x:real) * &0 = &0`;`(&1:real) + &0 = &1`;`(x:real) * &1 = x`];;

module Pm_lemma1 = struct

let PDI_DEF = new_recursive_definition num_RECURSION
    `    (poly_diff_iter p 0 = p)
      /\ (poly_diff_iter p (SUC n) = poly_diff (poly_diff_iter p n))
    `
let PDI_POLY_DIFF_COMM = PROVE(
    `! p n.(poly_diff_iter (poly_diff p) n) = (poly_diff (poly_diff_iter p n))`,
    (Miz3_inline.tactic ~facts:["Pm_lemma1.PDI_DEF",PDI_DEF] ("@binding:100/e_is_transcendental.ml:92:4:Pm_lemma1.PDI_POLY_DIFF_COMM:0", {miz|forall p n.
    poly_diff_iter (poly_diff p) n = poly_diff (poly_diff_iter p n)
proof
  let p be (real)list;
  poly_diff_iter (poly_diff p) 0 = poly_diff (poly_diff_iter p 0) [base] by ASM_SIMP_TAC [Pm_lemma1.PDI_DEF];
  now [step]
    let n be num;
    assume poly_diff_iter (poly_diff p) n = poly_diff (poly_diff_iter p n) [hyp];
    thus poly_diff_iter (poly_diff p) (SUC n) =
    poly_diff (poly_diff_iter p (SUC n)) by ASM_SIMP_TAC [Pm_lemma1.PDI_DEF], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}))
)

let SODN = new_definition
    `SODN p n = iterate poly_add (0..n) (\i.poly_diff_iter p i)`
;;
let SOD = new_definition `!p. SOD p = SODN p (LENGTH p)`;;

let PHI = new_definition `Phi f x = (exp (-- x)) * (poly (SOD f) x)`

let PLANETMATH_EQN_1_1_1 = PROVE(
    `! x f.((Phi f) diffl ((exp (--x)) * ((poly (poly_diff (SOD f)) x) - (poly (SOD f) x))) )(x)`,
    (Miz3_inline.tactic ~facts:["Pm_lemma1.PHI",PHI] ("@binding:100/e_is_transcendental.ml:104:4:Pm_lemma1.PLANETMATH_EQN_1_1_1:0", {miz|forall x f.
    (Phi f diffl
     exp (--x) * (poly (poly_diff (SOD f)) x - poly (SOD f) x))
    x
proof
  let x be real;
  let f be (real)list;
  ((\x. exp (--x) * poly (SOD f) x) diffl
   --exp (--x) * poly (SOD f) x + poly (poly_diff (SOD f)) x * exp (--x))
  x [sufficient2] by exec_tactic "let lem1 =\n  SPECL\n    [parse_term \"\\\\x.exp (--x)\";\n    parse_term \"\\\\x.poly (SOD f) x\";\n    parse_term \"--(exp (--x))\";\n    parse_term \"poly (poly_diff (SOD f)) x\";\n    parse_term \"x:real\"] DIFF_MUL in\nlet EXP_NEG_X_DIFF =\n  PROVE\n    ((parse_term \"!x. ((\\\\x.exp (--x)) diffl (-- (exp (--x))))(x)\"),\n      (then_ (then_ STRIP_TAC DIFF_TAC) REAL_ARITH_TAC)) in\nlet lem2 = SPEC (parse_term \"x:real\") EXP_NEG_X_DIFF in\nlet lem3 = SPECL [parse_term \"SOD f\"; parse_term \"x:real\"] POLY_DIFF in\nlet lem4 = CONJ lem2 lem3 in\nlet lem5 = BETA_RULE (MP lem1 lem4) in ACCEPT_TAC lem5";
  ((\x. exp (--x) * poly (SOD f) x) diffl
   exp (--x) * (poly (poly_diff (SOD f)) x - poly (SOD f) x))
  x [sufficient] by exec_tactic "let lem6 = REAL_ARITH (parse_term \"(a*(b - c)) = (-- a*c) + (b*a)\") in\nREWRITE_TAC [lem6]", sufficient2;
qed by exec_tactic "let PHI_abs =\n  PROVE\n    ((parse_term \"Phi f  = \\\\x.((exp (-- x)) * (poly (SOD f) x))\"),\n      (then_\n         (PURE_REWRITE_TAC\n            [SYM (ABS (parse_term \"x:real\") (SPEC_ALL Pm_lemma1.PHI))])\n         (ACCEPT_TAC (SYM (ETA_CONV (parse_term \"\\\\x.(Phi f x)\")))))) in\nREWRITE_TAC [PHI_abs]", sufficient;
|miz}))
)

let POLY_SUB = PROVE(
        `!p1 p2 x. poly (p1 ++ (neg p2)) x = poly p1 x - poly p2 x`,
        (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:130:4:Pm_lemma1.POLY_SUB:0", {miz|forall p1 p2 x. poly (p1 ++ neg p2) x = poly p1 x - poly p2 x by (REWRITE_TAC [POLY_ADD; poly_neg; POLY_CMUL] THEN REAL_ARITH_TAC);
|miz}))
)
let ZERO_INSERT_NUMSEG = PROVE(
    `!n. (0..n) = (0 INSERT (1..n))`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:134:4:Pm_lemma1.ZERO_INSERT_NUMSEG:0", {miz|forall n. 0..n = 0 INSERT (1..n) by exec_tactic "let lem01 =\n  SIMP_RULE [ARITH_RULE (parse_term \"0 <= n\")]\n    (SPECL [parse_term \"0\"; parse_term \"n:num\"] NUMSEG_LREC) in\nlet lem02 = SIMP_RULE [ARITH_RULE (parse_term \"0 + 1 = 1\")] lem01 in\nACCEPT_TAC (GEN_ALL (GSYM lem02))";
|miz}))
)
let PDI_POLYDIFF_SUC_LEMMA = PROVE(
    `!f n .(poly_diff_iter (poly_diff f) n) = poly_diff_iter f (SUC n)`,
    (Miz3_inline.tactic ~facts:["Pm_lemma1.PDI_DEF",PDI_DEF; "Pm_lemma1.PDI_POLY_DIFF_COMM",PDI_POLY_DIFF_COMM] ("@binding:100/e_is_transcendental.ml:140:4:Pm_lemma1.PDI_POLYDIFF_SUC_LEMMA:0", {miz|forall f n. poly_diff_iter (poly_diff f) n = poly_diff_iter f (SUC n)
proof
  let f be (real)list;
  poly_diff_iter (poly_diff f) 0 = poly_diff_iter f (SUC 0) [base] by SIMP_TAC [Pm_lemma1.PDI_DEF];
  now [step]
    let n be num;
    assume poly_diff_iter (poly_diff f) n = poly_diff_iter f (SUC n) [hyp];
    thus poly_diff_iter (poly_diff f) (SUC n) = poly_diff_iter f (SUC (SUC n))
    proof
      poly_diff (poly_diff_iter (poly_diff f) n) =
      poly_diff (poly_diff_iter f (SUC n)) [sufficient] by (ONCE_REWRITE_TAC [Pm_lemma1.PDI_DEF] THEN SIMP_TAC [Pm_lemma1.PDI_POLY_DIFF_COMM]), hyp;
    qed by ONCE_REWRITE_TAC [Pm_lemma1.PDI_DEF], sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}))
)
let SOD_POLY_DIFF_ITERATE = PROVE(
    `!f .(SOD (poly_diff f)) = iterate (++) (1..(LENGTH f)) (\i.poly_diff_iter f i)`,
    (Miz3_inline.tactic ~facts:["Pm_lemma1.PDI_DEF",PDI_DEF; "Pm_lemma1.PDI_POLYDIFF_SUC_LEMMA",PDI_POLYDIFF_SUC_LEMMA; "Pm_lemma1.SOD",SOD; "Pm_lemma1.SODN",SODN] ("@binding:100/e_is_transcendental.ml:149:4:Pm_lemma1.SOD_POLY_DIFF_ITERATE:0", {miz|forall f.
    SOD (poly_diff f) =
    iterate (++) (1..LENGTH f) (\i. poly_diff_iter f i)
proof
  iterate (++) (0..LENGTH (poly_diff ([] :(real)list)))
  (\i. poly_diff_iter ([] :(real)list) (SUC i)) =
  iterate (++) (1..LENGTH ([] :(real)list))
  (\i. poly_diff_iter ([] :(real)list) i) [base]
  proof
    poly_diff_iter [] (SUC 0) = neutral (++) [sufficient6] by (ONCE_REWRITE_TAC [POLY_ADD_IDENT] THEN SIMP_TAC [Pm_lemma1.PDI_DEF; POLY_DIFF_CLAUSES]);
    poly_diff_iter [] (SUC 0) =
    iterate (++) (1..0) (\i. poly_diff_iter [] i) [sufficient5] by exec_tactic "let lemA1 = SPECL [parse_term \"1\"; parse_term \"0\"] NUMSEG_EMPTY in\nlet lemA2 = SIMP_RULE [ARITH_RULE (parse_term \"0 < 1\")] lemA1 in\nSIMP_TAC [lemA2; MATCH_MP ITERATE_CLAUSES_GEN MONOIDAL_POLY_ADD]", sufficient6;
    iterate (++) (0..0) (\i. poly_diff_iter [] (SUC i)) =
    iterate (++) (1..0) (\i. poly_diff_iter [] i) [sufficient4] by SIMP_TAC [NUMSEG_SING; MONOIDAL_POLY_ADD; ITERATE_SING], sufficient5;
  qed by SIMP_TAC [poly_diff; LENGTH], sufficient4;
  now [step]
    let h be real;
    let t be (real)list;
    assume iterate (++) (0..LENGTH (poly_diff t)) (\i. poly_diff_iter t (SUC i)) =
    iterate (++) (1..LENGTH t) (\i. poly_diff_iter t i) [hyp];
    thus iterate (++) (0..LENGTH (poly_diff (CONS h t)))
    (\i. poly_diff_iter (CONS h t) (SUC i)) =
    iterate (++) (1..LENGTH (CONS h t)) (\i. poly_diff_iter (CONS h t) i) by exec_tactic "let lem1 = MATCH_MP ITERATE_IMAGE_NONZERO MONOIDAL_POLY_ADD in\nlet lem2 =\n  ISPECL\n    [parse_term \"poly_diff_iter f\";\n    parse_term \"SUC\";\n    parse_term \"0..(LENGTH (poly_diff f))\"] lem1 in\nlet lem3 = SIMP_RULE [FINITE_NUMSEG] lem2 in\nlet lem4 =\n  ONCE_REWRITE_RULE\n    [ARITH_RULE (parse_term \"~(~(x=y) /\\\\ (SUC x) = (SUC y))\")] lem3 in\nlet lem5 = SIMP_RULE [] lem4 in\nlet lem6 =\n  ISPECL [parse_term \"0\"; parse_term \"n:num\"; parse_term \"1\"]\n    NUMSEG_OFFSET_IMAGE in\nlet lem7 = SIMP_RULE [ARITH_RULE (parse_term \"!m.m+1 = SUC m\")] lem6 in\nlet lem8 = SIMP_RULE [ARITH_RULE (parse_term \"SUC 0 = 1\")] lem7 in\nlet lem9 = ONCE_REWRITE_RULE [ETA_CONV (parse_term \"(\\\\i. SUC i)\")] lem8 in\nlet lem10 = ONCE_REWRITE_RULE [GSYM lem9] lem5 in\nlet lem11 =\n  ONCE_REWRITE_RULE\n    [GSYM (ETA_CONV (parse_term \"(\\\\i. poly_diff_iter f i)\"))] lem10 in\nlet lem12 = SIMP_RULE [o_DEF] lem11 in\nlet lemma0 =\n  PROVE\n    ((parse_term\n        \"! h t.SUC (LENGTH (poly_diff (CONS h t))) = LENGTH (CONS h t)\"),\n      (SIMP_TAC [LENGTH_POLY_DIFF; LENGTH; PRE])) in\nSIMP_TAC [lem12; GSYM lemma0]", hyp;
  end;
  forall f.
      iterate (++) (0..LENGTH (poly_diff f))
      (\i. poly_diff_iter f (SUC i)) =
      iterate (++) (1..LENGTH f) (\i. poly_diff_iter f i) [sufficient3] by LIST_INDUCT_TAC, base, step;
  forall f.
      iterate (++) (0..LENGTH (poly_diff f))
      (\i. poly_diff_iter (poly_diff f) i) =
      iterate (++) (1..LENGTH f) (\i. poly_diff_iter f i) [sufficient2] by ONCE_REWRITE_TAC [Pm_lemma1.PDI_POLYDIFF_SUC_LEMMA], sufficient3;
  forall f.
      SODN (poly_diff f) (LENGTH (poly_diff f)) =
      iterate (++) (1..LENGTH f) (\i. poly_diff_iter f i) [sufficient] by ONCE_REWRITE_TAC [Pm_lemma1.SODN], sufficient2;
qed by ONCE_REWRITE_TAC [Pm_lemma1.SOD], sufficient;
|miz}))
)
let ZERO_ITERATE_POLYADD_LEMMA = PROVE(
    `!n f .iterate (++) (0 INSERT (1..n)) f
           = (f 0) ++ iterate (++) (1..n) f`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:180:4:Pm_lemma1.ZERO_ITERATE_POLYADD_LEMMA:0", {miz|forall n f.
    iterate (++) (0 INSERT (1..n)) f = f 0 ++ iterate (++) (1..n) f by exec_tactic "let lem0 =\n  PROVE\n    ((parse_term \"!n. ~(0 IN (1..n))\"),\n      (then_ (then_ STRIP_TAC (ONCE_REWRITE_TAC [IN_NUMSEG])) ARITH_TAC)) in\nlet lem1 = ISPEC (parse_term \"poly_add\") ITERATE_CLAUSES_GEN in\nlet lem2 = SIMP_RULE [MONOIDAL_POLY_ADD] lem1 in\nlet lem3 = CONJUNCT2 lem2 in\nlet lem4 =\n  ISPECL\n    [parse_term \"f:(num -> (real)list)\"; parse_term \"0\"; parse_term \"1..n\"]\n    lem3 in\nlet lem5 =\n  ISPECL\n    [parse_term \"poly_add\";\n    parse_term \"f:(num -> (real)list)\";\n    parse_term \"1..n\"] FINITE_SUPPORT in\nlet lem6 = SIMP_RULE [FINITE_NUMSEG] lem5 in\nlet lem7 = MP lem4 lem6 in\nlet lem9 = SIMP_RULE [lem0] lem7 in ACCEPT_TAC (GEN_ALL lem9)";
|miz}))
)
let SOD_SOD_POLYDIFF = PROVE(
    `!f .(SOD f) = f ++ (SOD (poly_diff f))`,
    (Miz3_inline.tactic ~facts:["Pm_lemma1.PDI_DEF",PDI_DEF; "Pm_lemma1.SOD",SOD; "Pm_lemma1.SODN",SODN; "Pm_lemma1.SOD_POLY_DIFF_ITERATE",SOD_POLY_DIFF_ITERATE; "Pm_lemma1.ZERO_INSERT_NUMSEG",ZERO_INSERT_NUMSEG; "Pm_lemma1.ZERO_ITERATE_POLYADD_LEMMA",ZERO_ITERATE_POLYADD_LEMMA] ("@binding:100/e_is_transcendental.ml:196:4:Pm_lemma1.SOD_SOD_POLYDIFF:0", {miz|forall f. SOD f = f ++ SOD (poly_diff f)
proof
  forall f.
      (\i. poly_diff_iter f i) 0 ++
      iterate (++) (1..LENGTH f) (\i. poly_diff_iter f i) =
      f ++ iterate (++) (1..LENGTH f) (\i. poly_diff_iter f i) [sufficient5] by (BETA_TAC THEN SIMP_TAC [Pm_lemma1.PDI_DEF]);
  forall f.
      iterate (++) (0 INSERT (1..LENGTH f)) (\i. poly_diff_iter f i) =
      f ++ iterate (++) (1..LENGTH f) (\i. poly_diff_iter f i) [sufficient4] by ONCE_REWRITE_TAC [Pm_lemma1.ZERO_ITERATE_POLYADD_LEMMA], sufficient5;
  forall f.
      iterate (++) (0..LENGTH f) (\i. poly_diff_iter f i) =
      f ++ iterate (++) (1..LENGTH f) (\i. poly_diff_iter f i) [sufficient3] by ONCE_REWRITE_TAC [Pm_lemma1.ZERO_INSERT_NUMSEG], sufficient4;
  forall f.
      SODN f (LENGTH f) =
      f ++ iterate (++) (1..LENGTH f) (\i. poly_diff_iter f i) [sufficient2] by ONCE_REWRITE_TAC [Pm_lemma1.SODN], sufficient3;
  forall f.
      SOD f = f ++ iterate (++) (1..LENGTH f) (\i. poly_diff_iter f i) [sufficient] by ONCE_REWRITE_TAC [Pm_lemma1.SOD], sufficient2;
qed by ONCE_REWRITE_TAC [Pm_lemma1.SOD_POLY_DIFF_ITERATE], sufficient;
|miz}))
)
let SUC_INSERT_NUMSEG = PROVE(
    `!n. (0..(SUC n)) = (SUC n) INSERT (0..n)`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:204:4:Pm_lemma1.SUC_INSERT_NUMSEG:0", {miz|forall n. 0..SUC n = SUC n INSERT (0..n) by exec_tactic "let lem01 =\n  SIMP_RULE [ARITH_RULE (parse_term \"0 <= SUC n\")]\n    (SPECL [parse_term \"0\"; parse_term \"n:num\"] NUMSEG_REC) in\nACCEPT_TAC (GEN_ALL lem01)";
|miz}))
)
let SUC_NOT_IN_NUMSEG = PROVE(
    `!m n. ~((SUC n) IN (m..n))`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:210:4:Pm_lemma1.SUC_NOT_IN_NUMSEG:0", {miz|forall m n. ~(SUC n IN m..n)
proof
  let m be num;
qed by (ONCE_REWRITE_TAC [IN_NUMSEG] THEN ARITH_TAC);
|miz}))
)
let SUC_ITERATE_PDI_POLYDIFF_LEMMA = PROVE(
    `iterate (++) ((SUC n) INSERT (0..n)) (\i.poly_diff_iter (poly_diff p) i) =
     (poly_diff_iter (poly_diff p) (SUC n)) ++
     iterate (++) (0..n) (\i.poly_diff_iter (poly_diff p) i)`,
    (Miz3_inline.tactic ~facts:["Pm_lemma1.SUC_NOT_IN_NUMSEG",SUC_NOT_IN_NUMSEG] ("@binding:100/e_is_transcendental.ml:214:4:Pm_lemma1.SUC_ITERATE_PDI_POLYDIFF_LEMMA:0", {miz|parameter n be num;
parameter p be (real)list;
iterate (++) (SUC n INSERT (0..n)) (\i. poly_diff_iter (poly_diff p) i) =
poly_diff_iter (poly_diff p) (SUC n) ++
iterate (++) (0..n) (\i. poly_diff_iter (poly_diff p) i) by exec_tactic "let lem1 = ISPEC (parse_term \"poly_add\") ITERATE_CLAUSES_GEN in\nlet lem2 = SIMP_RULE [MONOIDAL_POLY_ADD] lem1 in\nlet lem3 = CONJUNCT2 lem2 in\nlet lem4 =\n  ISPECL\n    [parse_term \"(\\\\i.poly_diff_iter (poly_diff p) i)\";\n    parse_term \"SUC n\";\n    parse_term \"0..n\"] lem3 in\nlet lem5 =\n  ISPECL\n    [parse_term \"poly_add\";\n    parse_term \"\\\\i.poly_diff_iter (poly_diff p) i\";\n    parse_term \"0..n\"] FINITE_SUPPORT in\nlet lem6 = SIMP_RULE [FINITE_NUMSEG] lem5 in\nlet lem7 = MP lem4 lem6 in\nlet lem9 = SIMP_RULE [SPEC (parse_term \"0\") Pm_lemma1.SUC_NOT_IN_NUMSEG] lem7 in\nACCEPT_TAC lem9";
|miz}))
)
let SODN_POLY_DIFF_COMM = PROVE(
    `!n p.(SODN (poly_diff p) n) = poly_diff (SODN p n)`,
    (Miz3_inline.tactic ~facts:["Pm_lemma1.PDI_DEF",PDI_DEF; "Pm_lemma1.PDI_POLY_DIFF_COMM",PDI_POLY_DIFF_COMM; "Pm_lemma1.SODN",SODN; "Pm_lemma1.SUC_INSERT_NUMSEG",SUC_INSERT_NUMSEG; "Pm_lemma1.SUC_ITERATE_PDI_POLYDIFF_LEMMA",SUC_ITERATE_PDI_POLYDIFF_LEMMA; "Pm_lemma1.SUC_NOT_IN_NUMSEG",SUC_NOT_IN_NUMSEG] ("@binding:100/e_is_transcendental.ml:228:4:Pm_lemma1.SODN_POLY_DIFF_COMM:0", {miz|forall n p. SODN (poly_diff p) n = poly_diff (SODN p n)
proof
  forall p. SODN (poly_diff p) 0 = poly_diff (SODN p 0) [base]
  proof
    forall p.
        (\i. poly_diff_iter (poly_diff p) i) 0 =
        poly_diff ((\i. poly_diff_iter p i) 0) [sufficient3] by (BETA_TAC THEN SIMP_TAC [Pm_lemma1.PDI_POLY_DIFF_COMM]);
    forall p.
        iterate (++) {0} (\i. poly_diff_iter (poly_diff p) i) =
        poly_diff (iterate (++) {0} (\i. poly_diff_iter p i)) [sufficient2] by exec_tactic "let lem = MP (ISPEC (parse_term \"poly_add\") ITERATE_SING) MONOIDAL_POLY_ADD in\nONCE_REWRITE_TAC [lem]", sufficient3;
    forall p.
        iterate (++) (0..0) (\i. poly_diff_iter (poly_diff p) i) =
        poly_diff (iterate (++) (0..0) (\i. poly_diff_iter p i)) [sufficient] by SIMP_TAC [NUMSEG_SING; ITERATE_SING], sufficient2;
  qed by ONCE_REWRITE_TAC [Pm_lemma1.SODN], sufficient;
  now [step]
    let n be num;
    assume forall p. SODN (poly_diff p) n = poly_diff (SODN p n) [hyp];
    thus forall p. SODN (poly_diff p) (SUC n) = poly_diff (SODN p (SUC n))
    proof
      forall p.
          poly_diff (poly_diff (poly_diff_iter p n) ++ SODN p n) =
          poly_diff (SODN p (SUC n)) [sufficient10]
      proof
        let p be (real)list;
        poly_diff (poly_diff_iter p n) ++ SODN p n =
        poly_diff_iter p (SUC n) ++ SODN p n [sufficient12] by SIMP_TAC [Pm_lemma1.PDI_DEF];
        poly_diff (poly_diff_iter p n) ++ SODN p n = SODN p (SUC n) [sufficient11] by exec_tactic "let lem1 = ISPEC (parse_term \"poly_add\") ITERATE_CLAUSES_GEN in\nlet lem2 = SIMP_RULE [MONOIDAL_POLY_ADD] lem1 in\nlet lem3 = CONJUNCT2 lem2 in\nlet lema00 =\n  ISPECL\n    [parse_term \"(\\\\i.poly_diff_iter (p) i)\";\n    parse_term \"SUC n\";\n    parse_term \"0..n\"] lem3 in\nlet lema0 = SIMP_RULE [GSYM Pm_lemma1.SUC_INSERT_NUMSEG] lema00 in\nlet lem15 =\n  ISPECL\n    [parse_term \"poly_add\";\n    parse_term \"\\\\i.poly_diff_iter (p) i\";\n    parse_term \"0..n\"] FINITE_SUPPORT in\nlet lem16 = SIMP_RULE [FINITE_NUMSEG] lem15 in\nlet lema1 = MP lema0 lem16 in\nlet lema2 =\n  SIMP_RULE [SPEC (parse_term \"0\") Pm_lemma1.SUC_NOT_IN_NUMSEG] lema1 in\nlet lema3 = ONCE_REWRITE_RULE [GSYM Pm_lemma1.SODN] lema2 in\nONCE_REWRITE_TAC [lema3]", hyp, sufficient12;
      qed by AP_TERM_TAC, sufficient11;
      forall p.
          poly_diff (poly_diff (poly_diff_iter p n)) ++ poly_diff (SODN p n) =
          poly_diff (SODN p (SUC n)) [sufficient9] by ONCE_REWRITE_TAC [GSYM POLYDIFF_ADD], sufficient10;
      forall p.
          poly_diff (poly_diff_iter (poly_diff p) n) ++ poly_diff (SODN p n) =
          poly_diff (SODN p (SUC n)) [sufficient8] by ONCE_REWRITE_TAC [Pm_lemma1.PDI_POLY_DIFF_COMM], sufficient9;
      forall p.
          poly_diff_iter (poly_diff p) (SUC n) ++ poly_diff (SODN p n) =
          poly_diff (SODN p (SUC n)) [sufficient7] by ONCE_REWRITE_TAC [Pm_lemma1.PDI_DEF], sufficient8;
      forall p.
          poly_diff_iter (poly_diff p) (SUC n) ++ SODN (poly_diff p) n =
          poly_diff (SODN p (SUC n)) [sufficient6] by ASM_SIMP_TAC [], hyp, sufficient7;
      forall p.
          poly_diff_iter (poly_diff p) (SUC n) ++
          iterate (++) (0..n) (\i. poly_diff_iter (poly_diff p) i) =
          poly_diff (iterate (++) (0..SUC n) (\i. poly_diff_iter p i)) [sufficient5] by ONCE_REWRITE_TAC [GSYM Pm_lemma1.SODN], sufficient6;
      forall p.
          iterate (++) (0..SUC n) (\i. poly_diff_iter (poly_diff p) i) =
          poly_diff (iterate (++) (0..SUC n) (\i. poly_diff_iter p i)) [sufficient4] by exec_tactic "let lem10 =\n  SIMP_RULE [GSYM Pm_lemma1.SUC_INSERT_NUMSEG]\n    Pm_lemma1.SUC_ITERATE_PDI_POLYDIFF_LEMMA in\nONCE_REWRITE_TAC [lem10]", hyp, sufficient5;
    qed by ONCE_REWRITE_TAC [Pm_lemma1.SODN], sufficient4;
  end;
qed by INDUCT_TAC, base, step;
|miz}))
)
let SUC_ITERATE_POLYADD_LEMMA = PROVE(
    `!n f .iterate (++) ((SUC n) INSERT (0..n)) f
           = (f (SUC n)) ++ iterate (++) (0..n) f`,
    (Miz3_inline.tactic ~facts:["Pm_lemma1.SUC_NOT_IN_NUMSEG",SUC_NOT_IN_NUMSEG] ("@binding:100/e_is_transcendental.ml:258:4:Pm_lemma1.SUC_ITERATE_POLYADD_LEMMA:0", {miz|forall n f.
    iterate (++) (SUC n INSERT (0..n)) f =
    f (SUC n) ++ iterate (++) (0..n) f by exec_tactic "let lem1 = ISPEC (parse_term \"poly_add\") ITERATE_CLAUSES_GEN in\nlet lem2 = SIMP_RULE [MONOIDAL_POLY_ADD] lem1 in\nlet lem3 = CONJUNCT2 lem2 in\nlet lem4 =\n  ISPECL\n    [parse_term \"f:(num -> (real)list)\";\n    parse_term \"SUC n\";\n    parse_term \"0..n\"] lem3 in\nlet lem5 =\n  ISPECL\n    [parse_term \"poly_add\";\n    parse_term \"f:(num -> (real)list)\";\n    parse_term \"0..n\"] FINITE_SUPPORT in\nlet lem6 = SIMP_RULE [FINITE_NUMSEG] lem5 in\nlet lem7 = MP lem4 lem6 in\nlet lem9 = SIMP_RULE [SPEC (parse_term \"0\") Pm_lemma1.SUC_NOT_IN_NUMSEG] lem7 in\nACCEPT_TAC (GEN_ALL lem9)";
|miz}))
)
let NUMSEG_LENGTH_POLYDIFF_LEMMA = PROVE(
    `!f. (0..(LENGTH f)) = ((LENGTH f) INSERT (0..(LENGTH (poly_diff f))))`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:271:4:Pm_lemma1.NUMSEG_LENGTH_POLYDIFF_LEMMA:0", {miz|forall f. 0..LENGTH f = LENGTH f INSERT (0..LENGTH (poly_diff f))
proof
  0..LENGTH ([] :(real)list) =
  LENGTH ([] :(real)list) INSERT (0..PRE (LENGTH ([] :(real)list))) [base]
  proof
    0..0 = 0 INSERT (0..0) [sufficient2] by SIMP_TAC [NUMSEG_CLAUSES; INSERT_DEF; NOT_IN_EMPTY; IN];
  qed by SIMP_TAC [LENGTH; PRE], sufficient2;
  now [step]
    let h be real;
    let t be (real)list;
    assume 0..LENGTH t = LENGTH t INSERT (0..PRE (LENGTH t)) [hyp];
    thus 0..LENGTH (CONS h t) =
    LENGTH (CONS h t) INSERT (0..PRE (LENGTH (CONS h t)))
    proof
      0..SUC (LENGTH t) = SUC (LENGTH t) INSERT (0..LENGTH t) [sufficient3] by SIMP_TAC [ARITH_RULE `0 <= SUC n`; NUMSEG_REC];
    qed by SIMP_TAC [LENGTH; PRE], hyp, sufficient3;
  end;
  forall f.
      0..(LENGTH :(real)list->num) f =
      (LENGTH :(real)list->num) f INSERT
      (0..PRE ((LENGTH :(real)list->num) f)) [sufficient] by LIST_INDUCT_TAC, base, step;
qed by SIMP_TAC [LENGTH_POLY_DIFF], sufficient;
|miz}))
)
let POLY_DIFF_LENGTH_LT = PROVE(
    `!p. (~(p=[])) ==> (LENGTH (poly_diff p)) < (LENGTH p)`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:280:4:Pm_lemma1.POLY_DIFF_LENGTH_LT:0", {miz|forall p. ~(p = []) ==> LENGTH (poly_diff p) < LENGTH p by SIMP_TAC
  [LENGTH_POLY_DIFF;
  LENGTH_EQ_NIL;
  ARITH_RULE `!n.(~(n=0)) ==> (PRE n) < n`];
|miz}))
);;
let POLY_DIFF_LENGTH_LE_SUC = PROVE(
    `! p n . (LENGTH p <= SUC n)  ==> (LENGTH (poly_diff p) <= n)`,
    (Miz3_inline.tactic ~facts:["Pm_lemma1.POLY_DIFF_LENGTH_LT",POLY_DIFF_LENGTH_LT] ("@binding:100/e_is_transcendental.ml:285:4:Pm_lemma1.POLY_DIFF_LENGTH_LE_SUC:0", {miz|forall p n. LENGTH p <= SUC n ==> LENGTH (poly_diff p) <= n
proof
  let p be (real)list;
  let n be num;
  assume LENGTH p <= SUC n [hyp];
  cases;
  suppose (p = []) [case_hyp];
  qed by (ASM_SIMP_TAC [poly_diff; LENGTH] THEN ARITH_TAC), hyp, case_hyp;
  suppose ~(p = []) [case_hyp2];
  qed by ASM_MESON_TAC [Pm_lemma1.POLY_DIFF_LENGTH_LT; LT_SUC_LE; LTE_TRANS], hyp, case_hyp2;
end;
|miz}))
)
let PDI_LENGTH_AUX = PROVE(
    `! n p. (LENGTH p <= n) ==> poly_diff_iter p n = []`,
    (Miz3_inline.tactic ~facts:["Pm_lemma1.PDI_DEF",PDI_DEF; "Pm_lemma1.PDI_POLY_DIFF_COMM",PDI_POLY_DIFF_COMM; "Pm_lemma1.POLY_DIFF_LENGTH_LE_SUC",POLY_DIFF_LENGTH_LE_SUC] ("@binding:100/e_is_transcendental.ml:292:4:Pm_lemma1.PDI_LENGTH_AUX:0", {miz|(forall n p. LENGTH p <= n ==> poly_diff_iter p n = [])
proof
  (forall p. LENGTH p <= 0 ==> poly_diff_iter p 0 = []) [base] by MESON_TAC
    [Pm_lemma1.PDI_DEF;
    LENGTH_EQ_NIL;
    ARITH_RULE `n <= 0 <=> n = 0`];
  now [step]
    let n be num;
    assume (forall p. LENGTH p <= n ==> poly_diff_iter p n = []) [hyp];
    thus (forall p. LENGTH p <= SUC n ==> poly_diff_iter p (SUC n) = []) by ASM_MESON_TAC
      [Pm_lemma1.PDI_DEF;
      Pm_lemma1.PDI_POLY_DIFF_COMM;
      Pm_lemma1.POLY_DIFF_LENGTH_LE_SUC], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}))
)
let PDI_LENGTH_NIL =  PROVE(
    `! p . poly_diff_iter p (LENGTH p) = []`,
    (Miz3_inline.tactic ~facts:["Pm_lemma1.PDI_LENGTH_AUX",PDI_LENGTH_AUX] ("@binding:100/e_is_transcendental.ml:298:4:Pm_lemma1.PDI_LENGTH_NIL:0", {miz|(forall p. poly_diff_iter p (LENGTH p) = []) by SIMP_TAC [Pm_lemma1.PDI_LENGTH_AUX; LE_REFL];
|miz}))
)
let SOD_POLYDIFF_THEOREM = PROVE(
    `!f .(SOD (poly_diff f)) = (poly_diff (SOD f))`,
    (Miz3_inline.tactic ~facts:["Pm_lemma1.NUMSEG_LENGTH_POLYDIFF_LEMMA",NUMSEG_LENGTH_POLYDIFF_LEMMA; "Pm_lemma1.PDI_LENGTH_NIL",PDI_LENGTH_NIL; "Pm_lemma1.SOD",SOD; "Pm_lemma1.SODN",SODN; "Pm_lemma1.SODN_POLY_DIFF_COMM",SODN_POLY_DIFF_COMM; "Pm_lemma1.SUC_ITERATE_POLYADD_LEMMA",SUC_ITERATE_POLYADD_LEMMA] ("@binding:100/e_is_transcendental.ml:302:4:Pm_lemma1.SOD_POLYDIFF_THEOREM:0", {miz|forall f. SOD (poly_diff f) = poly_diff (SOD f)
proof
  forall f.
      poly_diff
      (iterate (++) (0..LENGTH (poly_diff f)) (\i. poly_diff_iter f i)) =
      poly_diff (iterate (++) (0..LENGTH f) (\i. poly_diff_iter f i)) [sufficient3]
  proof
    let f be (real)list;
    poly_diff
    (iterate (++) (0..LENGTH (poly_diff ([] :(real)list)))
    (\i. poly_diff_iter ([] :(real)list) i)) =
    poly_diff
    (iterate (++)
     (LENGTH ([] :(real)list) INSERT
      (0..LENGTH (poly_diff ([] :(real)list))))
    (\i. poly_diff_iter ([] :(real)list) i)) [base]
    proof
      (if iterate (++) (0..0) (\i. poly_diff_iter [] i) = []
       then []
       else poly_diff_aux 1
            (TL (iterate (++) (0..0) (\i. poly_diff_iter [] i)))) =
      (if iterate (++) (0 INSERT (0..0)) (\i. poly_diff_iter [] i) = []
       then []
       else poly_diff_aux 1
            (TL (iterate (++) (0 INSERT (0..0)) (\i. poly_diff_iter [] i)))) [sufficient7] by exec_tactic "let lemmmag =\n  PROVE\n    ((parse_term \"0 INSERT (0..0) = (0..0)\"),\n      (then_ (SIMP_TAC [NUMSEG_SING])\n         (SIMP_TAC [INSERT_DEF; NOT_IN_EMPTY; IN]))) in\nSIMP_TAC [lemmmag]";
      (if iterate (++) (0..LENGTH ([] :(real)list))
          (\i. poly_diff_iter ([] :(real)list) i) =
          ([] :(real)list)
       then ([] :(real)list)
       else poly_diff_aux 1
            (TL
            (iterate (++) (0..LENGTH ([] :(real)list))
            (\i. poly_diff_iter ([] :(real)list) i)))) =
      (if iterate (++)
          (LENGTH ([] :(real)list) INSERT (0..LENGTH ([] :(real)list)))
          (\i. poly_diff_iter ([] :(real)list) i) =
          ([] :(real)list)
       then ([] :(real)list)
       else poly_diff_aux 1
            (TL
            (iterate (++)
             (LENGTH ([] :(real)list) INSERT (0..LENGTH ([] :(real)list)))
            (\i. poly_diff_iter ([] :(real)list) i)))) [sufficient6] by SIMP_TAC [LENGTH], sufficient7;
    qed by SIMP_TAC [poly_diff], sufficient6;
    now [step]
      let h be real;
      let t be (real)list;
      assume poly_diff
      (iterate (++) (0..LENGTH (poly_diff t)) (\i. poly_diff_iter t i)) =
      poly_diff
      (iterate (++) (LENGTH t INSERT (0..LENGTH (poly_diff t)))
      (\i. poly_diff_iter t i)) [hyp];
      thus poly_diff
      (iterate (++) (0..LENGTH (poly_diff (CONS h t)))
      (\i. poly_diff_iter (CONS h t) i)) =
      poly_diff
      (iterate (++)
       (LENGTH (CONS h t) INSERT (0..LENGTH (poly_diff (CONS h t))))
      (\i. poly_diff_iter (CONS h t) i))
      proof
        poly_diff (SODN (CONS h t) (LENGTH t)) =
        poly_diff
        (poly_diff_iter (CONS h t) (LENGTH (CONS h t)) ++
         SODN (CONS h t) (LENGTH t)) [sufficient13] by (ONCE_REWRITE_TAC [Pm_lemma1.PDI_LENGTH_NIL] THEN SIMP_TAC [POLY_ADD_CLAUSES]), hyp;
        poly_diff (SODN (CONS h t) (LENGTH t)) =
        poly_diff
        (poly_diff_iter (CONS h t) (SUC (LENGTH t)) ++
         SODN (CONS h t) (LENGTH t)) [sufficient12] by exec_tactic "let SUC_LENGTH_CONS =\n  PROVE\n    ((parse_term \"SUC (LENGTH (t:(real)list)) = (LENGTH (CONS h t))\"),\n      (SIMP_TAC [LENGTH])) in\nONCE_REWRITE_TAC [SUC_LENGTH_CONS]", hyp, sufficient13;
        poly_diff
        (iterate (++) (0..LENGTH t) (\i. poly_diff_iter (CONS h t) i)) =
        poly_diff
        (poly_diff_iter (CONS h t) (SUC (LENGTH t)) ++
         iterate (++) (0..LENGTH t) (\i. poly_diff_iter (CONS h t) i)) [sufficient11] by SIMP_TAC [GSYM Pm_lemma1.SODN], hyp, sufficient12;
        poly_diff
        (iterate (++) (0..LENGTH t) (\i. poly_diff_iter (CONS h t) i)) =
        poly_diff
        ((\i. poly_diff_iter (CONS h t) i) (SUC (LENGTH t)) ++
         iterate (++) (0..LENGTH t) (\i. poly_diff_iter (CONS h t) i)) [sufficient10] by SIMP_TAC [LENGTH; PRE], hyp, sufficient11;
        poly_diff
        (iterate (++) (0..LENGTH t) (\i. poly_diff_iter (CONS h t) i)) =
        poly_diff
        (iterate (++) (SUC (LENGTH t) INSERT (0..LENGTH t))
        (\i. poly_diff_iter (CONS h t) i)) [sufficient9] by CONV_TAC
          (RAND_CONV (ONCE_REWRITE_CONV [Pm_lemma1.SUC_ITERATE_POLYADD_LEMMA])), hyp, sufficient10;
        poly_diff
        (iterate (++) (0..PRE (LENGTH (CONS h t)))
        (\i. poly_diff_iter (CONS h t) i)) =
        poly_diff
        (iterate (++) (LENGTH (CONS h t) INSERT (0..PRE (LENGTH (CONS h t))))
        (\i. poly_diff_iter (CONS h t) i)) [sufficient8] by SIMP_TAC [LENGTH; PRE], hyp, sufficient9;
      qed by SIMP_TAC [LENGTH_POLY_DIFF], hyp, sufficient8;
    end;
    forall f.
        poly_diff
        (iterate (++) (0..LENGTH (poly_diff f)) (\i. poly_diff_iter f i)) =
        poly_diff
        (iterate (++) (LENGTH f INSERT (0..LENGTH (poly_diff f)))
        (\i. poly_diff_iter f i)) [sufficient5] by LIST_INDUCT_TAC, base, step;
    poly_diff
    (iterate (++) (0..LENGTH (poly_diff f)) (\i. poly_diff_iter f i)) =
    poly_diff
    (iterate (++) (LENGTH f INSERT (0..LENGTH (poly_diff f)))
    (\i. poly_diff_iter f i)) [sufficient4] by SPEC_TAC (`f:(real)list`, `f:(real)list`), sufficient5;
  qed by CONV_TAC
    (RAND_CONV (ONCE_REWRITE_CONV [Pm_lemma1.NUMSEG_LENGTH_POLYDIFF_LEMMA])), sufficient4;
  forall f.
      poly_diff (SODN f (LENGTH (poly_diff f))) =
      poly_diff (SODN f (LENGTH f)) [sufficient2] by ONCE_REWRITE_TAC [Pm_lemma1.SODN], sufficient3;
  forall f.
      SODN (poly_diff f) (LENGTH (poly_diff f)) =
      poly_diff (SODN f (LENGTH f)) [sufficient] by ONCE_REWRITE_TAC [Pm_lemma1.SODN_POLY_DIFF_COMM], sufficient2;
qed by ONCE_REWRITE_TAC [Pm_lemma1.SOD], sufficient;
|miz}))
)
let SOD_SOD_DIFF_LEMMA = PROVE(
    `!f x.(poly (SOD f) x) - (poly (poly_diff (SOD f)) x) = poly f x`,
    (Miz3_inline.tactic ~facts:["Pm_lemma1.POLY_SUB",POLY_SUB; "Pm_lemma1.SOD_POLYDIFF_THEOREM",SOD_POLYDIFF_THEOREM; "Pm_lemma1.SOD_SOD_POLYDIFF",SOD_SOD_POLYDIFF] ("@binding:100/e_is_transcendental.ml:334:4:Pm_lemma1.SOD_SOD_DIFF_LEMMA:0", {miz|forall f x. poly (SOD f) x - poly (poly_diff (SOD f)) x = poly f x by MESON_TAC
  [Pm_lemma1.SOD_SOD_POLYDIFF;
  POLY_ADD;
  Pm_lemma1.POLY_SUB;
  Pm_lemma1.SOD_POLYDIFF_THEOREM;
  REAL_ARITH `((x:real) + y) -y = x`];
|miz}))
)

let PLANETMATH_EQN_1_1_2 = PROVE(
    `!f x.
        ((exp (--x)) * ((poly (poly_diff (SOD f)) x) - (poly (SOD f) x)))
        = (-- (exp (--x))) * (poly f x)`,
    (Miz3_inline.tactic ~facts:["Pm_lemma1.SOD_SOD_DIFF_LEMMA",SOD_SOD_DIFF_LEMMA] ("@binding:100/e_is_transcendental.ml:340:4:Pm_lemma1.PLANETMATH_EQN_1_1_2:0", {miz|forall f x.
    exp (--x) * (poly (poly_diff (SOD f)) x - poly (SOD f) x) =
    --exp (--x) * poly f x
proof
  let f be (real)list;
  let x be real;
  exp (--x) * --(poly (SOD f) x - poly (poly_diff (SOD f)) x) =
  --exp (--x) * poly f x [sufficient] by (ONCE_REWRITE_TAC [Pm_lemma1.SOD_SOD_DIFF_LEMMA] THEN REAL_ARITH_TAC);
qed by exec_tactic "let lem17 =\n  PROVE ((parse_term \"!x y.(x - y) = (-- (y - x))\"), REAL_ARITH_TAC) in\nONCE_REWRITE_TAC [lem17]", sufficient;
|miz}))
)

let PLANETMATH_EQN_1_1_3 = PROVE(
    `! x f.((Phi f) diffl (-- (exp (--x)) * (poly f x)))(x)`,
    (Miz3_inline.tactic ~facts:["Pm_lemma1.PLANETMATH_EQN_1_1_1",PLANETMATH_EQN_1_1_1; "Pm_lemma1.PLANETMATH_EQN_1_1_2",PLANETMATH_EQN_1_1_2] ("@binding:100/e_is_transcendental.ml:350:4:Pm_lemma1.PLANETMATH_EQN_1_1_3:0", {miz|forall x f. (Phi f diffl --exp (--x) * poly f x) x by (ONCE_REWRITE_TAC [GSYM Pm_lemma1.PLANETMATH_EQN_1_1_2] THEN ACCEPT_TAC Pm_lemma1.PLANETMATH_EQN_1_1_1);
|miz}))
)
let PHI_CONTL =
   (Miz3_inline.theorem ~facts:["Pm_lemma1.PLANETMATH_EQN_1_1_3",PLANETMATH_EQN_1_1_3] "@binding:100/e_is_transcendental.ml:354:4:Pm_lemma1.PHI_CONTL:0" {miz|!(f:(real)list) (x:real).
    (Phi:(real)list->real->real) (f:(real)list) contl (x:real) [1] by exec_tactic "ACCEPT_TAC (let lem0 =\n  SPECL\n    [parse_term \"Phi f\";\n    parse_term \"-- (exp (--x)) * (poly f x)\";\n    parse_term \"x:real\"] DIFF_CONT in\nGEN_ALL (MP lem0 (SPEC_ALL Pm_lemma1.PLANETMATH_EQN_1_1_3)))";
|miz})

let PHI_DIFFERENTIABLE = PROVE(
    `!f x.(Phi f) differentiable x`,
    (Miz3_inline.tactic ~facts:["Pm_lemma1.PLANETMATH_EQN_1_1_1",PLANETMATH_EQN_1_1_1] ("@binding:100/e_is_transcendental.ml:358:4:Pm_lemma1.PHI_DIFFERENTIABLE:0", {miz|forall f x. Phi f differentiable x
proof
  forall f x. exists l. (Phi f diffl l) x [sufficient]
  proof
    let f be (real)list;
    let x be real;
    take exp (--x) * (poly (poly_diff (SOD f)) x - poly (SOD f) x);
  qed by SIMP_TAC [Pm_lemma1.PLANETMATH_EQN_1_1_1];
qed by SIMP_TAC [differentiable], sufficient;
|miz}))
)
let PLANETMATH_EQN_1_2 =
   (* this one's a bit nasty *)
   (Miz3_inline.undisch_theorem ~facts:["Pm_lemma1.PHI_CONTL",PHI_CONTL; "Pm_lemma1.PHI_DIFFERENTIABLE",PHI_DIFFERENTIABLE; "Pm_lemma1.PLANETMATH_EQN_1_1_3",PLANETMATH_EQN_1_1_3] "@binding:100/e_is_transcendental.ml:364:4:Pm_lemma1.PLANETMATH_EQN_1_2:0" {miz|parameter x be real;
parameter f be (real)list;
(real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
==> (?(z:real).
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (z:real) /\
         (real_lt:real->real->bool) (z:real) (x:real) /\
         (real_sub:real->real->real)
         ((Phi:(real)list->real->real) (f:(real)list) (x:real))
         ((Phi:(real)list->real->real) (f:(real)list)
         ((real_of_num:num->real)0)) =
         (real_mul:real->real->real) (x:real)
         ((real_mul:real->real->real)
          ((real_neg:real->real)
          ((exp:real->real) ((real_neg:real->real) (z:real))))
         ((poly:(real)list->real->real) (f:(real)list) (z:real)))) [1] by exec_tactic "ACCEPT_TAC (DISCH_ALL\n  (let FO_LEMMA2 =\n     GEN_ALL\n       (PROVE\n          ((parse_term\n              \"((! l z. (C (l:real) (z:real)) ==> l = (l' z))) ==> ((? (l:real) (z:real) .(A z) /\\\\ (B  z) /\\\\ (C l z) /\\\\ (D l) ) ==> (? (z:real).((A z) /\\\\ (B z) /\\\\ (D (l' z)))))\"),\n            (let lem0 =\n               PROVE\n                 ((parse_term\n                     \"(! (l:real) z.(C l (z:real)) ==> l = (l' z)) ==> ((C l z) = ((C l z) /\\\\ l = (l' z)))\"),\n                   (MESON_TAC [])) in\n             let lem1 = UNDISCH lem0 in\n             then_ (then_ STRIP_TAC (ONCE_REWRITE_TAC [lem1])) (MESON_TAC [])))) in\n   let PROP_LEMMA =\n     TAUT\n       (parse_term\n          \"! a b c d.((a /\\\\ b /\\\\ c) ==> d) = (b ==> c ==> a ==> d)\") in\n   let MVT_SPEC =\n     SPECL [parse_term \"Phi f\"; parse_term \"&0\"; parse_term \"x:real\"] MVT in\n   let MVT_SPEC2 = ONCE_REWRITE_RULE [PROP_LEMMA] MVT_SPEC in\n   let MVT_SPEC3 = UNDISCH MVT_SPEC2 in\n   let MVT_SPEC4 = UNDISCH MVT_SPEC3 in\n   let MVT_SPEC5 = UNDISCH MVT_SPEC4 in\n   let lem0 = PROVE ((parse_term \"! x. x - &0 = x\"), REAL_ARITH_TAC) in\n   let MVT_SPEC6 = ONCE_REWRITE_RULE [lem0] MVT_SPEC5 in\n   let DIFF_UNIQ_SPEC1 = SPEC (parse_term \"Phi f\") DIFF_UNIQ in\n   let DIFF_UNIQ_SPEC2 = SPEC (parse_term \"l:real\") DIFF_UNIQ_SPEC1 in\n   let DIFF_UNIQ_SPEC3 =\n     SPEC (parse_term \" (-- (exp (--x)) * (poly f x)) \") DIFF_UNIQ_SPEC2 in\n   let DIFF_UNIQ_SPEC4 = SPEC (parse_term \"x:real\") DIFF_UNIQ_SPEC3 in\n   let lem8 = SIMP_RULE [Pm_lemma1.PLANETMATH_EQN_1_1_3] DIFF_UNIQ_SPEC4 in\n   let lem9 = GENL [parse_term \"l:real\"; parse_term \"x:real\"] lem8 in\n   let lem10 =\n     SPECL\n       [parse_term \"\\\\l x.((Phi f diffl l) x)\";\n       parse_term \"\\\\z.(&0)<z\";\n       parse_term \"\\\\z.z < (x:real)\";\n       parse_term \"\\\\l. (Phi f x) - (Phi f (&0)) = x * l\"] FO_LEMMA2 in\n   let lem12 = SPEC (parse_term \"\\\\x.(--(exp (--x))) * (poly f x)\") lem10 in\n   let lem13 = BETA_RULE lem12 in\n   let lem14 = MP lem13 lem9 in\n   let lem15 = MP lem14 MVT_SPEC6 in\n   let lem70 =\n     SPECL [parse_term \"f:(real)list\"; parse_term \"x':real\"]\n       Pm_lemma1.PHI_DIFFERENTIABLE in\n   let lem71 = ADD_ASSUM (parse_term \"(&0) < x' /\\\\ x' < x\") lem70 in\n   let lem72 = GEN (parse_term \"x':real\") (DISCH_ALL lem71) in\n   let lem73 = MP (DISCH (concl lem72) lem15) lem72 in\n   let lem80 =\n     SPECL [parse_term \"f:(real)list\"; parse_term \"x':real\"]\n       Pm_lemma1.PHI_CONTL in\n   let lem81 = ADD_ASSUM (parse_term \"(&0) <= x' /\\\\ x' <= x\") lem80 in\n   let lem82 = GEN (parse_term \"x':real\") (DISCH_ALL lem81) in\n   let lem83 = MP (DISCH (concl lem82) lem73) lem82 in lem83))";
|miz})

let xi_DEF  = new_specification ["xi"]
    (let FO_LEM = PROVE(
         `  (! x f.(P x) ==> ? z. (Q z x f))
          = (! (x:real) (f:(real)list). ? (z:real). (P x) ==> (Q z x f))`,
         MESON_TAC []) in
    ((CONV_RULE SKOLEM_CONV)
      (ONCE_REWRITE_RULE [FO_LEM]
        (GEN_ALL (DISCH_ALL PLANETMATH_EQN_1_2)))))

let PLANETMATH_LEMMA_1 = PROVE(
    `!x f.  &0 < x
            ==> poly (SOD f) (&0) * exp x =
                poly (SOD f) x + x * exp (x - xi x f) * poly f (xi x f)`,
    (Miz3_inline.tactic ~facts:["Pm_lemma1.PHI",PHI; "Pm_lemma1.xi_DEF",xi_DEF] ("@binding:100/e_is_transcendental.ml:410:4:Pm_lemma1.PLANETMATH_LEMMA_1:0", {miz|forall x f.
    &0 < x
    ==> poly (SOD f) (&0) * exp x =
        poly (SOD f) x + x * exp (x - xi x f) * poly f (xi x f) by exec_tactic "let lemA = CONJUNCT2 (CONJUNCT2 (UNDISCH (SPEC_ALL Pm_lemma1.xi_DEF))) in\nlet lemB = ONCE_REWRITE_RULE [Pm_lemma1.PHI] lemA in\nlet lemC =\n  ONCE_REWRITE_RULE\n    [REAL_ARITH (parse_term \"((A:real) - B = C) = (B = A - C)\")] lemB in\nlet lemD = SIMP_RULE [REAL_NEG_0; REAL_EXP_0; REAL_MUL_LID] lemC in\nlet lem01 =\n  ASSUME (parse_term \"A = ((exp (-- x))*B - (C *( -- (exp (-- y))) * D))\") in\nlet lem02 = DISJ2 (parse_term \"exp x = &0\") lem01 in\nlet lem03 =\n  REWRITE_RULE [GSYM (SPEC (parse_term \"exp x\") REAL_EQ_MUL_LCANCEL)] lem02 in\nlet lem04 = SIMP_RULE [REAL_EXP_NEG_MUL; REAL_EXP_ADD_MUL] lem03 in\nlet lem05 = SIMP_RULE [REAL_SUB_LDISTRIB] lem04 in\nlet lem07 = SIMP_RULE [REAL_MUL_ASSOC; REAL_EXP_NEG_MUL; REAL_MUL_LID] lem05 in\nlet fact00 =\n  REAL_ARITH\n    (parse_term\n       \"(B:real) - ((expx * C) * (--expy))  * D = B + C * (expx * expy) * D\") in\nlet lem08 = ONCE_REWRITE_RULE [fact00] lem07 in\nlet lem09 = SIMP_RULE [GSYM REAL_EXP_ADD] lem08 in\nlet lem10 =\n  SIMP_RULE [PROVE ((parse_term \"(x:real) + -- y =  x - y\"), REAL_ARITH_TAC)]\n    lem09 in\nlet lem11 = GEN_ALL (DISCH_ALL lem10) in\nlet lem12 =\n  SPECL\n    [parse_term \"poly (SOD f) (&0)\";\n    parse_term \"poly (SOD f) x\";\n    parse_term \"x:real\";\n    parse_term \"x:real\";\n    parse_term \"xi x f\";\n    parse_term \"poly f (xi x f)\"] lem11 in\nlet lem13 = MP lem12 lemD in\nlet lem14 =\n  SPECL [parse_term \"exp x\"; parse_term \"poly (SOD f) (&0)\"] REAL_MUL_SYM in\nACCEPT_TAC (GEN_ALL (DISCH_ALL (ONCE_REWRITE_RULE [lem14] lem13)))";
|miz}))
)

end;;

module Pm_lemma2 = struct

let POLY_MCLAURIN =  PROVE(
    `! p x. poly p x =
            psum (0, LENGTH p) (\m.poly (poly_diff_iter p m) (&0) / &(FACT m) * x pow m)`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:444:4:Pm_lemma2.POLY_MCLAURIN:0", {miz|forall p x.
    poly p x =
    sum (0,LENGTH p)
    (\m. poly (poly_diff_iter p m) (&0) / &(FACT m) * x pow m) by exec_tactic "let lem002 =\n  SPECL [parse_term \"poly p\"; parse_term \"\\\\n.poly (poly_diff_iter p n)\"]\n    MCLAURIN_ALL_LE in\nlet lem003 = SIMP_RULE [Pm_lemma1.PDI_DEF; POLY_DIFF] lem002 in\nlet lem004 = REWRITE_RULE [ETA_CONV (parse_term \"(\\\\x.poly l x)\")] POLY_DIFF in\nlet lem005 =\n  MATCH_MP lem003\n    (GEN (parse_term \"m:num\")\n       (SPECL [parse_term \"poly_diff_iter p m\"] lem004)) in\nlet lem007 =\n  SPECL [parse_term \"x:real\"; parse_term \"LENGTH (p:(real)list)\"] lem005 in\nlet lem008 = ONCE_REWRITE_RULE [Pm_lemma1.PDI_LENGTH_NIL] lem007 in\nlet lem009 = ONCE_REWRITE_RULE [poly] lem008 in\nlet lem010 = SIMP_RULE [REAL_ARITH (parse_term \"!x. ((&0)/x) = &0\")] lem009 in\nlet lem011 = SIMP_RULE [REAL_MUL_LZERO; REAL_ADD_RID] lem010 in\nlet lem012 = PROVE ((parse_term \"(? t . (A t) /\\\\ B) ==> B\"), (MESON_TAC [])) in\nACCEPT_TAC (GEN_ALL (MATCH_MP lem012 lem011))";
|miz}))
)
let DIFF_ADD_CONST_COMMUTE = PROVE(
    `!f a l x . (f diffl l) (x + a) ==> ((\x. f (x + a)) diffl l) x`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:459:4:Pm_lemma2.DIFF_ADD_CONST_COMMUTE:0", {miz|forall f a l x. (f diffl l) (x + a) ==> ((\x. f (x + a)) diffl l) x by exec_tactic "let lem01 =\n  CONJ (SPEC_ALL DIFF_X)\n    (SPECL [parse_term \"a:real\"; parse_term \"x:real\"] DIFF_CONST) in\nlet lem02 = BETA_RULE (MATCH_MP DIFF_ADD lem01) in\nlet lem03 = ONCE_REWRITE_RULE [REAL_ARITH (parse_term \"&1 + &0 = &1\")] lem02 in\nlet lem04 =\n  SPECL\n    [parse_term \"f:real->real\";\n    parse_term \"\\\\(x:real).((x + a)):real\";\n    parse_term \"l:real\";\n    parse_term \"&1\"] DIFF_CHAIN in\nlet MUL_ONE = REAL_ARITH (parse_term \"! x.(&1) * x = x /\\\\ x * (&1) = x\") in\nlet lem05 = ONCE_REWRITE_RULE [MUL_ONE] (BETA_RULE lem04) in\nlet lem06 = GEN_ALL (SIMP_RULE [lem03] lem05) in ACCEPT_TAC lem06";
|miz}))
)
let POLY_DIFF_ADD_CONST_COMMUTE = PROVE(
    `! p1 p2 a.(!x.(poly p2 x) = (poly p1 (x-a)))
            ==> (!x . ((poly (poly_diff p2) x) = (poly (poly_diff p1) (x-a))))`,
    (Miz3_inline.tactic ~facts:["Pm_lemma2.DIFF_ADD_CONST_COMMUTE",DIFF_ADD_CONST_COMMUTE] ("@binding:100/e_is_transcendental.ml:470:4:Pm_lemma2.POLY_DIFF_ADD_CONST_COMMUTE:0", {miz|forall p1 p2 a.
    (forall x. poly p2 x = poly p1 (x - a))
    ==> (forall x. poly (poly_diff p2) x = poly (poly_diff p1) (x - a))
proof
  let p1 p2 be (real)list;
  let a be real;
  assume forall x. poly p2 x = poly p1 (x - a) [hyp];
  let x be real;
qed by exec_tactic "let lem01 =\n  SPECL\n    [parse_term \"\\\\x.poly p1 x\";\n    parse_term \"-- a:real\";\n    parse_term \"l:real\";\n    parse_term \"x:real\"] Pm_lemma2.DIFF_ADD_CONST_COMMUTE in\nlet lem02 =\n  ONCE_REWRITE_RULE [REAL_ARITH (parse_term \"w + --v = w - v\")]\n    (BETA_RULE lem01) in\nlet lem03 =\n  SPECL [parse_term \"p1:(real)list\"; parse_term \"(x:real) -a\"] POLY_DIFF in\nlet lem04 = MATCH_MP lem02 lem03 in\nlet lem05 = ASSUME (parse_term \"!x.poly p2 x = poly p1 (x - a)\") in\nlet lem06 = ONCE_REWRITE_RULE [GSYM lem05] lem04 in\nlet lem07 = SPECL [parse_term \"p2:(real)list\"; parse_term \"x:real\"] POLY_DIFF in\nlet lem08 = MATCH_MP DIFF_UNIQ (CONJ lem07 lem06) in ACCEPT_TAC lem08", hyp;
|miz}))
)

let HARD_WON = PROVE(
    `! p1 p2 a n.(!x.(poly p2 x) = (poly p1 (x-a)))
            ==> ((\x.poly (poly_diff_iter p2 n) x) = (\x.(poly (poly_diff_iter p1 n) (x - a)))) `,
    (Miz3_inline.tactic ~facts:["Pm_lemma2.POLY_DIFF_ADD_CONST_COMMUTE",POLY_DIFF_ADD_CONST_COMMUTE] ("@binding:100/e_is_transcendental.ml:486:4:Pm_lemma2.HARD_WON:0", {miz|forall p1 p2 a n.
    (forall x. poly p2 x = poly p1 (x - a))
    ==> (\x. poly (poly_diff_iter p2 n) x) =
        (\x. poly (poly_diff_iter p1 n) (x - a))
proof
  let p1 be (real)list;
  let p2 be (real)list;
  let a be real;
  (forall x. poly p2 x = poly p1 (x - a))
  ==> (\x. poly (poly_diff_iter p2 0) x) =
      (\x. poly (poly_diff_iter p1 0) (x - a)) [base] by SIMP_TAC [Pm_lemma1.PDI_DEF];
  now [step]
    let n be num;
    assume (forall x. poly p2 x = poly p1 (x - a))
    ==> (\x. poly (poly_diff_iter p2 n) x) =
        (\x. poly (poly_diff_iter p1 n) (x - a)) [hyp];
    thus (forall x. poly p2 x = poly p1 (x - a))
    ==> (\x. poly (poly_diff_iter p2 (SUC n)) x) =
        (\x. poly (poly_diff_iter p1 (SUC n)) (x - a))
    proof
      assume forall x. poly p2 x = poly p1 (x - a) [hyp2];
      (forall x.
           poly (poly_diff_iter p2 n) x = poly (poly_diff_iter p1 n) (x - a))
      ==> (forall x.
               poly (poly_diff (poly_diff_iter p2 n)) x =
               poly (poly_diff (poly_diff_iter p1 n)) (x - a)) [sufficient3] by exec_tactic "let lem =\n  SPECL\n    [parse_term \"poly_diff_iter p1 n\";\n    parse_term \"poly_diff_iter p2 n\";\n    parse_term \"a:real\"] Pm_lemma2.POLY_DIFF_ADD_CONST_COMMUTE in\nACCEPT_TAC lem", hyp2;
      ((forall x. poly p2 x = poly p1 (x - a))
       ==> (\x. poly (poly_diff_iter p2 n) x) =
           (\x. poly (poly_diff_iter p1 n) (x - a)))
      ==> (\x. poly (poly_diff (poly_diff_iter p2 n)) x) =
          (\x. poly (poly_diff (poly_diff_iter p1 n)) (x - a)) [sufficient2] by ASM_REWRITE_TAC [FUN_EQ_THM], hyp2, sufficient3;
      (\x. poly (poly_diff (poly_diff_iter p2 n)) x) =
      (\x. poly (poly_diff (poly_diff_iter p1 n)) (x - a)) [sufficient] by MATCH_MP_TAC, sufficient2, hyp;
    qed by ONCE_REWRITE_TAC [Pm_lemma1.PDI_DEF], sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}))
)
(* if f:real->real is a function, let us call the function g x = f (x+a),
 * where a is a constant, a "shifting" of f by a.  if f is defined by a poly,
 * i.e. a (real)list, then (poly_shift f a) is the (real)list defining
 * the shifting of f by a.
 *)
let POLY_SHIFT_DEF = new_recursive_definition list_RECURSION
               `   (poly_shift [] a = [])
                /\ (poly_shift (CONS c t) a =
                   (CONS c (poly_shift t a)) ++ (a ## (poly_shift t a)))`

(* POLY_SHIFT simply says that poly_shift does what is supposed to do
 *)
let POLY_SHIFT = PROVE(
    `! p a x .(poly p (x + a)) = (poly (poly_shift p a) x)`,
    (Miz3_inline.tactic ~facts:["Pm_lemma2.POLY_SHIFT_DEF",POLY_SHIFT_DEF] ("@binding:100/e_is_transcendental.ml:511:4:Pm_lemma2.POLY_SHIFT:0", {miz|forall p a x. poly p (x + a) = poly (poly_shift p a) x
proof
  forall a x. poly [] (x + a) = poly (poly_shift [] a) x [base] by (ONCE_REWRITE_TAC [Pm_lemma2.POLY_SHIFT_DEF; poly] THEN SIMP_TAC [poly]);
  now [step]
    let h be real;
    let t be (real)list;
    assume forall a x. poly t (x + a) = poly (poly_shift t a) x [hyp];
    thus forall a x. poly (CONS h t) (x + a) = poly (poly_shift (CONS h t) a) x
    proof
      let a x be real;
      h + (x + a) * poly t (x + a) =
      (h + x * poly t (x + a)) + a * poly t (x + a) [sufficient5] by REAL_ARITH_TAC, hyp;
      h + (x + a) * poly t (x + a) =
      (h + x * poly (poly_shift t a) x) + a * poly t (x + a) [sufficient4] by exec_tactic "let lem01 =\n  ASSUME (parse_term \"! a x . poly  t (x + a) = poly (poly_shift t a ) x\") in\nONCE_REWRITE_TAC [GSYM lem01]", hyp, sufficient5;
      poly (CONS h t) (x + a) =
      poly (CONS h (poly_shift t a)) x + a * poly (poly_shift t a) x [sufficient3] by exec_tactic "let lem01 =\n  ASSUME (parse_term \"! a x . poly  t (x + a) = poly (poly_shift t a ) x\") in\nONCE_REWRITE_TAC [poly; GSYM lem01]", hyp, sufficient4;
      poly (CONS h t) (x + a) =
      poly (CONS h (poly_shift t a)) x + poly (a ## poly_shift t a) x [sufficient2] by ONCE_REWRITE_TAC [POLY_CMUL], sufficient3;
      poly (CONS h t) (x + a) =
      poly (CONS h (poly_shift t a) ++ a ## poly_shift t a) x [sufficient] by ONCE_REWRITE_TAC [POLY_ADD], sufficient2;
    qed by ONCE_REWRITE_TAC [Pm_lemma2.POLY_SHIFT_DEF], sufficient;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}))
)
let POLY_SHIFT_LENGTH = PROVE(
    `! p a . (LENGTH (poly_shift p a)) = (LENGTH p)`,

    (Miz3_inline.tactic ~facts:["Pm_lemma2.POLY_SHIFT_DEF",POLY_SHIFT_DEF] ("@binding:100/e_is_transcendental.ml:523:4:Pm_lemma2.POLY_SHIFT_LENGTH:0", {miz|forall p a. LENGTH (poly_shift p a) = LENGTH p
proof
  forall a.
      LENGTH (poly_shift ([] :(real)list) a) = LENGTH ([] :(real)list) [base] by SIMP_TAC [Pm_lemma2.POLY_SHIFT_DEF];
  now [step]
    let h be real;
    let t be (real)list;
    assume forall a. LENGTH (poly_shift t a) = LENGTH t [hyp];
    thus forall a. LENGTH (poly_shift (CONS h t) a) = LENGTH (CONS h t)
    proof
      forall a.
          LENGTH (CONS h (poly_shift t a) ++ a ## poly_shift t a) =
          LENGTH (CONS h t) [sufficient] by ASM_SIMP_TAC
        [LENGTH;
        POLY_CMUL_LENGTH;
        POLY_ADD_LENGTH;
        ARITH_RULE `MAX (x:num) y = if (x > y) then x else y`;
        ARITH_RULE `! n. SUC n >n`], hyp;
    qed by SIMP_TAC [Pm_lemma2.POLY_SHIFT_DEF], hyp, sufficient;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}))
)
let POLY_TAYLOR = PROVE(
    `! p x a. poly p x =
              psum (0,LENGTH p) (\m.poly (poly_diff_iter p m) a/ &(FACT m) * (x - a) pow m)`,
    (Miz3_inline.tactic ~facts:["Pm_lemma2.HARD_WON",HARD_WON; "Pm_lemma2.POLY_MCLAURIN",POLY_MCLAURIN; "Pm_lemma2.POLY_SHIFT",POLY_SHIFT; "Pm_lemma2.POLY_SHIFT_LENGTH",POLY_SHIFT_LENGTH] ("@binding:100/e_is_transcendental.ml:535:4:Pm_lemma2.POLY_TAYLOR:0", {miz|forall p x a.
    poly p x =
    sum (0,LENGTH p)
    (\m. poly (poly_diff_iter p m) a / &(FACT m) * (x - a) pow m) by exec_tactic "let lem01 = SPEC (parse_term \"poly_shift p a\") Pm_lemma2.POLY_MCLAURIN in\nlet lem02 =\n  SPECL\n    [parse_term \"p:(real)list\";\n    parse_term \"poly_shift p a\";\n    parse_term \"-- a:real\";\n    parse_term \"n:num\"] Pm_lemma2.HARD_WON in\nlet lem03 =\n  GSYM\n    (SPECL [parse_term \"p:(real)list\"; parse_term \"a:real\"]\n       Pm_lemma2.POLY_SHIFT) in\nlet lem04 = SIMP_RULE [REAL_ARITH (parse_term \"a - --b = a + b\")] lem02 in\nlet lem05 = ONCE_REWRITE_RULE [ETA_AX] (MP lem04 lem03) in\nlet lem06 = BETA_RULE (ONCE_REWRITE_RULE [lem05] lem01) in\nlet lem07 = ONCE_REWRITE_RULE [REAL_ARITH (parse_term \"&0 + a = a\")] lem06 in\nlet lem08 = ONCE_REWRITE_RULE [GSYM Pm_lemma2.POLY_SHIFT] lem07 in\nlet lem09 = ONCE_REWRITE_RULE [Pm_lemma2.POLY_SHIFT_LENGTH] lem08 in\nlet lem10 =\n  RATOR_CONV\n    (ONCE_REWRITE_CONV [REAL_ARITH (parse_term \"(x:real) = (x + a) - a\")])\n    (parse_term \"x pow m\") in\nlet lem11 = ONCE_REWRITE_RULE [lem10] lem09 in\nlet lem12 = SPEC (parse_term \"(x - a):real\") lem11 in\nlet lem13 =\n  ONCE_REWRITE_RULE [REAL_ARITH (parse_term \"(x:real) - a + a = x\")] lem12 in\nACCEPT_TAC (GEN_ALL lem13)";
|miz}))
)
let PLANETMATH_LEMMA_2_A = PROVE(
    `! p a x . poly p x =
       ((\s .psum (0,LENGTH p) ((\m.poly (poly_diff_iter p m) a/ &(FACT m) * (s m))))
         (\m.(x - a) pow m))`,
    (Miz3_inline.tactic ~facts:["Pm_lemma2.POLY_TAYLOR",POLY_TAYLOR] ("@binding:100/e_is_transcendental.ml:553:4:Pm_lemma2.PLANETMATH_LEMMA_2_A:0", {miz|forall p a x.
    poly p x =
    (\s.
         sum (0,LENGTH p)
         (\m. poly (poly_diff_iter p m) a / &(FACT m) * s m))
    (\m. (x - a) pow m) by (BETA_TAC THEN MATCH_ACCEPT_TAC Pm_lemma2.POLY_TAYLOR);
|miz}))
)
let ITERATE_SUC_REC = PROVE(
    `!(op:D -> D -> D) m n (f:num -> D) .
              monoidal op ==>
              (m <= SUC n) ==>
              iterate op (m..(SUC n)) f
               = op (f (SUC n)) (iterate op (m..n) f)`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:559:4:Pm_lemma2.ITERATE_SUC_REC:0", {miz|!(op:D->D->D) m n f. (monoidal op
==> m <= SUC n
==> iterate op (m..SUC n) f = op (f (SUC n)) (iterate op (m..n) f)) by exec_tactic "let lem0 = UNDISCH_ALL (SPEC_ALL (GSYM NUMSEG_REC)) in\nlet lem1 = ISPEC (parse_term \"op:D -> D -> D\") ITERATE_CLAUSES_GEN in\nlet lem2 = CONJUNCT2 (UNDISCH lem1) in\nlet lem3 =\n  ISPECL [parse_term \"f:(num -> D)\"; parse_term \"SUC n\"; parse_term \"m..n\"]\n    lem2 in\nlet lem4 = SIMP_RULE [] (DISCH_ALL lem3) in\nlet lem50 =\n  PROVE\n    ((parse_term \"!m n. ~((SUC n) IN (m..n))\"),\n      (then_ (then_ STRIP_TAC (ONCE_REWRITE_TAC [IN_NUMSEG])) ARITH_TAC)) in\nlet lem5 = SIMP_RULE [lem50; FINITE_SUPPORT; FINITE_NUMSEG] lem4 in\nlet lem6 = ADD_ASSUM (parse_term \"m <= SUC n\") lem5 in\nlet lem7 = ONCE_REWRITE_RULE [lem0] lem6 in SIMP_TAC [lem7]";
|miz}))
);;
let ITERATE_POLY_ADD_PRE_REC = PROVE(
    `!f n . n > 0
        ==> iterate (++) (0..n) f = (f n) ++ (iterate (++) (0..n-1) f)`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:578:4:Pm_lemma2.ITERATE_POLY_ADD_PRE_REC:0", {miz|forall f n.
    n > 0 ==> iterate (++) (0..n) f = f n ++ iterate (++) (0..n - 1) f by MESON_TAC
  [ITERATE_CLAUSES_NUMSEG;
  MONOIDAL_POLY_ADD;
  POLY_ADD_SYM;
  ARITH_RULE `0 <= x`;
  ARITH_RULE `n > 0 ==> n = SUC (n - 1)`];
|miz}))
);;
let PSUM_ITERATE = PROVE(
    `! n m f. psum (m,n) f
              = if (n > 0) then (iterate (+) (m..((n+m)-1)) f) else &0`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:584:4:Pm_lemma2.PSUM_ITERATE:0", {miz|forall n m f.
    sum (m,n) f =
    (if n > 0 then iterate (+) (m..(n + m) - 1) f else &0)
proof
  forall m f.
      sum (m,0) f =
      (if 0 > 0 then iterate (+) (m..(0 + m) - 1) f else &0) [base] by SIMP_TAC [ARITH_RULE `~(0 > 0)`; sum_DEF];
  now [step]
    let n be num;
    assume forall m f.
        sum (m,n) f =
        (if n > 0 then iterate (+) (m..(n + m) - 1) f else &0) [hyp];
    thus forall m f.
        sum (m,SUC n) f =
        (if SUC n > 0 then iterate (+) (m..(SUC n + m) - 1) f else &0)
    proof
      forall m f. sum (m,SUC n) f = iterate (+) (m..(SUC n + m) - 1) f [sufficient]
      proof
        let m be num;
        let f be num->real;
        cases;
        suppose n + m = 0 [case_hyp];
          sum (m,SUC 0) f = f m [sufficient3] by MESON_TAC [sum_DEF; ADD_CLAUSES; REAL_ARITH `&0 + x = x`], hyp, case_hyp;
          sum (m,SUC 0) f = iterate (+) (m..(SUC 0 + m) - 1) f [sufficient2] by exec_tactic "let lem02 = MP (ISPEC (parse_term \"(+)\") ITERATE_SING) MONOIDAL_REAL_ADD in\nREWRITE_TAC [lem02; NUMSEG_SING; ARITH_RULE (parse_term \"(SUC 0 +m) -1 = m\")]", hyp, case_hyp, sufficient3;
        qed by REWRITE_TAC [UNDISCH (ARITH_RULE `n + m = 0 ==> n = 0`)], sufficient2;
        suppose ~(n + m = 0) [case_hyp2];
          sum (m,n) f + f (m + n) =
          f (SUC ((n + m) - 1)) + iterate (+) (m..(n + m) - 1) f [sufficient5]
          proof
            cases;
            suppose n = 0 [case_hyp3];
            qed by exec_tactic "let lem04 =\n  UNDISCH (UNDISCH (ARITH_RULE (parse_term \"~(n+m=0) ==> n=0 ==> m-1 < m\"))) in\nlet lem05 =\n  SIMP_RULE [lem04]\n    (SPECL [parse_term \"m:num\"; parse_term \"m-1\"] NUMSEG_EMPTY) in\nASM_SIMP_TAC\n  [ARITH_RULE (parse_term \"~(0 > 0)\");\n  ADD_CLAUSES;\n  REAL_ADD_LID;\n  REAL_ADD_RID;\n  lem05;\n  ITERATE_CLAUSES_GEN;\n  MONOIDAL_REAL_ADD;\n  NEUTRAL_REAL_ADD;\n  REAL_ADD_SYM;\n  ADD_SYM;\n  ARITH_RULE (parse_term \"~(n=0) ==> n>0 /\\\\ SUC (n-1) = n\")]", hyp, case_hyp2, case_hyp3;
            suppose ~(n = 0) [case_hyp4];
            qed by exec_tactic "let lem04 =\n  UNDISCH (UNDISCH (ARITH_RULE (parse_term \"~(n+m=0) ==> n=0 ==> m-1 < m\"))) in\nlet lem05 =\n  SIMP_RULE [lem04]\n    (SPECL [parse_term \"m:num\"; parse_term \"m-1\"] NUMSEG_EMPTY) in\nASM_SIMP_TAC\n  [ARITH_RULE (parse_term \"~(0 > 0)\");\n  ADD_CLAUSES;\n  REAL_ADD_LID;\n  REAL_ADD_RID;\n  lem05;\n  ITERATE_CLAUSES_GEN;\n  MONOIDAL_REAL_ADD;\n  NEUTRAL_REAL_ADD;\n  REAL_ADD_SYM;\n  ADD_SYM;\n  ARITH_RULE (parse_term \"~(n=0) ==> n>0 /\\\\ SUC (n-1) = n\")]", hyp, case_hyp2, case_hyp4;
          end;
          sum (m,n) f + f (m + n) = iterate (+) (m..SUC ((n + m) - 1)) f [sufficient4] by exec_tactic "let lem03 =\n  PROVE\n    ((parse_term\n        \"iterate (+) (m..SUC ((n + m) - 1)) f\\n           = f (SUC ((n+m)-1)) + iterate (+) (m..(n+m)-1) f\"),\n      (MESON_TAC\n         [ARITH_RULE (parse_term \"m <= SUC ((n+m)-1)\");\n         ITERATE_CLAUSES_NUMSEG;\n         MONOIDAL_REAL_ADD;\n         REAL_ADD_SYM])) in\nREWRITE_TAC [lem03]", hyp, case_hyp2, sufficient5;
        qed by exec_tactic "let lem01 =\n  ARITH_RULE (parse_term \"~(n+m=0) ==> (SUC n + m) -1 = SUC ((n + m) -1)\") in\nONCE_REWRITE_TAC [sum_DEF; UNDISCH lem01]", hyp, case_hyp2, sufficient4;
      end;
    qed by SIMP_TAC [ARITH_RULE `(SUC n) > 0`], hyp, sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}))
);;
let FACT_DIV_RCANCELS = PROVE(
    `!n x. x / &(FACT n) * &(FACT n) = x`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:612:4:Pm_lemma2.FACT_DIV_RCANCELS:0", {miz|forall n x. x / &(FACT n) * &(FACT n) = x by MESON_TAC
  [REAL_ARITH `!x. &0 < x ==> ~(x = &0)`;
  REAL_DIV_RMUL;
  FACT_LT;
  REAL_OF_NUM_LT];
|miz}))
)
let PLANETMATH_LEMMA_2_B = PROVE(
    `! p (x:real) a . poly (SOD p) a =
       ((\s .psum (0,LENGTH p) ((\m.poly (poly_diff_iter p m) a/ &(FACT m) * (s m))))
         (\m. &(FACT m)))`,
    (Miz3_inline.tactic ~facts:["Pm_lemma2.FACT_DIV_RCANCELS",FACT_DIV_RCANCELS; "Pm_lemma2.ITERATE_POLY_ADD_PRE_REC",ITERATE_POLY_ADD_PRE_REC; "Pm_lemma2.PSUM_ITERATE",PSUM_ITERATE] ("@binding:100/e_is_transcendental.ml:617:4:Pm_lemma2.PLANETMATH_LEMMA_2_B:0", {miz|!p (x:real) a. (poly (SOD p) a =
(\s.
     sum (0,LENGTH p)
     (\m. poly (poly_diff_iter p m) a / &(FACT m) * s m))
(\m. &(FACT m)))
proof
  (((!) :((real)list->bool)->bool)
   (\(p :(real)list).
    (((!) :(real->bool)->bool)
     (\(x :real).
      (((!) :(real->bool)->bool)
       (\(a :real).
        ((((=) :real->real->bool)
          (((poly :(real)list->real->real)
            ((SOD :(real)list->(real)list) (p :(real)list))) (a :real)))
         (((psum :num#num->(num->real)->real)
           ((((,) :num->num->num#num) ((NUMERAL :num->num) (_0 :num)))
            ((LENGTH :(real)list->num) (p :(real)list))))
          (\(m :num).
           (((real_mul :real->real->real)
             (((real_div :real->real->real)
               (((poly :(real)list->real->real)
                 (((poly_diff_iter :(real)list->num->(real)list)
                   (p :(real)list)) (m :num))) (a :real)))
              ((real_of_num :num->real) ((FACT :num->num) (m :num)))))
            ((real_of_num :num->real) ((FACT :num->num) (m :num))))))))))))) [sufficient]
  proof
    let p be (real)list;
    let x a be real;
    poly (SOD p) a =
    (if LENGTH p > 0
     then iterate (+) (0..(LENGTH p + 0) - 1)
          (\m. poly (poly_diff_iter p m) a)
     else &0) [sufficient3]
    proof
      cases;
      suppose LENGTH p > 0 [case_hyp];
        iterate (++) (0..LENGTH p) (\i. poly_diff_iter p i) =
        iterate (++) (0..LENGTH p - 1) (\m. poly_diff_iter p m) [sufficient6] by exec_tactic "let lem6 =\n  ISPECL\n    [parse_term \"(\\\\i.poly_diff_iter p i)\";\n    parse_term \"LENGTH (p:(real)list)\"] Pm_lemma2.ITERATE_POLY_ADD_PRE_REC in\nlet lem7 = UNDISCH lem6 in\nSIMP_TAC [lem7; Pm_lemma1.PDI_LENGTH_NIL; POLY_ADD_CLAUSES]", case_hyp;
        poly (iterate (++) (0..LENGTH p) (\i. poly_diff_iter p i)) =
        poly (iterate (++) (0..LENGTH p - 1) (\m. poly_diff_iter p m)) [sufficient5] by AP_TERM_TAC, sufficient6;
        poly (iterate (++) (0..LENGTH p) (\i. poly_diff_iter p i)) a =
        poly (iterate (++) (0..LENGTH p - 1) (\m. poly_diff_iter p m)) a [sufficient4] by AP_THM_TAC, case_hyp, sufficient5;
      qed by ASM_SIMP_TAC
        [Pm_lemma1.SOD;
        Pm_lemma1.SODN;
        ITERATE_RADD_POLYADD;
        ARITH_RULE `x + 0 = x`], case_hyp, sufficient4;
      suppose ~(LENGTH p > 0) [case_hyp2];
        poly (SOD p) a = &0 [sufficient7] by exec_tactic "let lem8 =\n  UNDISCH\n    (ARITH_RULE\n       (parse_term \"~(LENGTH (p:(real)list) > 0) ==> (LENGTH p = 0)\")) in\nlet lem9 = ONCE_REWRITE_RULE [LENGTH_EQ_NIL] lem8 in\nSIMP_TAC\n  [lem9;\n  poly;\n  Pm_lemma1.SOD;\n  Pm_lemma1.SODN;\n  NUMSEG_SING;\n  MONOIDAL_POLY_ADD;\n  ITERATE_SING;\n  LENGTH;\n  Pm_lemma1.PDI_DEF]", case_hyp2;
      qed by ASM_SIMP_TAC [], case_hyp2, sufficient7;
    end;
    poly (SOD p) a = sum (0,LENGTH p) (\m. poly (poly_diff_iter p m) a) [sufficient2] by ONCE_REWRITE_TAC [Pm_lemma2.PSUM_ITERATE], sufficient3;
  qed by ONCE_REWRITE_TAC [Pm_lemma2.FACT_DIV_RCANCELS], sufficient2;
qed by BETA_TAC, sufficient;
|miz}))
)
end;;


module Pm_eqn4 = struct

let N_IS_INT = PROVE(
    `!n . integer (&n)`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:640:4:Pm_eqn4.N_IS_INT:0", {miz|forall n. integer (&n) by MESON_TAC [is_int];
|miz}))
)
let NEG_N_IS_INT = PROVE(
    `!n . integer (--(&n))`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:644:4:Pm_eqn4.NEG_N_IS_INT:0", {miz|forall n. integer (-- &n) by MESON_TAC [is_int];
|miz}))
);;
let PLANETMATH_EQN_3 = PROVE(
    `!f. 0 < nu
          ==> poly (SOD f) (&0) * exp (&nu) =
              poly (SOD f) (&nu) +
              &nu * exp (&nu - xi (&nu) f) * poly f (xi (&nu) f)`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:648:4:Pm_eqn4.PLANETMATH_EQN_3:0", {miz|parameter nu be num;
!f. (0 < nu
==> poly (SOD f) (&0) * exp (&nu) =
    poly (SOD f) (&nu) +
    &nu * exp (&nu - xi (&nu) f) * poly f (xi (&nu) f)) by exec_tactic "let RW = SPECL [parse_term \"0\"; parse_term \"nu:num\"] REAL_OF_NUM_LT in\nACCEPT_TAC\n  (ONCE_REWRITE_RULE [RW]\n     (SPEC (parse_term \"(&nu):real\") Pm_lemma1.PLANETMATH_LEMMA_1))";
|miz}))
)
(* the RHS of PLANETMATH_EQN_4
 *  TBD: mentioned in paper
 *)
let LHS = new_definition
        `LHS c f = sum (0..(PRE (LENGTH c))) (\i.(EL i c)*(poly (SOD f) (&i)))`

(* the LHS of PLANETMATH_EQN_4
 *  TBD: mentioned in paper
 *)
let RHS = new_definition
        `RHS  c f = -- sum (1..(PRE (LENGTH c)) )
                          (\i.  (&i)
                              * (EL i c)
                              * (exp ((&i) - (xi (&i) f)))
                              * (poly f (xi (&i) f))
                          )`

let E_POW_N = PROVE(
    `!n.(exp (real_of_num 1)) pow n = exp(&n)`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:673:4:Pm_eqn4.E_POW_N:0", {miz|forall n. exp (&1) pow n = exp (&n) by SIMP_TAC [GSYM REAL_EXP_N; REAL_MUL_RID];
|miz})))


(*  The proof was originally done with a slightly different transcendental
 *  predicate than found in Harrison's 100/liouville.ml it turns out the difference
 *  is that &0 satisfies my transcendental!  Thankfully, it is easy to show that
 *  e != 0, and hence the two notions of transcendence are equivalent for e.
 *  So that I could eliminate even brining my muddled definition of
 *  transcendental into the proof, this file ultimately proves
 *  E_TRANSCENDENTAL_EQUIV, which allows the main proof to only mention
 *  Harrison's transcendental predicate.
 *)

let NO_CONST_TERM_POLY_ROOT = PROVE(
    `!p . (~(x = &0) /\ ((HD p) = &0) /\ (poly p x = &0) /\ ~(p = []))
           ==> ((poly (TL p) x) = &0)`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:688:4:Pm_eqn4.NO_CONST_TERM_POLY_ROOT:0", {miz|parameter x be real;
forall p.
    ~(x = &0) /\ HD p = &0 /\ poly p x = &0 /\ ~(p = [])
    ==> poly (TL p) x = &0
proof
  ~(x = &0) /\
  HD ([] :(real)list) = &0 /\
  poly ([] :(real)list) x = &0 /\
  ~(([] :(real)list) = ([] :(real)list))
  ==> poly (TL ([] :(real)list)) x = &0 [base] by ASM_SIMP_TAC [HD; TL; NOT_CONS_NIL; poly];
  now [step]
    let h be real;
    let t be (real)list;
    assume ~(x = &0) /\ HD t = &0 /\ poly t x = &0 /\ ~(t = [])
    ==> poly (TL t) x = &0 [hyp];
    thus ~(x = &0) /\
    HD (CONS h t) = &0 /\
    poly (CONS h t) x = &0 /\
    ~(CONS h t = [])
    ==> poly (TL (CONS h t)) x = &0 by (ASM_SIMP_TAC [HD; TL; NOT_CONS_NIL; poly] THEN MESON_TAC [REAL_ARITH `((&0):real) + x = x`; REAL_ENTIRE]), hyp;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}))
)

let NEGATED_POLY_ROOT = PROVE(
    `!p . (poly p x = &0) ==> (poly ((-- &1) ## p) x = &0)`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:696:4:Pm_eqn4.NEGATED_POLY_ROOT:0", {miz|parameter x be real;
forall p. poly p x = &0 ==> poly (-- &1 ## p) x = &0 by MESON_TAC [POLY_CMUL; REAL_ARITH `(-- &1) * ((&0):real) = &0`];
|miz}))
)

(*  changes a polynomial p to p/x^k, where k is the lowest power
 *  of x where p has a non-zero coefficient.  This amounts to
 *  just stripping off all leading zeros from the head of the list p.
 *)
let POLY_NUKE = new_recursive_definition list_RECURSION
               `   (poly_nuk [] = [])
                /\ (poly_nuk (CONS (c:real) t) =
                   (if (c = &0) then (poly_nuk t) else (CONS c t)))`

let POLY_NUKE_ROOT = PROVE(
    `!p . ((~(x = &0)) /\ (poly p x = &0)) ==> (poly (poly_nuk p) x = &0)`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4.NO_CONST_TERM_POLY_ROOT",NO_CONST_TERM_POLY_ROOT; "Pm_eqn4.POLY_NUKE",POLY_NUKE] ("@binding:100/e_is_transcendental.ml:710:4:Pm_eqn4.POLY_NUKE_ROOT:0", {miz|parameter x be real;
!(p:(real)list).
    ~((x:real) = (real_of_num:num->real)0) /\
    (poly:(real)list->real->real) (p:(real)list) (x:real) =
    (real_of_num:num->real)0
    ==> (poly:(real)list->real->real)
        ((poly_nuk:(real)list->(real)list) (p:(real)list))
        (x:real) =
        (real_of_num:num->real)0 [1]
proof
  ~((x:real) = (real_of_num:num->real)0) /\
  (poly:(real)list->real->real) [] (x:real) = (real_of_num:num->real)0
  ==> (poly:(real)list->real->real)
      ((poly_nuk:(real)list->(real)list) [])
      (x:real) =
      (real_of_num:num->real)0 [2] by SIMP_TAC [Pm_eqn4.POLY_NUKE];
  !(h:real) (t:(real)list).
      (~((x:real) = (real_of_num:num->real)0) /\
       (poly:(real)list->real->real) (t:(real)list) (x:real) =
       (real_of_num:num->real)0
       ==> (poly:(real)list->real->real)
           ((poly_nuk:(real)list->(real)list) (t:(real)list))
           (x:real) =
           (real_of_num:num->real)0)
      ==> ~((x:real) = (real_of_num:num->real)0) /\
          (poly:(real)list->real->real)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
          (x:real) =
          (real_of_num:num->real)0
      ==> (poly:(real)list->real->real)
          ((poly_nuk:(real)list->(real)list)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)))
          (x:real) =
          (real_of_num:num->real)0 [3]
  proof
    let h be real;
    let t be (real)list;
    assume ~((x:real) = (real_of_num:num->real)0) /\
           (poly:(real)list->real->real) (t:(real)list) (x:real) =
           (real_of_num:num->real)0
           ==> (poly:(real)list->real->real)
               ((poly_nuk:(real)list->(real)list) (t:(real)list))
               (x:real) =
               (real_of_num:num->real)0 [4];
    (h:real) = (real_of_num:num->real)0
    ==> ~((x:real) = (real_of_num:num->real)0) /\
    (poly:(real)list->real->real)
    ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
    (x:real) =
    (real_of_num:num->real)0
    ==> (poly:(real)list->real->real)
    ((poly_nuk:(real)list->(real)list)
    ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)))
    (x:real) =
    (real_of_num:num->real)0 [5]
    proof
      assume (h:real) = (real_of_num:num->real)0 [6];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC
  [HD; TL; Pm_eqn4.POLY_NUKE; NOT_CONS_NIL; Pm_eqn4.NO_CONST_TERM_POLY_ROOT]),4,6;
    ~((h:real) = (real_of_num:num->real)0)
    ==> ~((x:real) = (real_of_num:num->real)0) /\
    (poly:(real)list->real->real)
    ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
    (x:real) =
    (real_of_num:num->real)0
    ==> (poly:(real)list->real->real)
    ((poly_nuk:(real)list->(real)list)
    ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)))
    (x:real) =
    (real_of_num:num->real)0 [7]
    proof
      assume ~((h:real) = (real_of_num:num->real)0) [8];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC
  [HD; TL; Pm_eqn4.POLY_NUKE; NOT_CONS_NIL; Pm_eqn4.NO_CONST_TERM_POLY_ROOT]),4,8;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "(h:real) = &0")),4,5,7;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}))
)
let POLY_NUKE_ZERO = PROVE(
    `!p . (poly p = poly []) <=> (poly (poly_nuk p) = poly [])`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4.POLY_NUKE",POLY_NUKE] ("@binding:100/e_is_transcendental.ml:718:4:Pm_eqn4.POLY_NUKE_ZERO:0", {miz|(forall p. poly p = poly [] <=> poly (poly_nuk p) = poly [])
proof
  (poly [] = poly [] <=> poly (poly_nuk []) = poly []) [base] by ASM_MESON_TAC [POLY_ZERO; ALL; Pm_eqn4.POLY_NUKE];
  now [step]
    let h be real;
    let t be (real)list;
    assume (poly t = poly [] <=> poly (poly_nuk t) = poly []) [hyp];
    thus (poly (CONS h t) = poly [] <=> poly (poly_nuk (CONS h t)) = poly []) by ASM_MESON_TAC [POLY_ZERO; ALL; Pm_eqn4.POLY_NUKE], hyp;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}))
)
let POLY_CONST_NO_ROOTS = PROVE(
    `! c.  ~(poly [c] = poly []) ==> ~(poly [c] x = &0)`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:722:4:Pm_eqn4.POLY_CONST_NO_ROOTS:0", {miz|parameter x be real;
!(c:real).
    ~((poly:(real)list->real->real) [(c:real)] =
      (poly:(real)list->real->real) [])
    ==> ~((poly:(real)list->real->real) [(c:real)] (x:real) =
          (real_of_num:num->real)0) [1] by MESON_TAC
  [poly;
  REAL_ENTIRE;
  POLY_ZERO;
  ALL;
  REAL_ARITH (parse_term "(x:real) + &0 = x");
  REAL_ARITH (parse_term "(x:real) * &0 = &0")];
|miz}))
)
let LENGTH_1 = PROVE(
    `! lst . (LENGTH lst = 1) <=> (? x. lst = [x])`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:728:4:Pm_eqn4.LENGTH_1:0", {miz|!(lst:(?237522)list). (LENGTH lst = 1 <=> (exists x. lst = [x]))
proof
  LENGTH ([] :(?237522)list) = 1 <=>
  (exists x. ([] :(?237522)list) = [x]) [base] by MESON_TAC
    [LENGTH;
    ARITH_RULE `SUC x = 1 <=> x = 0`;
    NOT_CONS_NIL;
    LENGTH_EQ_NIL];
  now [step]
    let h be ?237522;
    let t be (?237522)list;
    assume LENGTH t = 1 <=> (exists x. t = [x]) [hyp];
    thus LENGTH (CONS h t) = 1 <=> (exists x. CONS h t = [x]) by MESON_TAC
      [LENGTH;
      ARITH_RULE `SUC x = 1 <=> x = 0`;
      NOT_CONS_NIL;
      LENGTH_EQ_NIL], hyp;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}))
)
let SOUP_LEMMA = PROVE(
    `!p . ~(x = &0) /\ ~(poly p = poly []) /\ (poly p x = &0)
            ==> LENGTH (poly_nuk p) > 1`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4.LENGTH_1",LENGTH_1; "Pm_eqn4.POLY_CONST_NO_ROOTS",POLY_CONST_NO_ROOTS; "Pm_eqn4.POLY_NUKE_ROOT",POLY_NUKE_ROOT; "Pm_eqn4.POLY_NUKE_ZERO",POLY_NUKE_ZERO] ("@binding:100/e_is_transcendental.ml:733:4:Pm_eqn4.SOUP_LEMMA:0", {miz|parameter x be real;
forall p.
    ~(x = &0) /\ ~(poly p = poly []) /\ poly p x = &0
    ==> LENGTH (poly_nuk p) > 1
proof
  now [first]
    let p be (real)list;
    assume ~(x = &0) [hyp];
    assume ~(poly p = poly []) [hyp2];
    assume poly p x = &0 [hyp3];
    assume LENGTH (poly_nuk p) = 0 [hyp4];
    thus false by ASM_MESON_TAC [LENGTH; LENGTH_EQ_NIL; Pm_eqn4.POLY_NUKE_ZERO], hyp, hyp2, hyp3, hyp4;
  end;
  now [second]
    let p be (real)list;
    assume ~(x = &0) [hyp5];
    assume ~(poly p = poly []) [hyp6];
    assume poly p x = &0 [hyp7];
    assume LENGTH (poly_nuk p) = 1 [hyp8];
    thus false by exec_tactic "let l1 = UNDISCH (UNDISCH (BRW1 (SPEC_ALL Pm_eqn4.POLY_NUKE_ROOT))) in\nASM_MESON_TAC\n  [l1;\n  Pm_eqn4.POLY_CONST_NO_ROOTS;\n  Pm_eqn4.LENGTH_1;\n  LENGTH;\n  Pm_eqn4.POLY_NUKE_ZERO]", hyp5, hyp6, hyp7, hyp8;
  end;
  forall p.
      ~(x = &0) /\ ~(poly p = poly []) /\ poly p x = &0
      ==> ~(LENGTH (poly_nuk p) = 0) /\ ~(LENGTH (poly_nuk p) = 1) [sufficient] by REPEAT STRIP_TAC, first, second;
qed by exec_tactic "let l0 = ARITH_RULE (parse_term \"(~(n = 0) /\\\\ ~(n = 1)) <=> n > 1\") in\nONCE_REWRITE_TAC [GSYM l0]", sufficient;
|miz}))
)

let POLY_NUKE_HD_NONZERO = PROVE(
    `!p . ~(poly p = poly []) ==> ~((HD (poly_nuk p)) = &0)`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4.POLY_NUKE",POLY_NUKE] ("@binding:100/e_is_transcendental.ml:743:4:Pm_eqn4.POLY_NUKE_HD_NONZERO:0", {miz|!(p:(real)list).
    ~((poly:(real)list->real->real) (p:(real)list) =
      (poly:(real)list->real->real) [])
    ==> ~((HD:(real)list->real)
          ((poly_nuk:(real)list->(real)list) (p:(real)list)) =
          (real_of_num:num->real)0) [1]
proof
  !(h:real).
      (h:real) = (real_of_num:num->real)0
      ==> ~((poly:(real)list->real->real) [] =
            (poly:(real)list->real->real) [])
      ==> ~((HD:(real)list->real)
            ((poly_nuk:(real)list->(real)list) []) =
            (real_of_num:num->real)0) [2]
  proof
    let h be real;
    assume (h:real) = (real_of_num:num->real)0 [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [HD; POLY_ZERO; ALL; Pm_eqn4.POLY_NUKE]),3;
  !(h:real).
      ~((h:real) = (real_of_num:num->real)0)
      ==> ~((poly:(real)list->real->real) [] =
            (poly:(real)list->real->real) [])
      ==> ~((HD:(real)list->real)
            ((poly_nuk:(real)list->(real)list) []) =
            (real_of_num:num->real)0) [4]
  proof
    let h be real;
    assume ~((h:real) = (real_of_num:num->real)0) [5];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [HD; POLY_ZERO; ALL; Pm_eqn4.POLY_NUKE]),5;
  ~((poly:(real)list->real->real) [] =
    (poly:(real)list->real->real) [])
  ==> ~((HD:(real)list->real) ((poly_nuk:(real)list->(real)list) []) =
        (real_of_num:num->real)0) [6]
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "(h:real) = &0")),2,4;
  !(h:real) (t:(real)list).
      (~((poly:(real)list->real->real) (t:(real)list) =
         (poly:(real)list->real->real) [])
       ==> ~((HD:(real)list->real)
             ((poly_nuk:(real)list->(real)list) (t:(real)list)) =
             (real_of_num:num->real)0))
      ==> ~((poly:(real)list->real->real)
            ((CONS:real->(real)list->(real)list) (h:real)
            (t:(real)list)) =
            (poly:(real)list->real->real) [])
      ==> ~((HD:(real)list->real)
            ((poly_nuk:(real)list->(real)list)
            ((CONS:real->(real)list->(real)list) (h:real)
            (t:(real)list))) =
            (real_of_num:num->real)0) [7]
  proof
    let h be real;
    let t be (real)list;
    assume ~((poly:(real)list->real->real) (t:(real)list) =
             (poly:(real)list->real->real) [])
           ==> ~((HD:(real)list->real)
                 ((poly_nuk:(real)list->(real)list) (t:(real)list)) =
                 (real_of_num:num->real)0) [8];
    (h:real) = (real_of_num:num->real)0
    ==> ~((poly:(real)list->real->real)
    ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) =
    (poly:(real)list->real->real) [])
    ==> ~((HD:(real)list->real)
    ((poly_nuk:(real)list->(real)list)
    ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) =
    (real_of_num:num->real)0) [9]
    proof
      assume (h:real) = (real_of_num:num->real)0 [10];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [HD; POLY_ZERO; ALL; Pm_eqn4.POLY_NUKE]),8,10;
    ~((h:real) = (real_of_num:num->real)0)
    ==> ~((poly:(real)list->real->real)
    ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) =
    (poly:(real)list->real->real) [])
    ==> ~((HD:(real)list->real)
    ((poly_nuk:(real)list->(real)list)
    ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) =
    (real_of_num:num->real)0) [11]
    proof
      assume ~((h:real) = (real_of_num:num->real)0) [12];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [HD; POLY_ZERO; ALL; Pm_eqn4.POLY_NUKE]),8,12;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "(h:real) = &0")),8,9,11;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),6,7;
|miz}))
)

let IS_INT_POLY_NUKE = PROVE(
    `!p . (ALL integer p) ==> (ALL integer (poly_nuk p))`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4.N_IS_INT",N_IS_INT; "Pm_eqn4.POLY_NUKE",POLY_NUKE] ("@binding:100/e_is_transcendental.ml:749:4:Pm_eqn4.IS_INT_POLY_NUKE:0", {miz|forall p. ALL integer p ==> ALL integer (poly_nuk p)
proof
  ALL integer [] ==> ALL integer (poly_nuk []) [base] by ASM_MESON_TAC [ALL; Pm_eqn4.POLY_NUKE; Pm_eqn4.N_IS_INT];
  now [step]
    let h be real;
    let t be (real)list;
    assume ALL integer t ==> ALL integer (poly_nuk t) [hyp];
    thus ALL integer (CONS h t) ==> ALL integer (poly_nuk (CONS h t)) by ASM_MESON_TAC [ALL; Pm_eqn4.POLY_NUKE; Pm_eqn4.N_IS_INT], hyp;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}))
)

let POLY_X_NOT_POLY_NIL = PROVE(
    `~(poly [&0;&1] = poly [])`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:754:4:Pm_eqn4.POLY_X_NOT_POLY_NIL:0", {miz|~(poly [&0; &1] = poly [])
proof
  exists x. ~(x = &0) [sufficient]
  proof
    take &1;
  qed by REAL_ARITH_TAC;
qed by SIMP_TAC
  [FUN_EQ_THM;
  POLY_X;
  poly;
  PROVE (`(~ ! x .P x) <=> (? x. ~ P x)`, (MESON_TAC []))], sufficient;
|miz}))
)

let NOT_TRANSCENDENTAL_ZERO = PROVE(
      `~ (transcendental (&0))`,
      (Miz3_inline.tactic ~facts:["Pm_eqn4.N_IS_INT",N_IS_INT; "Pm_eqn4.POLY_X_NOT_POLY_NIL",POLY_X_NOT_POLY_NIL] ("@binding:100/e_is_transcendental.ml:760:4:Pm_eqn4.NOT_TRANSCENDENTAL_ZERO:0", {miz|~transcendental (&0)
proof
  exists p. ALL integer p /\ ~(poly p = poly []) /\ poly p (&0) = &0 [sufficient]
  proof
    take ([&0; &1]);
  qed by MESON_TAC [POLY_X; Pm_eqn4.POLY_X_NOT_POLY_NIL; ALL; Pm_eqn4.N_IS_INT];
qed by REWRITE_TAC [transcendental; algebraic], sufficient;
|miz}))
)

let ALL_IS_INT_POLY_CMUL = PROVE(
    `! p c. (integer c) /\ (ALL integer p) ==> (ALL integer (c ## p))`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:767:4:Pm_eqn4.ALL_IS_INT_POLY_CMUL:0", {miz|forall p c. integer c /\ ALL integer p ==> ALL integer (c ## p)
proof
  set P = (\p:(real)list. forall c. integer c /\ ALL integer p ==> ALL integer (c ## p));
  (P []) [empty] by SIMP_TAC, poly_cmul;
  now [step]
    let h be real;
    let t be (real)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, ALL, INTEGER_MUL, poly_cmul, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}))
)

(*
 * Harrison's transcendental predicate from 100/liouville.ml is equivalent
 * to my predicate conjoined with x != 0.
 *)
let TRANSCENDENTAL_MY_TRANSCENDENTAL = PROVE(
    `!x. transcendental x <=>
         (~(x = &0) /\
             ~ ? c.     (ALL integer c)
                     /\ ((LENGTH c) > 1)
                     /\ ((poly c x) = &0)
                     /\ (HD c) > &0 )`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4.ALL_IS_INT_POLY_CMUL",ALL_IS_INT_POLY_CMUL; "Pm_eqn4.IS_INT_POLY_NUKE",IS_INT_POLY_NUKE; "Pm_eqn4.NEGATED_POLY_ROOT",NEGATED_POLY_ROOT; "Pm_eqn4.NEG_N_IS_INT",NEG_N_IS_INT; "Pm_eqn4.NOT_TRANSCENDENTAL_ZERO",NOT_TRANSCENDENTAL_ZERO; "Pm_eqn4.POLY_NUKE_HD_NONZERO",POLY_NUKE_HD_NONZERO; "Pm_eqn4.POLY_NUKE_ROOT",POLY_NUKE_ROOT; "Pm_eqn4.POLY_NUKE_ZERO",POLY_NUKE_ZERO; "Pm_eqn4.SOUP_LEMMA",SOUP_LEMMA] ("@binding:100/e_is_transcendental.ml:776:4:Pm_eqn4.TRANSCENDENTAL_MY_TRANSCENDENTAL:0", {miz|!x. (transcendental x <=>
~(x = &0) /\
~(exists c.
      ALL integer c /\ LENGTH c > 1 /\ poly c x = &0 /\ HD c > &0))
proof
  now [first]
    let x be real;
    thus ~(exists p. ALL integer p /\ ~(poly p = poly []) /\ poly p x = &0)
    ==> ~(x = &0) /\
        ~(exists c.
              ALL integer c /\ LENGTH c > 1 /\ poly c x = &0 /\ HD c > &0)
    proof
      now [first2]
        assume x = &0 [hyp];
        thus exists p. ALL integer p /\ ~(poly p = poly []) /\ poly p x = &0 by ASM_MESON_TAC [transcendental; algebraic; Pm_eqn4.NOT_TRANSCENDENTAL_ZERO], hyp;
      end;
      now [second]
        let c be (real)list;
        assume ALL integer c [hyp2];
        assume LENGTH c > 1 [hyp3];
        assume poly c x = &0 [hyp4];
        assume HD c > &0 [hyp5];
        thus exists p. ALL integer p /\ ~(poly p = poly []) /\ poly p x = &0
        proof
          take c;
        qed by exec_tactic "let l0 =\n  PROVE\n    ((parse_term \"!c . LENGTH c > 1 ==> HD c > &0 ==> ~(poly c = poly [])\"),\n      (then_ LIST_INDUCT_TAC\n         (ASM_MESON_TAC\n            [LENGTH_EQ_NIL;\n            ARITH_RULE (parse_term \"n > 1 ==> ~(n = 0)\");\n            REAL_ARITH (parse_term \"(x:real) > &0 ==> ~(x = &0)\");\n            HD;\n            ALL;\n            POLY_ZERO]))) in\nASM_MESON_TAC [l0; Pm_eqn4.NOT_TRANSCENDENTAL_ZERO]", hyp2, hyp3, hyp4, hyp5;
      end;
      x = &0 \/
      (exists c. ALL integer c /\ LENGTH c > 1 /\ poly c x = &0 /\ HD c > &0)
      ==> (exists p. ALL integer p /\ ~(poly p = poly []) /\ poly p x = &0) [sufficient2] by STRIP_TAC, first2, second;
    qed by exec_tactic "let contra_pos = TAUT (parse_term \"(~X ==> ~Y /\\\\ ~Z) <=> ((Y \\\\/ Z) ==> X)\") in\nONCE_REWRITE_TAC [contra_pos]", sufficient2;
  end;
  now [second2]
    let x be real;
    thus ~(x = &0) /\
    ~(exists c.
          ALL integer c /\ LENGTH c > 1 /\ poly c x = &0 /\ HD c > &0)
    ==> ~(exists p. ALL integer p /\ ~(poly p = poly []) /\ poly p x = &0)
    proof
      now [sufficient4]
        let p be (real)list;
        assume ALL integer p [hyp6];
        assume ~(poly p = poly []) [hyp7];
        assume poly p x = &0 [hyp8];
        assume ~(x = &0) [hyp9];
        thus exists c. ALL integer c /\ LENGTH c > 1 /\ poly c x = &0 /\ HD c > &0
        proof
          take if &0 <= HD (poly_nuk p) then poly_nuk p else -- &1 ## poly_nuk p;
          cases;
          suppose &0 <= HD (poly_nuk p) [case_hyp];
          qed by exec_tactic "let l2 =\n  REAL_ARITH (parse_term \"!(x:real). (&0 <= x) /\\\\ ~(x = &0) ==> x > &0\") in\nlet l3 =\n  PROVE\n    ((parse_term \"! c p. LENGTH (c ## p) =  LENGTH p\"),\n      (then_ (then_ STRIP_TAC LIST_INDUCT_TAC)\n         (ASM_SIMP_TAC [poly_cmul; LENGTH]))) in\nlet POLY_CMUL_HD =\n  PROVE\n    ((parse_term \"! x p . (~(p = [])) ==> HD (x ## p) = x * (HD p)\"),\n      (then_ (then_ STRIP_TAC LIST_INDUCT_TAC)\n         (SIMP_TAC [NOT_CONS_NIL; poly_cmul; HD]))) in\nASM_MESON_TAC\n  [Pm_eqn4.IS_INT_POLY_NUKE;\n  Pm_eqn4.ALL_IS_INT_POLY_CMUL;\n  Pm_eqn4.NEG_N_IS_INT;\n  l2;\n  Pm_eqn4.POLY_NUKE_HD_NONZERO;\n  Pm_eqn4.NEGATED_POLY_ROOT;\n  Pm_eqn4.SOUP_LEMMA;\n  l3;\n  Pm_eqn4.POLY_NUKE_ROOT;\n  Pm_eqn4.POLY_NUKE_ZERO;\n  POLY_CMUL_HD;\n  REAL_ARITH (parse_term \"~(&0 <= (x:real)) <=> ((-- &1) * x) > &0\")]", hyp6, hyp7, hyp8, hyp9, case_hyp;
          suppose ~(&0 <= HD (poly_nuk p)) [case_hyp2];
          qed by exec_tactic "let l2 =\n  REAL_ARITH (parse_term \"!(x:real). (&0 <= x) /\\\\ ~(x = &0) ==> x > &0\") in\nlet l3 =\n  PROVE\n    ((parse_term \"! c p. LENGTH (c ## p) =  LENGTH p\"),\n      (then_ (then_ STRIP_TAC LIST_INDUCT_TAC)\n         (ASM_SIMP_TAC [poly_cmul; LENGTH]))) in\nlet POLY_CMUL_HD =\n  PROVE\n    ((parse_term \"! x p . (~(p = [])) ==> HD (x ## p) = x * (HD p)\"),\n      (then_ (then_ STRIP_TAC LIST_INDUCT_TAC)\n         (SIMP_TAC [NOT_CONS_NIL; poly_cmul; HD]))) in\nASM_MESON_TAC\n  [Pm_eqn4.IS_INT_POLY_NUKE;\n  Pm_eqn4.ALL_IS_INT_POLY_CMUL;\n  Pm_eqn4.NEG_N_IS_INT;\n  l2;\n  Pm_eqn4.POLY_NUKE_HD_NONZERO;\n  Pm_eqn4.NEGATED_POLY_ROOT;\n  Pm_eqn4.SOUP_LEMMA;\n  l3;\n  Pm_eqn4.POLY_NUKE_ROOT;\n  Pm_eqn4.POLY_NUKE_ZERO;\n  POLY_CMUL_HD;\n  REAL_ARITH (parse_term \"~(&0 <= (x:real)) <=> ((-- &1) * x) > &0\")]", hyp6, hyp7, hyp8, hyp9, case_hyp2;
        end;
      end;
      (exists p. ALL integer p /\ ~(poly p = poly []) /\ poly p x = &0)
      ==> ~(x = &0)
      ==> (exists c.
               ALL integer c /\ LENGTH c > 1 /\ poly c x = &0 /\ HD c > &0) [sufficient3] by then_ STRIP_TAC STRIP_TAC, sufficient4;
    qed by exec_tactic "let contra_pos2 =\n  TAUT (parse_term \"((~X /\\\\ ~Y) ==> ~Z) <=> (Z ==> ~X ==> Y)\") in\nREWRITE_TAC [contra_pos2]", sufficient3;
  end;
  forall x.
      ~(exists p. ALL integer p /\ ~(poly p = poly []) /\ poly p x = &0) <=>
      ~(x = &0) /\
      ~(exists c.
            ALL integer c /\ LENGTH c > 1 /\ poly c x = &0 /\ HD c > &0) [sufficient] by then_ STRIP_TAC EQ_TAC, first, second2;
qed by REWRITE_TAC [transcendental; algebraic], sufficient;
|miz}))
)

let E_TRANSCENDENTAL_EQUIV = PROVE(
    `(transcendental (exp (&1))) <=>
     (~ ? c.  (ALL integer c)
           /\ ((LENGTH c) > 1)
           /\ ((poly c (exp (&1))) = &0)
           /\ (HD c) > &0 )`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4.TRANSCENDENTAL_MY_TRANSCENDENTAL",TRANSCENDENTAL_MY_TRANSCENDENTAL] ("@binding:100/e_is_transcendental.ml:818:4:Pm_eqn4.E_TRANSCENDENTAL_EQUIV:0", {miz|(transcendental:real->bool)
((exp:real->real) ((real_of_num:num->real)1)) =
~(?(c:(real)list).
      (ALL:(real->bool)->(real)list->bool) (integer:real->bool)
      (c:(real)list) /\
      (LENGTH:(real)list->num) (c:(real)list) > 1 /\
      (poly:(real)list->real->real) (c:(real)list)
      ((exp:real->real) ((real_of_num:num->real)1)) =
      (real_of_num:num->real)0 /\
      (real_gt:real->real->bool) ((HD:(real)list->real) (c:(real)list))
      ((real_of_num:num->real)0)) [1] by MESON_TAC
  [Pm_eqn4.TRANSCENDENTAL_MY_TRANSCENDENTAL;
  REAL_EXP_POS_LT;
  REAL_ARITH (parse_term "&0 < (x:real) ==> ~(&0 = x)")];
|miz}))
)

(* TBD mentionedin paper *)
let PLANETMATH_EQN_4 =  PROVE(
    `(~ (transcendental (exp (&1)))) ==> ? c .
          ((ALL integer c) /\ ((LENGTH c) > 1) /\ ((EL 0 c) > &0) /\ (! f .((LHS c f) = (RHS c f))))`,
     (Miz3_inline.tactic ~facts:["Pm_eqn4.E_POW_N",E_POW_N; "Pm_eqn4.E_TRANSCENDENTAL_EQUIV",E_TRANSCENDENTAL_EQUIV; "Pm_eqn4.LHS",LHS; "Pm_eqn4.PLANETMATH_EQN_3",PLANETMATH_EQN_3; "Pm_eqn4.RHS",RHS] ("@binding:100/e_is_transcendental.ml:829:4:Pm_eqn4.PLANETMATH_EQN_4:0", {miz|~(transcendental:real->bool)
 ((exp:real->real) ((real_of_num:num->real)1))
==> (?(c:(real)list).
         (ALL:(real->bool)->(real)list->bool) (integer:real->bool)
         (c:(real)list) /\
         (LENGTH:(real)list->num) (c:(real)list) > 1 /\
         (real_gt:real->real->bool)
         ((EL:num->(real)list->real) 0 (c:(real)list))
         ((real_of_num:num->real)0) /\
         (!(f:(real)list).
              (LHS:(real)list->(real)list->real) (c:(real)list)
              (f:(real)list) =
              (RHS:(real)list->(real)list->real) (c:(real)list)
              (f:(real)list))) [1]
proof
  !(c:(real)list).
      (real_gt:real->real->bool) ((HD:(real)list->real) (c:(real)list))
      ((real_of_num:num->real)0)
      ==> (poly:(real)list->real->real) (c:(real)list)
          ((exp:real->real) ((real_of_num:num->real)1)) =
          (real_of_num:num->real)0
      ==> (LENGTH:(real)list->num) (c:(real)list) > 1
      ==> (ALL:(real->bool)->(real)list->bool) (integer:real->bool)
          (c:(real)list)
      ==> (?(c:(real)list).
               (ALL:(real->bool)->(real)list->bool)
               (integer:real->bool)
               (c:(real)list) /\
               (LENGTH:(real)list->num) (c:(real)list) > 1 /\
               (real_gt:real->real->bool)
               ((EL:num->(real)list->real) 0 (c:(real)list))
               ((real_of_num:num->real)0) /\
               (!(f:(real)list).
                    (sum:(num->bool)->(num->real)->real)
                    (0..
                     (PRE:num->num)
                     ((LENGTH:(real)list->num) (c:(real)list)))
                    (\(i:num).
                         (real_mul:real->real->real)
                         ((EL:num->(real)list->real) (i:num)
                         (c:(real)list))
                         ((poly:(real)list->real->real)
                          ((SOD:(real)list->(real)list) (f:(real)list))
                         ((real_of_num:num->real)(i:num)))) =
                    (real_neg:real->real)
                    ((sum:(num->bool)->(num->real)->real)
                     (1..
                      (PRE:num->num)
                      ((LENGTH:(real)list->num) (c:(real)list)))
                    (\(i:num).
                         (real_mul:real->real->real)
                         ((real_of_num:num->real)(i:num))
                         ((real_mul:real->real->real)
                          ((EL:num->(real)list->real) (i:num)
                          (c:(real)list))
                         ((real_mul:real->real->real)
                          ((exp:real->real)
                          ((real_sub:real->real->real)
                           ((real_of_num:num->real)(i:num))
                          ((xi:real->(real)list->real)
                           ((real_of_num:num->real)(i:num))
                          (f:(real)list))))
                         ((poly:(real)list->real->real) (f:(real)list)
                         ((xi:real->(real)list->real)
                          ((real_of_num:num->real)(i:num))
                         (f:(real)list))))))))) [2]
  proof
    let c be (real)list;
    assume (real_gt:real->real->bool)
           ((HD:(real)list->real) (c:(real)list))
           ((real_of_num:num->real)0) [3];
    assume (poly:(real)list->real->real) (c:(real)list)
           ((exp:real->real) ((real_of_num:num->real)1)) =
           (real_of_num:num->real)0 [4];
    assume (LENGTH:(real)list->num) (c:(real)list) > 1 [5];
    assume (ALL:(real->bool)->(real)list->bool) (integer:real->bool)
           (c:(real)list) [6];
    !(f:(real)list).
    (real_mul:real->real->real)
    ((poly:(real)list->real->real)
    ((SOD:(real)list->(real)list) (f:(real)list))
    ((real_of_num:num->real)0))
    ((real_of_num:num->real)0) =
    (real_of_num:num->real)0 [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REAL_ARITH_TAC),6,5,4,3;
    !(f:(real)list).
    (real_mul:real->real->real)
    ((poly:(real)list->real->real)
    ((SOD:(real)list->(real)list) (f:(real)list))
    ((real_of_num:num->real)0))
    ((poly:(real)list->real->real) (c:(real)list)
    ((exp:real->real) ((real_of_num:num->real)1))) =
    (real_of_num:num->real)0 [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC []),6,5,4,3,7;
    !(f:(real)list).
    (real_mul:real->real->real)
    ((poly:(real)list->real->real)
    ((SOD:(real)list->(real)list) (f:(real)list))
    ((real_of_num:num->real)0))
    ((sum:(num->bool)->(num->real)->real)
    (0..(PRE:num->num) ((LENGTH:(real)list->num) (c:(real)list)))
    (\(x:num).
    (real_mul:real->real->real)
    ((EL:num->(real)list->real) (x:num) (c:(real)list))
    ((real_pow:real->num->real)
    ((exp:real->real) ((real_of_num:num->real)1))
    (x:num)))) =
    (real_of_num:num->real)0 [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (exec_tactic "let lem0001 = ASSUME (parse_term \"LENGTH (c:(real)list) > 1\") in\nlet lem0002 =\n  MATCH_MP (ARITH_RULE (parse_term \"(x:num) > 1 ==> ~(x=0)\")) lem0001 in\nlet lem0003 = REWRITE_RULE [LENGTH_EQ_NIL] lem0002 in\nlet lem0004 = MATCH_MP POLY_SUM_EQUIV lem0003 in\nONCE_REWRITE_TAC [GSYM lem0004]"),6,5,4,3,8;
    !(f:(real)list).
    (real_mul:real->real->real)
    ((poly:(real)list->real->real)
    ((SOD:(real)list->(real)list) (f:(real)list))
    ((real_of_num:num->real)0))
    ((sum:(num->bool)->(num->real)->real)
    (0..(PRE:num->num) ((LENGTH:(real)list->num) (c:(real)list)))
    (\(x:num).
    (real_mul:real->real->real)
    ((EL:num->(real)list->real) (x:num) (c:(real)list))
    ((exp:real->real) ((real_of_num:num->real)(x:num))))) =
    (real_of_num:num->real)0 [10]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM Pm_eqn4.E_POW_N]),6,5,4,3,9;
    !(f:(real)list).
    (sum:(num->bool)->(num->real)->real)
    (0..(PRE:num->num) ((LENGTH:(real)list->num) (c:(real)list)))
    (\(x:num).
    (real_mul:real->real->real)
    ((poly:(real)list->real->real)
    ((SOD:(real)list->(real)list) (f:(real)list))
    ((real_of_num:num->real)0))
    ((real_mul:real->real->real)
    ((EL:num->(real)list->real) (x:num) (c:(real)list))
    ((exp:real->real) ((real_of_num:num->real)(x:num))))) =
    (real_of_num:num->real)0 [11]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (exec_tactic "let SUM_LMUL_NUMSEG =\n  GEN_ALL\n    (ISPECL\n       [parse_term \"f:num->real\"; parse_term \"c:real\"; parse_term \"n..m\"]\n       SUM_LMUL) in\nONCE_REWRITE_TAC [SUM_LMUL_NUMSEG]"),6,5,4,3,10;
    !(f:(real)list).
    (sum:(num->bool)->(num->real)->real)
    (0..(PRE:num->num) ((LENGTH:(real)list->num) (c:(real)list)))
    (\(x:num).
    (real_mul:real->real->real)
    ((EL:num->(real)list->real) (x:num) (c:(real)list))
    ((real_mul:real->real->real)
    ((poly:(real)list->real->real)
     ((SOD:(real)list->(real)list) (f:(real)list))
    ((real_of_num:num->real)0))
    ((exp:real->real) ((real_of_num:num->real)(x:num))))) =
    (real_of_num:num->real)0 [12]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_ARITH (parse_term "(A:real) * B * C = B * A * C")]),6,5,4,3,11;
    !(f:(real)list).
    (real_add:real->real->real)
    ((sum:(num->bool)->(num->real)->real) (0..0)
    (\(x:num).
    (real_mul:real->real->real)
    ((EL:num->(real)list->real) (x:num) (c:(real)list))
    ((real_mul:real->real->real)
    ((poly:(real)list->real->real)
     ((SOD:(real)list->(real)list) (f:(real)list))
    ((real_of_num:num->real)0))
    ((exp:real->real) ((real_of_num:num->real)(x:num))))))
    ((sum:(num->bool)->(num->real)->real)
    (1..(PRE:num->num) ((LENGTH:(real)list->num) (c:(real)list)))
    (\(n:num).
    (real_mul:real->real->real)
    ((EL:num->(real)list->real) (n:num) (c:(real)list))
    ((real_mul:real->real->real)
    ((poly:(real)list->real->real)
     ((SOD:(real)list->(real)list) (f:(real)list))
    ((real_of_num:num->real)0))
    ((exp:real->real) ((real_of_num:num->real)(n:num)))))) =
    (real_of_num:num->real)0 [13]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (exec_tactic "let lem100 =\n  SIMP_RULE\n    [ARITH_RULE (parse_term \"!n.0 <= n\");\n    ARITH_RULE (parse_term \"(0:num) + 1 = 1\")]\n    (ISPECL\n       [parse_term \"f:num->real\";\n       parse_term \"0\";\n       parse_term \"0\";\n       parse_term \"PRE (LENGTH (c:(real)list))\"] SUM_COMBINE_R) in\nONCE_REWRITE_TAC [lem100]"),6,5,4,3,12;
    !(f:(real)list).
    (real_add:real->real->real)
    ((sum:(num->bool)->(num->real)->real)
    (1..(PRE:num->num) ((LENGTH:(real)list->num) (c:(real)list)))
    (\(n:num).
    (real_mul:real->real->real)
    ((EL:num->(real)list->real) (n:num) (c:(real)list))
    ((real_mul:real->real->real)
    ((poly:(real)list->real->real)
     ((SOD:(real)list->(real)list) (f:(real)list))
    ((real_of_num:num->real)0))
    ((exp:real->real) ((real_of_num:num->real)(n:num))))))
    ((sum:(num->bool)->(num->real)->real) (0..0)
    (\(x:num).
    (real_mul:real->real->real)
    ((EL:num->(real)list->real) (x:num) (c:(real)list))
    ((real_mul:real->real->real)
    ((poly:(real)list->real->real)
     ((SOD:(real)list->(real)list) (f:(real)list))
    ((real_of_num:num->real)0))
    ((exp:real->real) ((real_of_num:num->real)(x:num)))))) =
    (real_of_num:num->real)0 [14]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_ADD_AC]),6,5,4,3,13;
    !(f:(real)list).
    (real_add:real->real->real)
    ((sum:(num->bool)->(num->real)->real)
    (1..(PRE:num->num) ((LENGTH:(real)list->num) (c:(real)list)))
    (\(n:num).
    (real_mul:real->real->real)
    ((EL:num->(real)list->real) (n:num) (c:(real)list))
    ((real_mul:real->real->real)
    ((poly:(real)list->real->real)
     ((SOD:(real)list->(real)list) (f:(real)list))
    ((real_of_num:num->real)0))
    ((exp:real->real) ((real_of_num:num->real)(n:num))))))
    ((sum:(num->bool)->(num->real)->real) {0}
    (\(x:num).
    (real_mul:real->real->real)
    ((EL:num->(real)list->real) (x:num) (c:(real)list))
    ((real_mul:real->real->real)
    ((poly:(real)list->real->real)
     ((SOD:(real)list->(real)list) (f:(real)list))
    ((real_of_num:num->real)0))
    ((exp:real->real) ((real_of_num:num->real)(x:num)))))) =
    (real_of_num:num->real)0 [15]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM (NUMSEG_CONV (parse_term "0..0"))]),6,5,4,3,14;
    !(f:(real)list).
    (real_add:real->real->real)
    ((sum:(num->bool)->(num->real)->real)
    (1..(PRE:num->num) ((LENGTH:(real)list->num) (c:(real)list)))
    (\(n:num).
    (real_mul:real->real->real)
    ((EL:num->(real)list->real) (n:num) (c:(real)list))
    ((real_mul:real->real->real)
    ((poly:(real)list->real->real)
     ((SOD:(real)list->(real)list) (f:(real)list))
    ((real_of_num:num->real)0))
    ((exp:real->real) ((real_of_num:num->real)(n:num))))))
    ((\(x:num).
    (real_mul:real->real->real)
    ((EL:num->(real)list->real) (x:num) (c:(real)list))
    ((real_mul:real->real->real)
     ((poly:(real)list->real->real)
      ((SOD:(real)list->(real)list) (f:(real)list))
     ((real_of_num:num->real)0))
    ((exp:real->real) ((real_of_num:num->real)(x:num)))))
    0) =
    (real_of_num:num->real)0 [16] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [GSYM
     (ISPEC (parse_term "\\x.(EL x c) * (poly (SOD f) (&0)) * exp (&x)")
        SUM_SING)])),6,5,4,3,15;
    !(f:(real)list).
    (real_add:real->real->real)
    ((sum:(num->bool)->(num->real)->real)
    (1..(PRE:num->num) ((LENGTH:(real)list->num) (c:(real)list)))
    (\(n:num).
    (real_mul:real->real->real)
    ((EL:num->(real)list->real) (n:num) (c:(real)list))
    ((real_mul:real->real->real)
    ((poly:(real)list->real->real)
     ((SOD:(real)list->(real)list) (f:(real)list))
    ((real_of_num:num->real)0))
    ((exp:real->real) ((real_of_num:num->real)(n:num))))))
    ((real_mul:real->real->real)
    ((EL:num->(real)list->real) 0 (c:(real)list))
    ((real_mul:real->real->real)
    ((poly:(real)list->real->real)
    ((SOD:(real)list->(real)list) (f:(real)list))
    ((real_of_num:num->real)0))
    ((exp:real->real) ((real_of_num:num->real)0)))) =
    (real_of_num:num->real)0 [17]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [GSYM
     (BETA_CONV
        (parse_term "(\\x.(EL x c) * (poly (SOD f) (&0)) * exp (&x)) (0)"))]),6,5,4,3,16;
    !(f:(real)list).
    (real_add:real->real->real)
    ((sum:(num->bool)->(num->real)->real)
    (1..(PRE:num->num) ((LENGTH:(real)list->num) (c:(real)list)))
    (\(n:num).
    (real_mul:real->real->real)
    ((EL:num->(real)list->real) (n:num) (c:(real)list))
    ((real_mul:real->real->real)
    ((poly:(real)list->real->real)
     ((SOD:(real)list->(real)list) (f:(real)list))
    ((real_of_num:num->real)0))
    ((exp:real->real) ((real_of_num:num->real)(n:num))))))
    ((real_mul:real->real->real)
    ((EL:num->(real)list->real) 0 (c:(real)list))
    ((real_mul:real->real->real)
    ((poly:(real)list->real->real)
    ((SOD:(real)list->(real)list) (f:(real)list))
    ((real_of_num:num->real)0))
    ((real_of_num:num->real)1))) =
    (real_of_num:num->real)0 [18]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM REAL_EXP_0]),6,5,4,3,17;
    !(f:(real)list).
    (real_add:real->real->real)
    ((sum:(num->bool)->(num->real)->real)
    (1..(PRE:num->num) ((LENGTH:(real)list->num) (c:(real)list)))
    (\(n:num).
    (real_mul:real->real->real)
    ((EL:num->(real)list->real) (n:num) (c:(real)list))
    ((real_mul:real->real->real)
    ((poly:(real)list->real->real)
     ((SOD:(real)list->(real)list) (f:(real)list))
    ((real_of_num:num->real)0))
    ((exp:real->real) ((real_of_num:num->real)(n:num))))))
    ((real_mul:real->real->real)
    ((EL:num->(real)list->real) 0 (c:(real)list))
    ((poly:(real)list->real->real)
    ((SOD:(real)list->(real)list) (f:(real)list))
    ((real_of_num:num->real)0))) =
    (real_of_num:num->real)0 [19]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [REAL_ARITH
     (parse_term
        "(EL 0 c) * (poly (SOD f) (&0))  = (EL 0 c) * (poly (SOD f) (&0)) * (&1)")]),6,5,4,3,18;
    !(f:(real)list).
    (real_add:real->real->real)
    ((sum:(num->bool)->(num->real)->real)
    (1..(PRE:num->num) ((LENGTH:(real)list->num) (c:(real)list)))
    (\(n:num).
    (real_mul:real->real->real)
    ((EL:num->(real)list->real) (n:num) (c:(real)list))
    ((real_add:real->real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_mul:real->real->real)
     ((exp:real->real)
     ((real_sub:real->real->real) ((real_of_num:num->real)(n:num))
     ((xi:real->(real)list->real) ((real_of_num:num->real)(n:num))
     (f:(real)list))))
    ((poly:(real)list->real->real) (f:(real)list)
    ((xi:real->(real)list->real) ((real_of_num:num->real)(n:num))
    (f:(real)list)))))
    ((real_sub:real->real->real)
    ((real_mul:real->real->real)
     ((poly:(real)list->real->real)
      ((SOD:(real)list->(real)list) (f:(real)list))
     ((real_of_num:num->real)0))
    ((exp:real->real) ((real_of_num:num->real)(n:num))))
    ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_mul:real->real->real)
    ((exp:real->real)
    ((real_sub:real->real->real) ((real_of_num:num->real)(n:num))
    ((xi:real->(real)list->real) ((real_of_num:num->real)(n:num))
    (f:(real)list))))
    ((poly:(real)list->real->real) (f:(real)list)
    ((xi:real->(real)list->real) ((real_of_num:num->real)(n:num))
    (f:(real)list)))))))))
    ((real_mul:real->real->real)
    ((EL:num->(real)list->real) 0 (c:(real)list))
    ((poly:(real)list->real->real)
    ((SOD:(real)list->(real)list) (f:(real)list))
    ((real_of_num:num->real)0))) =
    (real_of_num:num->real)0 [20]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_ARITH (parse_term "(A:real) + B - A = B")]),6,5,4,3,19;
    !(f:(real)list).
    (real_add:real->real->real)
    ((sum:(num->bool)->(num->real)->real)
    (1..(PRE:num->num) ((LENGTH:(real)list->num) (c:(real)list)))
    (\(n:num).
    (real_mul:real->real->real)
    ((EL:num->(real)list->real) (n:num) (c:(real)list))
    ((real_add:real->real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_mul:real->real->real)
     ((exp:real->real)
     ((real_sub:real->real->real) ((real_of_num:num->real)(n:num))
     ((xi:real->(real)list->real) ((real_of_num:num->real)(n:num))
     (f:(real)list))))
    ((poly:(real)list->real->real) (f:(real)list)
    ((xi:real->(real)list->real) ((real_of_num:num->real)(n:num))
    (f:(real)list)))))
    ((poly:(real)list->real->real)
    ((SOD:(real)list->(real)list) (f:(real)list))
    ((real_of_num:num->real)(n:num))))))
    ((real_mul:real->real->real)
    ((EL:num->(real)list->real) 0 (c:(real)list))
    ((poly:(real)list->real->real)
    ((SOD:(real)list->(real)list) (f:(real)list))
    ((real_of_num:num->real)0))) =
    (real_of_num:num->real)0 [21]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (exec_tactic "let lem0 = REAL_ARITH (parse_term \"(x:real) =  x * (&1) - (&0) * y\") in\nlet lem1 = GEN_ALL (ONCE_REWRITE_RULE [GSYM REAL_EXP_0] lem0) in\nlet lem2 =\n  SPECL\n    [parse_term \"poly (SOD f) (&0)\";\n    parse_term \" exp (&0 - xi (&0) f) * poly f (xi (&0) f)\"] lem1 in\nlet PLANETMATH_EQN_3_TWEAKED =\n  REWRITE_RULE [REAL_ARITH (parse_term \"((A:real) = B+C) <=> (B = A -C)\")]\n    Pm_eqn4.PLANETMATH_EQN_3 in\nlet lem21 = GEN (parse_term \"nu:num\") (SPEC_ALL PLANETMATH_EQN_3_TWEAKED) in\nlet lem3 = CONJ lem21 lem2 in\nlet NUM_CASES_LEMMA =\n  PROVE\n    ((parse_term \" !P .((! n .(0 < n) ==> (P n)) /\\\\ (P 0) ==> ! n . P n)\"),\n      (then_\n         (then_\n            (then_\n               (then_ (REPEAT STRIP_TAC)\n                  (SPEC_TAC ((parse_term \"n:num\"), (parse_term \"n:num\"))))\n               INDUCT_TAC) (ASM_SIMP_TAC []))\n         (ASM_SIMP_TAC [ARITH_RULE (parse_term \"0 < (SUC n)\")]))) in\nlet lem4 =\n  SPEC\n    (parse_term\n       \"(\\\\nu.poly (SOD f) (&nu) = poly (SOD f) (&0) * exp (&nu) - &nu * (exp ((&nu) - xi (&nu) f)) * poly f (xi (&nu) f))\")\n    NUM_CASES_LEMMA in\nlet lem5 = BETA_RULE lem4 in\nlet lem6 = MP lem5 lem3 in\nCONV_TAC\n  ((o) ((o) ((o) ((o) RAND_CONV ABS_CONV) RATOR_CONV) RAND_CONV) RATOR_CONV\n     (PURE_ONCE_REWRITE_CONV [lem6]))"),6,5,4,3,20;
    !(f:(real)list).
    (real_add:real->real->real)
    ((sum:(num->bool)->(num->real)->real)
    (1..(PRE:num->num) ((LENGTH:(real)list->num) (c:(real)list)))
    (\(n:num).
    (real_add:real->real->real)
    ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
    ((real_mul:real->real->real)
    ((EL:num->(real)list->real) (n:num) (c:(real)list))
    ((real_mul:real->real->real)
    ((exp:real->real)
    ((real_sub:real->real->real) ((real_of_num:num->real)(n:num))
    ((xi:real->(real)list->real) ((real_of_num:num->real)(n:num))
    (f:(real)list))))
    ((poly:(real)list->real->real) (f:(real)list)
    ((xi:real->(real)list->real) ((real_of_num:num->real)(n:num))
    (f:(real)list))))))
    ((real_mul:real->real->real)
    ((EL:num->(real)list->real) (n:num) (c:(real)list))
    ((poly:(real)list->real->real)
    ((SOD:(real)list->(real)list) (f:(real)list))
    ((real_of_num:num->real)(n:num))))))
    ((real_mul:real->real->real)
    ((EL:num->(real)list->real) 0 (c:(real)list))
    ((poly:(real)list->real->real)
    ((SOD:(real)list->(real)list) (f:(real)list))
    ((real_of_num:num->real)0))) =
    (real_of_num:num->real)0 [22]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (exec_tactic "let lem001 =\n  REAL_ARITH\n    (parse_term \"((A:real) * B * C * D + B * E) = (B * (A * C * D + E))\") in\nONCE_REWRITE_TAC [lem001]"),6,5,4,3,21;
    !(f:(real)list).
    (real_add:real->real->real)
    ((sum:(num->bool)->(num->real)->real)
    (1..(PRE:num->num) ((LENGTH:(real)list->num) (c:(real)list)))
    (\(n:num).
    (real_add:real->real->real)
    ((\(i:num).
         (real_mul:real->real->real) ((real_of_num:num->real)(i:num))
         ((real_mul:real->real->real)
          ((EL:num->(real)list->real) (i:num) (c:(real)list))
         ((real_mul:real->real->real)
          ((exp:real->real)
          ((real_sub:real->real->real) ((real_of_num:num->real)(i:num))
          ((xi:real->(real)list->real) ((real_of_num:num->real)(i:num))
          (f:(real)list))))
         ((poly:(real)list->real->real) (f:(real)list)
         ((xi:real->(real)list->real) ((real_of_num:num->real)(i:num))
         (f:(real)list))))))
    (n:num))
    ((\(i:num).
         (real_mul:real->real->real)
         ((EL:num->(real)list->real) (i:num) (c:(real)list))
         ((poly:(real)list->real->real)
          ((SOD:(real)list->(real)list) (f:(real)list))
         ((real_of_num:num->real)(i:num))))
    (n:num))))
    ((real_mul:real->real->real)
    ((EL:num->(real)list->real) 0 (c:(real)list))
    ((poly:(real)list->real->real)
    ((SOD:(real)list->(real)list) (f:(real)list))
    ((real_of_num:num->real)0))) =
    (real_of_num:num->real)0 [23]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (BETA_TAC)),6,5,4,3,22;
    !(f:(real)list).
    (real_add:real->real->real)
    ((real_add:real->real->real)
    ((sum:(num->bool)->(num->real)->real)
    (1..(PRE:num->num) ((LENGTH:(real)list->num) (c:(real)list)))
    (\(i:num).
    (real_mul:real->real->real) ((real_of_num:num->real)(i:num))
    ((real_mul:real->real->real)
     ((EL:num->(real)list->real) (i:num) (c:(real)list))
    ((real_mul:real->real->real)
     ((exp:real->real)
     ((real_sub:real->real->real) ((real_of_num:num->real)(i:num))
     ((xi:real->(real)list->real) ((real_of_num:num->real)(i:num))
     (f:(real)list))))
    ((poly:(real)list->real->real) (f:(real)list)
    ((xi:real->(real)list->real) ((real_of_num:num->real)(i:num))
    (f:(real)list)))))))
    ((sum:(num->bool)->(num->real)->real)
    (1..(PRE:num->num) ((LENGTH:(real)list->num) (c:(real)list)))
    (\(i:num).
    (real_mul:real->real->real)
    ((EL:num->(real)list->real) (i:num) (c:(real)list))
    ((poly:(real)list->real->real)
    ((SOD:(real)list->(real)list) (f:(real)list))
    ((real_of_num:num->real)(i:num))))))
    ((real_mul:real->real->real)
    ((EL:num->(real)list->real) 0 (c:(real)list))
    ((poly:(real)list->real->real)
    ((SOD:(real)list->(real)list) (f:(real)list))
    ((real_of_num:num->real)0))) =
    (real_of_num:num->real)0 [24]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (exec_tactic "let lem06 =\n  ISPECL\n    [parse_term \"f1:num->real\";\n    parse_term \"f2:num->real\";\n    parse_term \"1\";\n    parse_term \"(PRE (LENGTH (c:(real)list)))\"] SUM_ADD in\nlet new0 =\n  SPECL\n    [parse_term \"f:num->real\";\n    parse_term \"1\";\n    parse_term \"PRE (LENGTH (c:(real)list))\"] PSUM_SUM_NUMSEG in\nlet new1 =\n  SIMP_RULE\n    [ARITH_RULE (parse_term \"~(1 = 0)\");\n    ARITH_RULE (parse_term \"(1 + x) -1 = x\")] new0 in\nlet new2 = ONCE_REWRITE_RULE [new1] lem06 in ONCE_REWRITE_TAC [GSYM new2]"),6,5,4,3,23;
    !(f:(real)list).
    (real_add:real->real->real)
    ((sum:(num->bool)->(num->real)->real)
    (1..(PRE:num->num) ((LENGTH:(real)list->num) (c:(real)list)))
    (\(i:num).
    (real_mul:real->real->real) ((real_of_num:num->real)(i:num))
    ((real_mul:real->real->real)
    ((EL:num->(real)list->real) (i:num) (c:(real)list))
    ((real_mul:real->real->real)
    ((exp:real->real)
    ((real_sub:real->real->real) ((real_of_num:num->real)(i:num))
    ((xi:real->(real)list->real) ((real_of_num:num->real)(i:num))
    (f:(real)list))))
    ((poly:(real)list->real->real) (f:(real)list)
    ((xi:real->(real)list->real) ((real_of_num:num->real)(i:num))
    (f:(real)list)))))))
    ((real_add:real->real->real)
    ((real_mul:real->real->real)
    ((EL:num->(real)list->real) 0 (c:(real)list))
    ((poly:(real)list->real->real)
    ((SOD:(real)list->(real)list) (f:(real)list))
    ((real_of_num:num->real)0)))
    ((sum:(num->bool)->(num->real)->real)
    (1..(PRE:num->num) ((LENGTH:(real)list->num) (c:(real)list)))
    (\(i:num).
    (real_mul:real->real->real)
    ((EL:num->(real)list->real) (i:num) (c:(real)list))
    ((poly:(real)list->real->real)
    ((SOD:(real)list->(real)list) (f:(real)list))
    ((real_of_num:num->real)(i:num)))))) =
    (real_of_num:num->real)0 [25]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_ARITH (parse_term "(A:real) + B + C = (A + C) + B")]),6,5,4,3,24;
    !(f:(real)list).
    (real_add:real->real->real)
    ((sum:(num->bool)->(num->real)->real)
    (1..(PRE:num->num) ((LENGTH:(real)list->num) (c:(real)list)))
    (\(i:num).
    (real_mul:real->real->real) ((real_of_num:num->real)(i:num))
    ((real_mul:real->real->real)
    ((EL:num->(real)list->real) (i:num) (c:(real)list))
    ((real_mul:real->real->real)
    ((exp:real->real)
    ((real_sub:real->real->real) ((real_of_num:num->real)(i:num))
    ((xi:real->(real)list->real) ((real_of_num:num->real)(i:num))
    (f:(real)list))))
    ((poly:(real)list->real->real) (f:(real)list)
    ((xi:real->(real)list->real) ((real_of_num:num->real)(i:num))
    (f:(real)list)))))))
    ((real_add:real->real->real)
    ((real_mul:real->real->real)
    ((EL:num->(real)list->real) 0 (c:(real)list))
    ((poly:(real)list->real->real)
    ((SOD:(real)list->(real)list) (f:(real)list))
    ((real_of_num:num->real)0)))
    ((sum:(num->bool)->(num->real)->real)
    (0 + 1..(PRE:num->num) ((LENGTH:(real)list->num) (c:(real)list)))
    (\(i:num).
    (real_mul:real->real->real)
    ((EL:num->(real)list->real) (i:num) (c:(real)list))
    ((poly:(real)list->real->real)
    ((SOD:(real)list->(real)list) (f:(real)list))
    ((real_of_num:num->real)(i:num)))))) =
    (real_of_num:num->real)0 [26]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [ARITH_RULE (parse_term "0 + 1 = 1")]),6,5,4,3,25;
    (ALL:(real->bool)->(real)list->bool) (integer:real->bool) (c:(real)list) /\
    (LENGTH:(real)list->num) (c:(real)list) > 1 /\
    (real_gt:real->real->bool) ((EL:num->(real)list->real) 0 (c:(real)list))
    ((real_of_num:num->real)0) /\
    (!(f:(real)list).
    (real_add:real->real->real)
    ((sum:(num->bool)->(num->real)->real)
    (1..(PRE:num->num) ((LENGTH:(real)list->num) (c:(real)list)))
    (\(i:num).
    (real_mul:real->real->real) ((real_of_num:num->real)(i:num))
    ((real_mul:real->real->real)
     ((EL:num->(real)list->real) (i:num) (c:(real)list))
    ((real_mul:real->real->real)
     ((exp:real->real)
     ((real_sub:real->real->real) ((real_of_num:num->real)(i:num))
     ((xi:real->(real)list->real) ((real_of_num:num->real)(i:num))
     (f:(real)list))))
    ((poly:(real)list->real->real) (f:(real)list)
    ((xi:real->(real)list->real) ((real_of_num:num->real)(i:num))
    (f:(real)list)))))))
    ((real_add:real->real->real)
    ((\(i:num).
      (real_mul:real->real->real)
      ((EL:num->(real)list->real) (i:num) (c:(real)list))
      ((poly:(real)list->real->real)
       ((SOD:(real)list->(real)list) (f:(real)list))
      ((real_of_num:num->real)(i:num))))
    0)
    ((sum:(num->bool)->(num->real)->real)
    (0 + 1..(PRE:num->num) ((LENGTH:(real)list->num) (c:(real)list)))
    (\(i:num).
    (real_mul:real->real->real)
    ((EL:num->(real)list->real) (i:num) (c:(real)list))
    ((poly:(real)list->real->real)
     ((SOD:(real)list->(real)list) (f:(real)list))
    ((real_of_num:num->real)(i:num)))))) =
    (real_of_num:num->real)0) [27]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (exec_tactic "let foo2 =\n  PROVE\n    ((parse_term \"(HD c) > (real_of_num 0) ==> EL 0 c > &0\"),\n      (SIMP_TAC [EL])) in\nASM_SIMP_TAC [foo2]")),6,5,4,3,26;
    (ALL:(real->bool)->(real)list->bool) (integer:real->bool) (c:(real)list) /\
    (LENGTH:(real)list->num) (c:(real)list) > 1 /\
    (real_gt:real->real->bool) ((EL:num->(real)list->real) 0 (c:(real)list))
    ((real_of_num:num->real)0) /\
    (!(f:(real)list).
    (real_add:real->real->real)
    ((sum:(num->bool)->(num->real)->real)
    (1..(PRE:num->num) ((LENGTH:(real)list->num) (c:(real)list)))
    (\(i:num).
    (real_mul:real->real->real) ((real_of_num:num->real)(i:num))
    ((real_mul:real->real->real)
     ((EL:num->(real)list->real) (i:num) (c:(real)list))
    ((real_mul:real->real->real)
     ((exp:real->real)
     ((real_sub:real->real->real) ((real_of_num:num->real)(i:num))
     ((xi:real->(real)list->real) ((real_of_num:num->real)(i:num))
     (f:(real)list))))
    ((poly:(real)list->real->real) (f:(real)list)
    ((xi:real->(real)list->real) ((real_of_num:num->real)(i:num))
    (f:(real)list)))))))
    ((real_add:real->real->real)
    ((sum:(num->bool)->(num->real)->real) {0}
    (\(i:num).
     (real_mul:real->real->real)
     ((EL:num->(real)list->real) (i:num) (c:(real)list))
     ((poly:(real)list->real->real)
      ((SOD:(real)list->(real)list) (f:(real)list))
     ((real_of_num:num->real)(i:num)))))
    ((sum:(num->bool)->(num->real)->real)
    (0 + 1..(PRE:num->num) ((LENGTH:(real)list->num) (c:(real)list)))
    (\(i:num).
    (real_mul:real->real->real)
    ((EL:num->(real)list->real) (i:num) (c:(real)list))
    ((poly:(real)list->real->real)
     ((SOD:(real)list->(real)list) (f:(real)list))
    ((real_of_num:num->real)(i:num)))))) =
    (real_of_num:num->real)0) [28]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SUM_SING]),6,5,4,3,27;
    (ALL:(real->bool)->(real)list->bool) (integer:real->bool) (c:(real)list) /\
    (LENGTH:(real)list->num) (c:(real)list) > 1 /\
    (real_gt:real->real->bool) ((EL:num->(real)list->real) 0 (c:(real)list))
    ((real_of_num:num->real)0) /\
    (!(f:(real)list).
    (real_add:real->real->real)
    ((sum:(num->bool)->(num->real)->real)
    (1..(PRE:num->num) ((LENGTH:(real)list->num) (c:(real)list)))
    (\(i:num).
    (real_mul:real->real->real) ((real_of_num:num->real)(i:num))
    ((real_mul:real->real->real)
     ((EL:num->(real)list->real) (i:num) (c:(real)list))
    ((real_mul:real->real->real)
     ((exp:real->real)
     ((real_sub:real->real->real) ((real_of_num:num->real)(i:num))
     ((xi:real->(real)list->real) ((real_of_num:num->real)(i:num))
     (f:(real)list))))
    ((poly:(real)list->real->real) (f:(real)list)
    ((xi:real->(real)list->real) ((real_of_num:num->real)(i:num))
    (f:(real)list)))))))
    ((real_add:real->real->real)
    ((sum:(num->bool)->(num->real)->real) (0..0)
    (\(i:num).
     (real_mul:real->real->real)
     ((EL:num->(real)list->real) (i:num) (c:(real)list))
     ((poly:(real)list->real->real)
      ((SOD:(real)list->(real)list) (f:(real)list))
     ((real_of_num:num->real)(i:num)))))
    ((sum:(num->bool)->(num->real)->real)
    (0 + 1..(PRE:num->num) ((LENGTH:(real)list->num) (c:(real)list)))
    (\(i:num).
    (real_mul:real->real->real)
    ((EL:num->(real)list->real) (i:num) (c:(real)list))
    ((poly:(real)list->real->real)
     ((SOD:(real)list->(real)list) (f:(real)list))
    ((real_of_num:num->real)(i:num)))))) =
    (real_of_num:num->real)0) [29]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [NUMSEG_CONV (parse_term "0..0")]),6,5,4,3,28;
    (ALL:(real->bool)->(real)list->bool) (integer:real->bool) (c:(real)list) /\
    (LENGTH:(real)list->num) (c:(real)list) > 1 /\
    (real_gt:real->real->bool) ((EL:num->(real)list->real) 0 (c:(real)list))
    ((real_of_num:num->real)0) /\
    (!(f:(real)list).
    (real_add:real->real->real)
    ((sum:(num->bool)->(num->real)->real)
    (1..(PRE:num->num) ((LENGTH:(real)list->num) (c:(real)list)))
    (\(i:num).
    (real_mul:real->real->real) ((real_of_num:num->real)(i:num))
    ((real_mul:real->real->real)
     ((EL:num->(real)list->real) (i:num) (c:(real)list))
    ((real_mul:real->real->real)
     ((exp:real->real)
     ((real_sub:real->real->real) ((real_of_num:num->real)(i:num))
     ((xi:real->(real)list->real) ((real_of_num:num->real)(i:num))
     (f:(real)list))))
    ((poly:(real)list->real->real) (f:(real)list)
    ((xi:real->(real)list->real) ((real_of_num:num->real)(i:num))
    (f:(real)list)))))))
    ((sum:(num->bool)->(num->real)->real)
    (0..(PRE:num->num) ((LENGTH:(real)list->num) (c:(real)list)))
    (\(i:num).
    (real_mul:real->real->real)
    ((EL:num->(real)list->real) (i:num) (c:(real)list))
    ((poly:(real)list->real->real)
     ((SOD:(real)list->(real)list) (f:(real)list))
    ((real_of_num:num->real)(i:num))))) =
    (real_of_num:num->real)0) [30]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (exec_tactic "let lem01 =\n  SPECL\n    [parse_term \"f:num->real\";\n    parse_term \"0\";\n    parse_term \"0\";\n    parse_term \"PRE (LENGTH (c:(real)list))\"] SUM_COMBINE_R in\nlet lem02 =\n  ARITH_RULE\n    (parse_term \"(0 <= 0 + 1 /\\\\ 0 <= (PRE (LENGTH (c:(real)list))))\") in\nlet lem03 = GSYM (MP lem01 lem02) in ONCE_REWRITE_TAC [lem03]"),6,5,4,3,29;
    (ALL:(real->bool)->(real)list->bool) (integer:real->bool) (c:(real)list) /\
    (LENGTH:(real)list->num) (c:(real)list) > 1 /\
    (real_gt:real->real->bool) ((EL:num->(real)list->real) 0 (c:(real)list))
    ((real_of_num:num->real)0) /\
    (!(f:(real)list).
    (sum:(num->bool)->(num->real)->real)
    (0..(PRE:num->num) ((LENGTH:(real)list->num) (c:(real)list)))
    (\(i:num).
    (real_mul:real->real->real)
    ((EL:num->(real)list->real) (i:num) (c:(real)list))
    ((poly:(real)list->real->real)
     ((SOD:(real)list->(real)list) (f:(real)list))
    ((real_of_num:num->real)(i:num)))) =
    (real_neg:real->real)
    ((sum:(num->bool)->(num->real)->real)
    (1..(PRE:num->num) ((LENGTH:(real)list->num) (c:(real)list)))
    (\(i:num).
    (real_mul:real->real->real) ((real_of_num:num->real)(i:num))
    ((real_mul:real->real->real)
     ((EL:num->(real)list->real) (i:num) (c:(real)list))
    ((real_mul:real->real->real)
     ((exp:real->real)
     ((real_sub:real->real->real) ((real_of_num:num->real)(i:num))
     ((xi:real->(real)list->real) ((real_of_num:num->real)(i:num))
     (f:(real)list))))
    ((poly:(real)list->real->real) (f:(real)list)
    ((xi:real->(real)list->real) ((real_of_num:num->real)(i:num))
    (f:(real)list)))))))) [31]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM REAL_RNEG_UNIQ]),6,5,4,3,30;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "c:(real)list")),6,5,4,3,31;
  (?(c:(real)list).
       (ALL:(real->bool)->(real)list->bool) (integer:real->bool)
       (c:(real)list) /\
       (LENGTH:(real)list->num) (c:(real)list) > 1 /\
       (poly:(real)list->real->real) (c:(real)list)
       ((exp:real->real) ((real_of_num:num->real)1)) =
       (real_of_num:num->real)0 /\
       (real_gt:real->real->bool)
       ((HD:(real)list->real) (c:(real)list))
       ((real_of_num:num->real)0))
  ==> (?(c:(real)list).
           (ALL:(real->bool)->(real)list->bool) (integer:real->bool)
           (c:(real)list) /\
           (LENGTH:(real)list->num) (c:(real)list) > 1 /\
           (real_gt:real->real->bool)
           ((EL:num->(real)list->real) 0 (c:(real)list))
           ((real_of_num:num->real)0) /\
           (!(f:(real)list).
                (sum:(num->bool)->(num->real)->real)
                (0..
                 (PRE:num->num)
                 ((LENGTH:(real)list->num) (c:(real)list)))
                (\(i:num).
                     (real_mul:real->real->real)
                     ((EL:num->(real)list->real) (i:num)
                     (c:(real)list))
                     ((poly:(real)list->real->real)
                      ((SOD:(real)list->(real)list) (f:(real)list))
                     ((real_of_num:num->real)(i:num)))) =
                (real_neg:real->real)
                ((sum:(num->bool)->(num->real)->real)
                 (1..
                  (PRE:num->num)
                  ((LENGTH:(real)list->num) (c:(real)list)))
                (\(i:num).
                     (real_mul:real->real->real)
                     ((real_of_num:num->real)(i:num))
                     ((real_mul:real->real->real)
                      ((EL:num->(real)list->real) (i:num)
                      (c:(real)list))
                     ((real_mul:real->real->real)
                      ((exp:real->real)
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)(i:num))
                      ((xi:real->(real)list->real)
                       ((real_of_num:num->real)(i:num))
                      (f:(real)list))))
                     ((poly:(real)list->real->real) (f:(real)list)
                     ((xi:real->(real)list->real)
                      ((real_of_num:num->real)(i:num))
                     (f:(real)list))))))))) [32]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
  ~ ~(?(c:(real)list).
          (ALL:(real->bool)->(real)list->bool) (integer:real->bool)
          (c:(real)list) /\
          (LENGTH:(real)list->num) (c:(real)list) > 1 /\
          (poly:(real)list->real->real) (c:(real)list)
          ((exp:real->real) ((real_of_num:num->real)1)) =
          (real_of_num:num->real)0 /\
          (real_gt:real->real->bool)
          ((HD:(real)list->real) (c:(real)list))
          ((real_of_num:num->real)0))
  ==> (?(c:(real)list).
           (ALL:(real->bool)->(real)list->bool) (integer:real->bool)
           (c:(real)list) /\
           (LENGTH:(real)list->num) (c:(real)list) > 1 /\
           (real_gt:real->real->bool)
           ((EL:num->(real)list->real) 0 (c:(real)list))
           ((real_of_num:num->real)0) /\
           (!(f:(real)list).
                (LHS:(real)list->(real)list->real) (c:(real)list)
                (f:(real)list) =
                (RHS:(real)list->(real)list->real) (c:(real)list)
                (f:(real)list))) [33]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [Pm_eqn4.LHS; Pm_eqn4.RHS]),32;
qed
  by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [Pm_eqn4.E_TRANSCENDENTAL_EQUIV]),33;
|miz}))
     )

end;;

module Pm_eqn5 = struct

let POLY_MUL_ITER = new_recursive_definition num_RECURSION
    `(poly_mul_iter f 0 = [&1]) /\
     (!n . poly_mul_iter f (SUC n) = (f (SUC n)) ** (poly_mul_iter f n))`

let PLANETMATH_EQN_5 =
    new_definition
      `g n p  = (&1/(&(FACT (p  -1)))) ##
                   ((poly_exp [&0;&1] (p-1)) **
                       (poly_exp (poly_mul_iter (\i.[-- &i; &1]) n) p))`

end;;



module Pm_eqn4_rhs = struct

let ABS_LE_MUL2 = PROVE(
  `!(w:real) x y z. abs(w) <= y /\ abs(x) <= z ==> abs(w * x) <= (y * z)`,
  (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:923:4:Pm_eqn4_rhs.ABS_LE_MUL2:0", {miz|forall w x y z. abs w <= y /\ abs x <= z ==> abs (w * x) <= y * z
proof
  let w x y z be real;
  assume abs w <= y /\ abs x <= z [hyp];
  &0 <= abs w /\ abs w <= y /\ &0 <= abs x /\ abs x <= z [sufficient2] by ASM_REWRITE_TAC [ABS_POS], hyp;
  abs w * abs x <= y * z [sufficient] by MATCH_MP_TAC REAL_LE_MUL2, sufficient2;
qed by REWRITE_TAC [ABS_MUL], sufficient;
|miz})))

let SEPTEMBER_2009_LEMMA = PROVE(
    `!x f n n'.
    (!i.(0 <= i /\ i <= n) ==> (abs (poly (f i) x)) <= &(n')) ==>
    (abs (poly (poly_mul_iter f n) x)) <= (&(n') pow n)`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_rhs.ABS_LE_MUL2",ABS_LE_MUL2] ("@binding:100/e_is_transcendental.ml:929:4:Pm_eqn4_rhs.SEPTEMBER_2009_LEMMA:0", {miz|forall x f n n'.
    (forall i. 0 <= i /\ i <= n ==> abs (poly (f i) x) <= &n')
    ==> abs (poly (poly_mul_iter f n) x) <= &n' pow n
proof
  let x be real;
  let f be num->(real)list;
  forall n'.
      (forall i. 0 <= i /\ i <= 0 ==> abs (poly (f i) x) <= &n')
      ==> abs (poly (poly_mul_iter f 0) x) <= &n' pow 0 [base] by (REWRITE_TAC (Stdlib.(@) [Pm_eqn5.POLY_MUL_ITER; poly; real_pow] rewrites0) THEN REAL_ARITH_TAC);
  now [step]
    let n be num;
    assume forall n'.
        (forall i. 0 <= i /\ i <= n ==> abs (poly (f i) x) <= &n')
        ==> abs (poly (poly_mul_iter f n) x) <= &n' pow n [hyp];
    thus forall n'.
        (forall i. 0 <= i /\ i <= SUC n ==> abs (poly (f i) x) <= &n')
        ==> abs (poly (poly_mul_iter f (SUC n)) x) <= &n' pow SUC n
    proof
      let n' be num;
      assume forall i. 0 <= i /\ i <= SUC n ==> abs (poly (f i) x) <= &n' [hyp2];
      abs (poly (f (SUC n)) x) <= &n' /\
      abs (poly (poly_mul_iter f n) x) <= &n' pow n [sufficient2] by exec_tactic "let lem0 =\n  ASSUME\n    (parse_term \"!i. 0 <= i /\\\\ i <= SUC n ==> abs (poly (f i) x) <= &n'\") in\nlet lem1 = SPEC (parse_term \"SUC n\") lem0 in\nlet lem2 =\n  SIMP_RULE [ARITH_RULE (parse_term \"0 <= SUC n /\\\\ SUC n <= SUC n\")] lem1 in\nlet lem3 =\n  PROVE\n    ((parse_term\n        \"(!i:num.(P0 i) ==> (P1 i)) ==> (!i:num.((P1 i) ==> (Q i))) ==> (!i:num.((P0 i) ==> (Q i)))\"),\n      (MESON_TAC [])) in\nlet lem4 =\n  ARITH_RULE\n    (parse_term \"!i.(0 <= i /\\\\ i <= n) ==> (0 <= i /\\\\ i <= SUC n)\") in\nlet lem5 = GEN (parse_term \"Q:num->bool\") (MATCH_MP lem3 lem4) in\nlet lem6 =\n  ASSUME\n    (parse_term\n       \"!n'. (!i. 0 <= i /\\\\ i <= n ==> abs (poly (f i) x) <= &n') ==> abs (poly (poly_mul_iter f n) x) <= &n' pow n\") in\nlet lem7 = SPEC (parse_term \"n':num\") lem6 in\nlet lem9 =\n  UNDISCH\n    (BETA_RULE\n       (SPEC (parse_term \"\\\\i. abs (poly (f (i:num)) x) <= &n'\") lem5)) in\nlet lem11 = MP lem7 lem9 in SIMP_TAC [lem2; lem11]", hyp, hyp2;
      abs (poly (f (SUC n)) x * poly (poly_mul_iter f n) x) <=
      &n' * &n' pow n [sufficient] by MATCH_MP_TAC Pm_eqn4_rhs.ABS_LE_MUL2, sufficient2;
    qed by REWRITE_TAC [Pm_eqn5.POLY_MUL_ITER; POLY_MUL; real_pow], sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}))
)
let SEPTEMBER_2009_LEMMA_2 = PROVE(
    `&0 < x /\ x < &n
      ==> (!i. 0 <= i /\ i <= n ==> abs(poly [-- &i; &1] x) <= &n)`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:952:4:Pm_eqn4_rhs.SEPTEMBER_2009_LEMMA_2:0", {miz|parameter x be real;
parameter n be num;
&0 < x /\ x < &n
==> (forall i. 0 <= i /\ i <= n ==> abs (poly [-- &i; &1] x) <= &n)
proof
  &0 < x /\ x < &n
  ==> (forall i. &0 <= &i /\ &i <= &n ==> abs (poly [-- &i; &1] x) <= &n) [sufficient]
  proof
    assume &0 < x /\ x < &n [hyp];
    let i be num;
    assume &0 <= &i /\ &i <= &n [hyp2];
    (if &i <= x then -- &i + x else --(-- &i + x)) <= &n [sufficient3]
    proof
      cases;
      suppose &i <= x [case_hyp];
        -- &i + x <= &n [sufficient4] by (REWRITE_TAC [REAL_ARITH `-- &i + (x:real) =  x - &i `] THEN ASM_REAL_ARITH_TAC), hyp, hyp2, case_hyp;
      qed by ASM_SIMP_TAC [], hyp, hyp2, case_hyp, sufficient4;
      suppose ~(&i <= x) [case_hyp2];
        --(-- &i + x) <= &n [sufficient5] by (REWRITE_TAC [REAL_ARITH `--(-- &i + (x:real)) =  &i - x `] THEN ASM_REAL_ARITH_TAC), hyp, hyp2, case_hyp2;
      qed by ASM_SIMP_TAC [], hyp, hyp2, case_hyp2, sufficient5;
    end;
    abs (-- &i + x) <= &n [sufficient2] by REWRITE_TAC
      [REAL_ARITH `&0 <= -- &i + (x:real) <=>  &i <= x`; real_abs], sufficient3;
  qed by REWRITE_TAC (Stdlib.(@) [poly] rewrites0), sufficient2;
qed by REWRITE_TAC [GSYM REAL_LE], sufficient;
|miz}))
)

let FACT_DIV_LCANCELS = PROVE(
    `!n x.  &(FACT n) * x / &(FACT n)  = x`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:967:4:Pm_eqn4_rhs.FACT_DIV_LCANCELS:0", {miz|forall n x. &(FACT n) * x / &(FACT n) = x by exec_tactic "let lem0 = SPECL [parse_term \"0\"; parse_term \"FACT n\"] REAL_OF_NUM_LT in\nlet lem1 = ONCE_REWRITE_RULE [GSYM lem0] FACT_LT in\nlet lem2 =\n  SPECL [parse_term \"x:real\"; parse_term \"(&(FACT n)):real\"] REAL_DIV_LMUL in\nlet lem3 = REAL_ARITH (parse_term \"!x:real. &0 < x ==> ~(x = &0)\") in\nlet lem4 = MATCH_MP lem3 (SPEC_ALL lem1) in\nACCEPT_TAC (GEN_ALL (MP lem2 lem4))";
|miz}))
)
let NOVEMBER_LEMMA_1 = PROVE(
    `p > 1 ==>
      &0 < x /\ x < &n ==>
       (abs(poly (g n p) x)) <=
           (&1/(&(FACT (p  -1)))) * ((&n) pow (p - 1)) * ((&n pow n) pow p)`,
   (Miz3_inline.tactic ~facts:["Pm_eqn4_rhs.FACT_DIV_LCANCELS",FACT_DIV_LCANCELS; "Pm_eqn4_rhs.SEPTEMBER_2009_LEMMA",SEPTEMBER_2009_LEMMA; "Pm_eqn4_rhs.SEPTEMBER_2009_LEMMA_2",SEPTEMBER_2009_LEMMA_2] ("@binding:100/e_is_transcendental.ml:976:4:Pm_eqn4_rhs.NOVEMBER_LEMMA_1:0", {miz|parameter x be real;
parameter n p be num;
p > 1
==> &0 < x /\ x < &n
==> abs (poly (g n p) x) <=
    &1 / &(FACT (p - 1)) * &n pow (p - 1) * &n pow n pow p
proof
  assume p > 1 [hyp];
  assume &0 < x /\ x < &n [hyp2];
  &0 < x [part] by MESON_TAC, hyp2;
  x < &n [part2] by MESON_TAC, hyp2;
  x < &0
  ==> &0 < x
  ==> abs (poly (poly_mul_iter (\i. [-- &i; &1]) 0) x) <= &0 pow 0 [base] by REAL_ARITH_TAC, hyp;
  now [step]
    let n be num;
    assume x < &n
    ==> &0 < x
    ==> abs (poly (poly_mul_iter (\i. [-- &i; &1]) n) x) <= &n pow n [hyp3];
    thus x < &(SUC n)
    ==> &0 < x
    ==> abs (poly (poly_mul_iter (\i. [-- &i; &1]) (SUC n)) x) <=
        &(SUC n) pow SUC n by exec_tactic "let lem0 = UNDISCH (UNDISCH (BRW1 Pm_eqn4_rhs.SEPTEMBER_2009_LEMMA_2)) in\nlet lem1 = MATCH_MP Pm_eqn4_rhs.SEPTEMBER_2009_LEMMA lem0 in\nlet lem2 = DISCH_ALL (DISCH (parse_term \"(&0) < (x:real)\") lem1) in\nlet lem3 = SPEC (parse_term \"SUC n\") (GEN (parse_term \"n:num\") lem2) in\nACCEPT_TAC lem3", hyp, hyp3;
  end;
  forall n.
      x < &n
      ==> &0 < x
      ==> abs (poly (poly_mul_iter (\i. [-- &i; &1]) n) x) <= &n pow n [sufficient22] by INDUCT_TAC, base, step;
  x < &n
  ==> &0 < x
  ==> abs (poly (poly_mul_iter (\i. [-- &i; &1]) n) x) <= &n pow n [sufficient21] by SPEC_TAC (`n:num`, `n:num`), hyp, sufficient22;
  &0 < x ==> abs (poly (poly_mul_iter (\i. [-- &i; &1]) n) x) <= &n pow n [sufficient20] by MATCH_MP_TAC, sufficient21, part2;
  abs (poly (poly_mul_iter (\i. [-- &i; &1]) n) x) <= &n pow n [sufficient19] by MATCH_MP_TAC, sufficient20, part;
  abs (poly (poly_mul_iter (\i. [-- &i; &1]) n) x) pow p <=
  &n pow n pow p [sufficient18] by exec_tactic "let ll9 =\n  ADD_ASSUM (parse_term \"p > 1\") (SPEC (parse_term \"p:num\") REAL_POW_LE2) in\nlet ll10 = UNDISCH (ARITH_RULE (parse_term \"p > 1 ==> ~(p = 0)\")) in\nlet ll11 = SIMP_RULE [ll10] ll9 in\nlet ll12 = SPEC (parse_term \"abs (r:real)\") ll11 in\nlet ll13 = SIMP_RULE [REAL_ABS_POS] ll12 in MATCH_MP_TAC ll13", hyp, part, part2, sufficient19;
  x pow (p - 1) * abs (poly (poly_mul_iter (\i. [-- &i; &1]) n) x) pow p <=
  &n pow (p - 1) * &n pow n pow p [sufficient17] by exec_tactic "let asses =\n  [parse_term \"(p:num) > 1\";\n  parse_term \"&0 < (x:real)\";\n  parse_term \"(x:real) < &n\"] in\nlet j0 =\n  SPECL [parse_term \"p - 1\"; parse_term \"x:real\"; parse_term \"(&n):real\"]\n    REAL_POW_LE2 in\nlet j1 =\n  REAL_ARITH\n    (parse_term \"(&0) < (x:real) /\\\\ x < (&n) ==> (&0 <=x /\\\\ x <= (&n))\") in\nlet j2 = UNDISCH_ALL (BRW1 (IMP_TRANS j1 j0)) in\nlet ll4 =\n  SPECL\n    [parse_term \"(x:real) pow (p - 1)\";\n    parse_term \"((&n):real) pow (p - 1)\";\n    parse_term \"(abs (r:real)) pow p\"] REAL_LE_MUL2 in\nlet ll5 = SPECL [parse_term \"x:real\"; parse_term \"(p:num) - 1\"] REAL_POW_LE in\nlet ll50 =\n  UNDISCH\n    (IMP_TRANS (REAL_ARITH (parse_term \"&0 < x ==> (&0) <= (x:real)\")) ll5) in\nlet ll6 = ADD_ASSUMS asses ll4 in\nlet ll7 = REAL_ARITH (parse_term \"(x:real) < y ==> x <= y\") in\nlet ll8 = SIMP_RULE [j2; ll50; ll7; REAL_POW_LE; REAL_ABS_POS] ll6 in\nMATCH_MP_TAC ll8", hyp, part, part2, sufficient18;
  abs x pow (p - 1) *
  abs (poly (poly_mul_iter (\i. [-- &i; &1]) n) x) pow p <=
  &n pow (p - 1) * &n pow n pow p [sufficient16] by exec_tactic "let ll0 = Stdlib.snd (EQ_IMP_RULE (SPEC_ALL REAL_ABS_REFL)) in\nlet ll1 = IMP_TRANS (REAL_ARITH (parse_term \"(&0):real < x ==> &0 <= x\")) ll0 in\nlet ll2 = UNDISCH ll1 in SIMP_TAC [ll2]", hyp, part, part2, sufficient17;
  (&(FACT (p - 1)) * &1 / &(FACT (p - 1))) *
  abs x pow (p - 1) *
  abs (poly (poly_mul_iter (\i. [-- &i; &1]) n) x) pow p <=
  (&(FACT (p - 1)) * &1 / &(FACT (p - 1))) *
  &n pow (p - 1) *
  &n pow n pow p [sufficient15] by SIMP_TAC
    [Pm_eqn4_rhs.FACT_DIV_LCANCELS;
    REAL_ARITH `&1 * (x:real) = x`], hyp, part, part2, sufficient16;
  &(FACT (p - 1)) *
  &1 / &(FACT (p - 1)) *
  abs x pow (p - 1) *
  abs (poly (poly_mul_iter (\i. [-- &i; &1]) n) x) pow p <=
  &(FACT (p - 1)) *
  &1 / &(FACT (p - 1)) *
  &n pow (p - 1) *
  &n pow n pow p [sufficient14] by ONCE_REWRITE_TAC [REAL_MUL_ASSOC], sufficient15;
  &1 / &(FACT (p - 1)) *
  abs x pow (p - 1) *
  abs (poly (poly_mul_iter (\i. [-- &i; &1]) n) x) pow p <=
  &1 / &(FACT (p - 1)) * &n pow (p - 1) * &n pow n pow p [sufficient13] by exec_tactic "let l0 = SPECL [parse_term \"0\"; parse_term \"FACT (p-1)\"] REAL_OF_NUM_LT in\nlet l2 = Stdlib.snd (EQ_IMP_RULE l0) in\nlet l3 = MP l2 (SPEC (parse_term \"(p:num) - 1\") FACT_LT) in\nlet l4 = SPEC (parse_term \"(&(FACT (p - 1))):real\") REAL_LE_LCANCEL_IMP in\nlet l5 = SIMP_RULE [l3] l4 in MATCH_MP_TAC l5", hyp, part, part2, sufficient14;
  abs (&1) / abs (&(FACT (p - 1))) *
  abs x pow (p - 1) *
  abs (poly (poly_mul_iter (\i. [-- &i; &1]) n) x) pow p <=
  &1 / &(FACT (p - 1)) * &n pow (p - 1) * &n pow n pow p [sufficient12] by ONCE_REWRITE_TAC [ABS_N], sufficient13;
  abs (&1 / &(FACT (p - 1))) *
  abs x pow (p - 1) *
  abs (poly (poly_mul_iter (\i. [-- &i; &1]) n) x) pow p <=
  &1 / &(FACT (p - 1)) * &n pow (p - 1) * &n pow n pow p [sufficient11] by ONCE_REWRITE_TAC [REAL_ABS_DIV], sufficient12;
  abs (&1 / &(FACT (p - 1))) *
  abs (x pow (p - 1)) *
  abs (poly (poly_mul_iter (\i. [-- &i; &1]) n) x pow p) <=
  &1 / &(FACT (p - 1)) * &n pow (p - 1) * &n pow n pow p [sufficient10] by ONCE_REWRITE_TAC [REAL_ABS_POW], sufficient11;
  abs (&1 / &(FACT (p - 1))) *
  abs (x pow (p - 1) * poly (poly_mul_iter (\i. [-- &i; &1]) n) x pow p) <=
  &1 / &(FACT (p - 1)) * &n pow (p - 1) * &n pow n pow p [sufficient9] by ONCE_REWRITE_TAC [REAL_ABS_MUL], sufficient10;
  abs
  (&1 / &(FACT (p - 1)) *
   x pow (p - 1) *
   poly (poly_mul_iter (\i. [-- &i; &1]) n) x pow p) <=
  &1 / &(FACT (p - 1)) * &n pow (p - 1) * &n pow n pow p [sufficient8] by ONCE_REWRITE_TAC [REAL_ABS_MUL], sufficient9;
  abs
  (&1 / &(FACT (p - 1)) *
   (&0 + x * (&1 + x * &0)) pow (p - 1) *
   poly (poly_mul_iter (\i. [-- &i; &1]) n) x pow p) <=
  &1 / &(FACT (p - 1)) * &n pow (p - 1) * &n pow n pow p [sufficient7] by REWRITE_TAC rewrites0, sufficient8;
  abs
  (&1 / &(FACT (p - 1)) *
   (&0 + x * (&1 + x * poly [] x)) pow (p - 1) *
   poly (poly_mul_iter (\i. [-- &i; &1]) n) x pow p) <=
  &1 / &(FACT (p - 1)) * &n pow (p - 1) * &n pow n pow p [sufficient6] by ONCE_REWRITE_TAC [poly], sufficient7;
  abs
  (&1 / &(FACT (p - 1)) *
   (&0 + x * poly [&1] x) pow (p - 1) *
   poly (poly_mul_iter (\i. [-- &i; &1]) n) x pow p) <=
  &1 / &(FACT (p - 1)) * &n pow (p - 1) * &n pow n pow p [sufficient5] by ONCE_REWRITE_TAC [poly], sufficient6;
  abs
  (&1 / &(FACT (p - 1)) *
   poly [&0; &1] x pow (p - 1) *
   poly (poly_mul_iter (\i. [-- &i; &1]) n) x pow p) <=
  &1 / &(FACT (p - 1)) * &n pow (p - 1) * &n pow n pow p [sufficient4] by ONCE_REWRITE_TAC [poly], sufficient5;
  abs
  (&1 / &(FACT (p - 1)) *
   poly (poly_exp [&0; &1] (p - 1)) x *
   poly (poly_exp (poly_mul_iter (\i. [-- &i; &1]) n) p) x) <=
  &1 / &(FACT (p - 1)) * &n pow (p - 1) * &n pow n pow p [sufficient3] by ONCE_REWRITE_TAC [POLY_EXP], sufficient4;
  abs
  (&1 / &(FACT (p - 1)) *
   poly
   (poly_exp [&0; &1] (p - 1) **
    poly_exp (poly_mul_iter (\i. [-- &i; &1]) n) p)
   x) <=
  &1 / &(FACT (p - 1)) * &n pow (p - 1) * &n pow n pow p [sufficient2] by ONCE_REWRITE_TAC [POLY_MUL], sufficient3;
  abs
  (poly
   (&1 / &(FACT (p - 1)) ##
    (poly_exp [&0; &1] (p - 1) **
     poly_exp (poly_mul_iter (\i. [-- &i; &1]) n) p))
  x) <=
  &1 / &(FACT (p - 1)) * &n pow (p - 1) * &n pow n pow p [sufficient] by ONCE_REWRITE_TAC [POLY_CMUL], sufficient2;
qed by ONCE_REWRITE_TAC [Pm_eqn5.PLANETMATH_EQN_5], sufficient;
|miz}))
)

let NOVEMBER_LEMMA_2 = (Miz3_inline.undisch_theorem "@binding:100/e_is_transcendental.ml:1034:4:Pm_eqn4_rhs.NOVEMBER_LEMMA_2:0" {miz|parameter v n be num;
parameter f be (real)list;
0 < (v:num)
==> 1 <= (v:num) /\ (v:num) <= (n:num)
==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((xi:real->(real)list->real) ((real_of_num:num->real)(v:num))
    (f:(real)list)) /\
    (real_lt:real->real->bool)
    ((xi:real->(real)list->real) ((real_of_num:num->real)(v:num))
    (f:(real)list))
    ((real_of_num:num->real)(n:num)) [1] by exec_tactic "ACCEPT_TAC (DISCH_ALL\n  (PROVE\n     ((parse_term\n         \" 1 <= v /\\\\ v <= n\\n       ==> ((&0) < ( xi (&v) f)  /\\\\ (xi (&v) f) < (&n))\"),\n       (let l0 =\n          SPECL [parse_term \"(&v):real\"; parse_term \"f:(real)list\"]\n            Pm_lemma1.xi_DEF in\n        let l1 = UNDISCH (ONCE_REWRITE_RULE [REAL_OF_NUM_LT] l0) in\n        let l2::l3::_::[] = CONJUNCTS l1 in\n        let l4 =\n          GEN_ALL\n            (REAL_ARITH\n               (parse_term \"(&v) <= y ==> z < (&v) ==> (z:real) < y\")) in\n        let l6 =\n          SPECL\n            [parse_term \"v:num\"; parse_term \"z:real\"; parse_term \"(&n):real\"]\n            l4 in\n        let l7 = UNDISCH l6 in\n        then_\n          (then_\n             (then_\n                (then_\n                   (then_\n                      (then_\n                         (ONCE_REWRITE_TAC\n                            [TAUT\n                               (parse_term\n                                  \"(X /\\\\ Y ==> Z) <=> (X ==> Y ==> Z)\");\n                            ARITH_RULE (parse_term \"1 <= v <=> 0 < v\")])\n                         (ONCE_REWRITE_TAC\n                            [GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_LT]))\n                      STRIP_TAC) STRIP_TAC) (SIMP_TAC [l2]))\n             (MATCH_MP_TAC l7)) (ACCEPT_TAC l3)))))";
|miz})

let REAL_LE_MUL3 = PROVE(
    `! w0 x0 y0 w1 x1 (y1:real).
     (&0 <= w0) ==> (&0 <= x0) ==> (&0 <= y0) ==>
     (w0 <= w1) ==> (x0 <= x1) ==> (y0 <= y1) ==>
     (w0 * x0 * y0) <= (w1 * x1 * y1)`,
     (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:1049:4:Pm_eqn4_rhs.REAL_LE_MUL3:0", {miz|forall w0 x0 y0 w1 x1 y1.
    &0 <= w0
    ==> &0 <= x0
    ==> &0 <= y0
    ==> w0 <= w1
    ==> x0 <= x1
    ==> y0 <= y1
    ==> w0 * x0 * y0 <= w1 * x1 * y1 by exec_tactic "let lst =\n  [parse_term \"w0:real\";\n  parse_term \"w1:real\";\n  parse_term \"(x0 * y0):real\";\n  parse_term \"(x1 * y1):real\"] in\nlet c0 = SPECL lst REAL_LE_MUL2 in MESON_TAC [c0; REAL_LE_MUL2; REAL_LE_MUL]";
|miz}))
)

let MAX_ABS_DEF =
    new_recursive_definition list_RECURSION
       `    (max_abs [] = &0)
        /\  (max_abs (CONS h t) = real_max (real_abs h) (max_abs t))`

let MAX_ABS_LE = PROVE(
    `! cs i.
     (0 <= i /\ i < (LENGTH cs) ==>
       (real_abs (EL i cs)) <= (max_abs cs))`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_rhs.MAX_ABS_DEF",MAX_ABS_DEF] ("@binding:100/e_is_transcendental.ml:1064:4:Pm_eqn4_rhs.MAX_ABS_LE:0", {miz|forall cs i. 0 <= i /\ i < LENGTH cs ==> abs (EL i cs) <= max_abs cs
proof
  forall i.
      0 <= i /\ i < LENGTH ([] :(real)list)
      ==> abs (EL i ([] :(real)list)) <= max_abs ([] :(real)list) [base] by (SIMP_TAC [LENGTH] THEN ARITH_TAC);
  now [step]
    let h be real;
    let t be (real)list;
    assume forall i. 0 <= i /\ i < LENGTH t ==> abs (EL i t) <= max_abs t [hyp];
    thus forall i.
        0 <= i /\ i < LENGTH (CONS h t)
        ==> abs (EL i (CONS h t)) <= max_abs (CONS h t)
    proof
      0 <= 0 /\ 0 < LENGTH (CONS h t)
      ==> abs (EL 0 (CONS h t)) <= max_abs (CONS h t) [base2] by SIMP_TAC [HD; EL; Pm_eqn4_rhs.MAX_ABS_DEF; REAL_MAX_MAX];
      now [step2]
        let i be num;
        assume 0 <= i /\ i < LENGTH (CONS h t)
        ==> abs (EL i (CONS h t)) <= max_abs (CONS h t) [hyp2];
        thus 0 <= SUC i /\ SUC i < LENGTH (CONS h t)
        ==> abs (EL (SUC i) (CONS h t)) <= max_abs (CONS h t)
        proof
          0 <= SUC i /\ i < LENGTH t ==> abs (EL i t) <= max (abs h) (max_abs t) [sufficient]
          proof
            cases;
            suppose abs h <= max_abs t [case_hyp];
            qed by exec_tactic "let l0 =\n  UNDISCH\n    (REAL_ARITH\n       (parse_term\n          \"~((abs h) <= max_abs t) ==> x <= (max_abs t) ==> x <= (abs h)\")) in\nASM_SIMP_TAC [real_max; ARITH_RULE (parse_term \"0 <= y\"); l0]", hyp, hyp2, case_hyp;
            suppose ~(abs h <= max_abs t) [case_hyp2];
            qed by exec_tactic "let l0 =\n  UNDISCH\n    (REAL_ARITH\n       (parse_term\n          \"~((abs h) <= max_abs t) ==> x <= (max_abs t) ==> x <= (abs h)\")) in\nASM_SIMP_TAC [real_max; ARITH_RULE (parse_term \"0 <= y\"); l0]", hyp, hyp2, case_hyp2;
          end;
        qed by SIMP_TAC [TL; EL; Pm_eqn4_rhs.MAX_ABS_DEF; REAL_MAX_MAX; LENGTH; LT_SUC], hyp, hyp2, sufficient;
      end;
    qed by INDUCT_TAC, base2, step2;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}))
)
let KEATS_PART_1 = PROVE(
    `1 <= i /\ i <= PRE (LENGTH c) ==> ( &i * abs (EL i c) <= &i * max_abs c)`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_rhs.MAX_ABS_LE",MAX_ABS_LE] ("@binding:100/e_is_transcendental.ml:1079:4:Pm_eqn4_rhs.KEATS_PART_1:0", {miz|parameter i be num;
parameter c be (real)list;
1 <= i /\ i <= PRE (LENGTH c) ==> &i * abs (EL i c) <= &i * max_abs c by exec_tactic "let keats12 =\n  ARITH_RULE\n    (parse_term\n       \"1 <= i /\\\\ i <= (PRE (LENGTH (c:(real)list))) ==> (0 <= i /\\\\ i < LENGTH c)\") in\nlet keats13 =\n  IMP_TRANS keats12\n    (SPECL [parse_term \"c:(real)list\"; parse_term \"i:num\"]\n       Pm_eqn4_rhs.MAX_ABS_LE) in\nlet keats14 = SPECL [parse_term \"real_of_num i\"] REAL_LE_LMUL in\nlet keats15 = ARITH_RULE (parse_term \"(&0) <= (real_of_num i)\") in\nlet keats16 = SIMP_RULE [keats15] keats14 in\nlet keats17 = UNDISCH keats13 in\nlet keats18 = MATCH_MP keats16 keats17 in ACCEPT_TAC (DISCH_ALL keats18)";
|miz}))
)
let KEATS_PART_2 = PROVE(
    `(1 <= v /\ v <= PRE (LENGTH (c:(real)list))) ==>
       abs (exp ((&v) - xi (&v) (g (PRE (LENGTH c)) p))) <= abs (exp (&(PRE (LENGTH (c:(real)list)))))`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_rhs.NOVEMBER_LEMMA_2",NOVEMBER_LEMMA_2] ("@binding:100/e_is_transcendental.ml:1090:4:Pm_eqn4_rhs.KEATS_PART_2:0", {miz|parameter v p be num;
parameter c be (real)list;
1 <= v /\ v <= PRE (LENGTH c)
==> abs (exp (&v - xi (&v) (g (PRE (LENGTH c)) p))) <=
    abs (exp (&(PRE (LENGTH c)))) by exec_tactic "let j0 =\n  ASSUME (parse_term \"1 <= v /\\\\ (v:num) <= (PRE (LENGTH (c:(real)list)))\") in\nlet j00 = ONCE_REWRITE_RULE [GSYM REAL_OF_NUM_LE] (CONJUNCT2 j0) in\nlet j1 =\n  REAL_ARITH\n    (parse_term\n       \"!n .(real_of_num v <= &n) ==> (&0 > --xi (&v) (g n p)) ==> (&n) > (&v) - (xi (&v) (g n p))\") in\nlet j2 = MP (SPEC (parse_term \"PRE (LENGTH (c:(real)list))\") j1) j00 in\nlet g_term = parse_term \"g (PRE (LENGTH (c:(real)list))) p\" in\nlet k33 =\n  SPEC (parse_term \"PRE (LENGTH (c:(real)list))\")\n    (GEN (parse_term \"n:num\") Pm_eqn4_rhs.NOVEMBER_LEMMA_2) in\nlet k34 = SPEC g_term (GEN (parse_term \"f:(real)list\") k33) in\nlet k35 =\n  DISCH (parse_term \"1 <= v /\\\\ v <= (PRE (LENGTH (c:(real)list)))\")\n    (CONJUNCT1 (UNDISCH k34)) in\nlet k36 =\n  UNDISCH\n    (SPEC (parse_term \"PRE (LENGTH (c:(real)list))\")\n       (GEN (parse_term \"n:num\") k35)) in\nlet k37 =\n  REAL_ARITH\n    (parse_term \"!x. (real_of_num 0) < x ==> (real_of_num 0) > -- x\") in\nlet k38 = MATCH_MP k37 k36 in\nlet k40 = MP j2 k38 in\nlet k41 = REAL_ARITH (parse_term \"!x (y:real).x > y ==> y <= x\") in\nlet k42 = MATCH_MP k41 k40 in\nlet k42 = ONCE_REWRITE_RULE [GSYM REAL_EXP_MONO_LE] k42 in\nlet k43 = REAL_ARITH (parse_term \"!(x:real) . (&0) <= x ==> abs x = x\") in\nlet k44 =\n  GEN (parse_term \"x:real\")\n    (MATCH_MP k43 (SPEC (parse_term \"x:real\") REAL_EXP_POS_LE)) in\nlet k45 = ONCE_REWRITE_RULE [GSYM k44] k42 in\nlet k46 = DISCH_ALL k45 in\nlet k47 = BRW0 (SIMP_RULE [ARITH_RULE (parse_term \"0 < v <=> 1 <= v\")] k46) in\nACCEPT_TAC k47";
|miz}))
)
let KEATS_PART_3 =
    (Miz3_inline.undisch_theorem ~facts:["Pm_eqn4_rhs.NOVEMBER_LEMMA_1",NOVEMBER_LEMMA_1; "Pm_eqn4_rhs.NOVEMBER_LEMMA_2",NOVEMBER_LEMMA_2] "@binding:100/e_is_transcendental.ml:1115:4:Pm_eqn4_rhs.KEATS_PART_3:0" {miz|parameter i p be num;
parameter c be (real)list;
p > 1
==> 1 <= i /\ i <= PRE (LENGTH c)
==> abs (poly (g (PRE (LENGTH c)) p) (xi (&i) (g (PRE (LENGTH c)) p))) <=
    &1 / &(FACT (p - 1)) *
    &(PRE (LENGTH c)) pow (p - 1) *
    &(PRE (LENGTH c)) pow PRE (LENGTH c) pow p by exec_tactic "let k0 = UNDISCH Pm_eqn4_rhs.NOVEMBER_LEMMA_2 in\nlet k1 = UNDISCH Pm_eqn4_rhs.NOVEMBER_LEMMA_1 in\nlet k2 = GEN (parse_term \"x:real\") k1 in\nlet k3 = SPEC (parse_term \"xi (real_of_num i) f\") k2 in\nlet k5 = MATCH_MP k3 k0 in\nlet g_term = parse_term \"g (PRE (LENGTH (c:(real)list))) p\" in\nlet k6 = SPEC g_term (GEN (parse_term \"f:(real)list\") k5) in\nlet k7 =\n  SPEC (parse_term \"PRE (LENGTH (c:(real)list))\")\n    (GEN (parse_term \"n:num\") (DISCH (parse_term \"1 <= v /\\\\ v <= n\") k6)) in\nlet k8 = DISCH (parse_term \"0 < v\") k7 in\nlet k9 = BRW0 (SIMP_RULE [ARITH_RULE (parse_term \"0 < v <=> 1 <= v\")] k8) in\nMATCH_ACCEPT_TAC (DISCH_ALL k9)";
|miz})

let RHS_4_F5_LE_SUM = PROVE(
    `abs (RHS c (g (PRE (LENGTH c)) p)) <=
     sum (1..PRE (LENGTH c))
     (\i. &i *
          abs (EL i c) *
          abs (exp (&i - xi (&i) (g (PRE (LENGTH c)) p))) *
          abs
          (poly (g (PRE (LENGTH c)) p) (xi (&i) (g (PRE (LENGTH c)) p))))`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:1136:4:Pm_eqn4_rhs.RHS_4_F5_LE_SUM:0", {miz|parameter c be (real)list;
parameter p be num;
abs (RHS c (g (PRE (LENGTH c)) p)) <=
sum (1..PRE (LENGTH c))
(\i.
     &i *
     abs (EL i c) *
     abs (exp (&i - xi (&i) (g (PRE (LENGTH c)) p))) *
     abs (poly (g (PRE (LENGTH c)) p) (xi (&i) (g (PRE (LENGTH c)) p)))) by exec_tactic "let keats4 = REFL (parse_term \"abs (RHS c f)\") in\nlet keats5 = CONV_RULE (RAND_CONV (REWRITE_CONV [Pm_eqn4.RHS])) keats4 in\nlet keats6 = REWRITE_RULE [REAL_ABS_NEG] keats5 in\nlet keats7 =\n  SPECL\n    [parse_term\n       \"(\\\\i.(&i) * (EL i c) * (exp (&i - (xi (&i) f))) * (poly f (xi\\n        (&i) f)))\";\n    parse_term \"1\";\n    parse_term \"PRE (LENGTH (c:(real)list))\"] SUM_ABS_NUMSEG in\nlet keats8 = ONCE_REWRITE_RULE [GSYM keats6] keats7 in\nlet keats9 = REWRITE_RULE [REAL_ABS_NUM; REAL_ABS_MUL] keats8 in\nlet g_term = parse_term \"g (PRE (LENGTH (c:(real)list))) p\" in\nlet keats10 = SPEC g_term (GEN (parse_term \"f:(real)list\") keats9) in\nACCEPT_TAC keats10";
|miz}))
)


let RHS_4_BOUND_PRE = (Miz3_inline.undisch_theorem ~facts:["Pm_eqn4_rhs.KEATS_PART_1",KEATS_PART_1; "Pm_eqn4_rhs.KEATS_PART_2",KEATS_PART_2; "Pm_eqn4_rhs.KEATS_PART_3",KEATS_PART_3; "Pm_eqn4_rhs.REAL_LE_MUL3",REAL_LE_MUL3; "Pm_eqn4_rhs.RHS_4_F5_LE_SUM",RHS_4_F5_LE_SUM] "@binding:100/e_is_transcendental.ml:1158:4:Pm_eqn4_rhs.RHS_4_BOUND_PRE:0" {miz|parameter c be (real)list;
parameter p be num;
(p:num) > 1
==> (real_le:real->real->bool)
    ((real_abs:real->real)
    ((RHS:(real)list->(real)list->real) (c:(real)list)
    ((g:num->num->(real)list)
     ((PRE:num->num) ((LENGTH:(real)list->num) (c:(real)list)))
    (p:num))))
    ((real_mul:real->real->real)
     ((sum:(num->bool)->(num->real)->real)
      (1..(PRE:num->num) ((LENGTH:(real)list->num) (c:(real)list)))
     (real_of_num:num->real))
    ((real_mul:real->real->real)
     ((max_abs:(real)list->real) (c:(real)list))
    ((real_mul:real->real->real)
     ((real_abs:real->real)
     ((exp:real->real)
     ((real_of_num:num->real)((PRE:num->num)
                             ((LENGTH:(real)list->num) (c:(real)list))))))
    ((real_mul:real->real->real)
     ((real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)((FACT:num->num) ((p:num) - 1))))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real)
      ((real_of_num:num->real)((PRE:num->num)
                              ((LENGTH:(real)list->num) (c:(real)list))))
     ((p:num) - 1))
    ((real_pow:real->num->real)
     ((real_pow:real->num->real)
      ((real_of_num:num->real)((PRE:num->num)
                              ((LENGTH:(real)list->num) (c:(real)list))))
     ((PRE:num->num) ((LENGTH:(real)list->num) (c:(real)list))))
    (p:num))))))) [1] by exec_tactic "ACCEPT_TAC (DISCH_ALL\n  (PROVE\n     ((parse_term\n         \"abs (RHS c (g (PRE (LENGTH c)) p)) <=\\n          (sum (1..PRE (LENGTH c)) &) *\\n               (max_abs c *\\n               abs (exp (&(PRE (LENGTH c)))) *\\n               &1 / &(FACT (p - 1)) *\\n               &(PRE (LENGTH c)) pow (p - 1) *\\n               &(PRE (LENGTH c)) pow PRE (LENGTH c) pow p)\"),\n       (let w0 = parse_term \"(real_of_num i) * (real_abs (EL i c))\" in\n        let w1 = parse_term \"(real_of_num i) * (max_abs c)\" in\n        let x0 =\n          parse_term\n            \"abs (exp (&v - xi (&v) (g (PRE (LENGTH (c:(real)list))) p)))\" in\n        let x1 = parse_term \"abs (exp (&(PRE (LENGTH (c:(real)list)))))\" in\n        let y0 =\n          parse_term\n            \"abs (poly (g (PRE (LENGTH (c:(real)list))) p) (xi (&i) (g (PRE\\n      (LENGTH c)) p)))\" in\n        let y1 =\n          parse_term\n            \" &1 / &(FACT (p - 1)) * &(PRE (LENGTH (c:(real)list))) pow (p -\\n      1) * &(PRE (LENGTH c)) pow PRE (LENGTH c) pow p\" in\n        let rename_free_var oo nn tt = SPEC nn (GEN oo tt) in\n        let v2i tt =\n          rename_free_var (parse_term \"v:num\") (parse_term \"i:num\") tt in\n        let josh0 = SPECL [w0; x0; y0; w1; x1; y1] Pm_eqn4_rhs.REAL_LE_MUL3 in\n        let josh2 =\n          SPECL [parse_term \"real_of_num i\"; parse_term \"real_abs (EL i c)\"]\n            REAL_LE_MUL in\n        let josh3 =\n          SIMP_RULE\n            [REAL_ABS_POS; REAL_ARITH (parse_term \"(real_of_num 0) <= &i\")]\n            josh2 in\n        let josh4 = v2i (SIMP_RULE [josh3; REAL_ABS_POS] josh0) in\n        let josh5 = SIMP_RULE [UNDISCH Pm_eqn4_rhs.KEATS_PART_1] josh4 in\n        let josh6 = SIMP_RULE [UNDISCH (v2i Pm_eqn4_rhs.KEATS_PART_2)] josh5 in\n        let josh7 = SIMP_RULE [UNDISCH Pm_eqn4_rhs.KEATS_PART_3] josh6 in\n        let josh8 =\n          DISCH (parse_term \"1 <= i /\\\\ i <= (PRE (LENGTH (c:(real)list)))\")\n            josh7 in\n        let f0 =\n          parse_term\n            \"(\\\\i.\\n             &i *\\n             abs (EL i c) *\\n             abs (exp (&i - xi (&i) (g (PRE (LENGTH c)) p))) *\\n             abs (poly (g (PRE (LENGTH c)) p) (xi (&i) (g (PRE (LENGTH c))\\n             p))))\" in\n        let f1 =\n          parse_term\n            \"(\\\\i.\\n                 (&i * max_abs c) *\\n                 abs (exp (&(PRE (LENGTH c)))) *\\n                 &1 / &(FACT (p - 1)) *\\n                 &(PRE (LENGTH c)) pow (p - 1) *\\n                 &(PRE (LENGTH c)) pow PRE (LENGTH c) pow p)\" in\n        let josh9 =\n          SPECL\n            [f0;\n            f1;\n            parse_term \"1\";\n            parse_term \"PRE (LENGTH (c:(real)list))\"] SUM_LE_NUMSEG in\n        let josh10 = REWRITE_RULE [GSYM REAL_MUL_ASSOC] (BETA_RULE josh9) in\n        let josh11 =\n          REWRITE_RULE [GSYM REAL_MUL_ASSOC] (GEN (parse_term \"i:num\") josh8) in\n        let josh12 = MP josh10 josh11 in\n        let josh13 = CONJ Pm_eqn4_rhs.RHS_4_F5_LE_SUM josh12 in\n        let josh14 = MATCH_MP REAL_LE_TRANS josh13 in\n        let josh15 = ONCE_REWRITE_RULE [SUM_RMUL] josh14 in ACCEPT_TAC josh15))))";
|miz})

(* A reviewer of the Journal of Formalized Reasoning paper for this proof
 * pointed out that the "abs" in "abs (exp (&(PRE (LENGTH c))))" of
 * RHS_4_BOUND_PRE is redundant.  So here that theorem is rewritten to
 * remove that abs.
 *)
let RHS_4_BOUND =
    (Miz3_inline.undisch_theorem ~facts:["Pm_eqn4_rhs.RHS_4_BOUND_PRE",RHS_4_BOUND_PRE] "@binding:100/e_is_transcendental.ml:1214:4:Pm_eqn4_rhs.RHS_4_BOUND:0" {miz|parameter c be (real)list;
parameter p be num;
(p:num) > 1
==> (real_le:real->real->bool)
    ((real_abs:real->real)
    ((RHS:(real)list->(real)list->real) (c:(real)list)
    ((g:num->num->(real)list)
     ((PRE:num->num) ((LENGTH:(real)list->num) (c:(real)list)))
    (p:num))))
    ((real_mul:real->real->real)
     ((sum:(num->bool)->(num->real)->real)
      (1..(PRE:num->num) ((LENGTH:(real)list->num) (c:(real)list)))
     (real_of_num:num->real))
    ((real_mul:real->real->real)
     ((max_abs:(real)list->real) (c:(real)list))
    ((real_mul:real->real->real)
     ((exp:real->real)
     ((real_of_num:num->real)((PRE:num->num)
                             ((LENGTH:(real)list->num) (c:(real)list)))))
    ((real_mul:real->real->real)
     ((real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)((FACT:num->num) ((p:num) - 1))))
    ((real_mul:real->real->real)
     ((real_pow:real->num->real)
      ((real_of_num:num->real)((PRE:num->num)
                              ((LENGTH:(real)list->num) (c:(real)list))))
     ((p:num) - 1))
    ((real_pow:real->num->real)
     ((real_pow:real->num->real)
      ((real_of_num:num->real)((PRE:num->num)
                              ((LENGTH:(real)list->num) (c:(real)list))))
     ((PRE:num->num) ((LENGTH:(real)list->num) (c:(real)list))))
    (p:num))))))) [1] by exec_tactic "ACCEPT_TAC (DISCH_ALL\n  (let l1 =\n     MATCH_MP (SPEC (parse_term \"&0:real\") REAL_LT_IMP_LE)\n       (SPEC (parse_term \"x:real\") REAL_EXP_POS_LT) in\n   let l2 = REWRITE_RULE [GSYM REAL_ABS_REFL] l1 in\n   ONCE_REWRITE_RULE [l2] Pm_eqn4_rhs.RHS_4_BOUND_PRE))";
|miz})
;;

let JESSE_POW_LEMMA = PROVE(
     `(p:num) > 1 ==> !x.real_pow x p = x * (real_pow x (p-1))`,
     (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:1221:4:Pm_eqn4_rhs.JESSE_POW_LEMMA:0", {miz|parameter p be num;
p > 1 ==> (forall x. x pow p = x * x pow (p - 1))
proof
  assume p > 1 [hyp];
  let x be real;
  x pow SUC (p - 1) = x * x pow (p - 1) [sufficient] by SIMP_TAC [real_pow];
qed by exec_tactic "let c0 = UNDISCH (ARITH_RULE (parse_term \"(p:num) > 1 ==> p = SUC (p - 1) \")) in\nCONV_TAC (RATOR_CONV (ONCE_REWRITE_CONV [c0]))", hyp, sufficient;
|miz}))
)
let JESSE_REAL_ABS_LE = PROVE(
    `!(x:real) y.(abs x) <= y ==> (abs x) <= (abs y)`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:1228:4:Pm_eqn4_rhs.JESSE_REAL_ABS_LE:0", {miz|forall x y. abs x <= y ==> abs x <= abs y
proof
  let x y be real;
  assume abs x <= y [hyp];
qed by exec_tactic "let int10 =\n  UNDISCH (REAL_ARITH (parse_term \"(real_abs x) <= y ==>  y = real_abs y\")) in\nASM_SIMP_TAC [GSYM int10]", hyp;
|miz}))
)
let OLDGERMAN_LEMMA = PROVE(
  ` !C2 C e.
        &0 < e
        ==> (?N . !n. n >= N ==>
        abs (C2 * inv (&(FACT n)) * C pow n - &0) < e)`,
   (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:1233:4:Pm_eqn4_rhs.OLDGERMAN_LEMMA:0", {miz|!C2 C e. (&0 < e
==> (exists N.
         forall n.
             n >= N ==> abs (C2 * inv (&(FACT n)) * C pow n - &0) < e))
proof
  let C2 C e be real;
  assume &0 < e [hyp];
  now [sufficient]
    let N be num;
    assume forall n. n >= N ==> abs (C2 * inv (&(FACT n)) * C pow n - &0) < e [hyp2];
    thus exists N.
        forall n. n >= N ==> abs (C2 * inv (&(FACT n)) * C pow n - &0) < e
    proof
      take SUC N;
    qed by ASM_SIMP_TAC [ARITH_RULE `n' >= SUC n ==> n' >= n`], hyp2;
  end;
qed by exec_tactic "let w0 =\n  MATCH_MP SUM_SUMMABLE (SPEC (parse_term \"C:real\") REAL_EXP_CONVERGES) in\nlet w1 = MATCH_MP SER_ZERO w0 in\nlet w2 = BETA_RULE w1 in\nlet w3 = SPEC (parse_term \"C2:real\") SEQ_CONST in\nlet w4 = CONJ w3 w2 in\nlet w5 = BETA_RULE (MATCH_MP SEQ_MUL w4) in\nlet w6 =\n  ONCE_REWRITE_RULE [REAL_ARITH (parse_term \"(C2:real) * (&0) = &0\")] w5 in\nlet w7 = ONCE_REWRITE_RULE [SEQ] w6 in\nlet w8 = GEN_ALL (BETA_RULE w7) in CHOOSE_TAC (UNDISCH (SPEC_ALL w8))", hyp, sufficient;
|miz}))
)

let RHS_4_LT_ONE_MESSY = PROVE(
   `?p0. !p. p > 1 ==> p> p0 ==> abs (RHS c (g (PRE (LENGTH c)) p)) < &1`,
   (Miz3_inline.tactic ~facts:["Pm_eqn4_rhs.JESSE_POW_LEMMA",JESSE_POW_LEMMA; "Pm_eqn4_rhs.JESSE_REAL_ABS_LE",JESSE_REAL_ABS_LE; "Pm_eqn4_rhs.OLDGERMAN_LEMMA",OLDGERMAN_LEMMA; "Pm_eqn4_rhs.RHS_4_BOUND",RHS_4_BOUND] ("@binding:100/e_is_transcendental.ml:1253:4:Pm_eqn4_rhs.RHS_4_LT_ONE_MESSY:0", {miz|parameter c be (real)list;
exists p0.
    forall p.
        p > 1 ==> p > p0 ==> abs (RHS c (g (PRE (LENGTH c)) p)) < &1
proof
  now [sufficient]
    let N be num;
    assume forall n.
        n >= N
        ==> abs
            ((sum (1..PRE (LENGTH c)) & *
              max_abs c *
              exp (&(PRE (LENGTH c))) *
              &(PRE (LENGTH c)) pow PRE (LENGTH c)) *
             inv (&(FACT n)) *
             &(PRE (LENGTH c)) pow SUC (PRE (LENGTH c)) pow n) <
            &1 [hyp];
    thus exists p0.
        forall p.
            p > 1 ==> p > p0 ==> abs (RHS c (g (PRE (LENGTH c)) p)) < &1
    proof
      take N;
      let p be num;
      assume p > 1 [hyp2];
      assume p > N [hyp3];
    qed by exec_tactic "let c1 =\n  ONCE_REWRITE_RULE [UNDISCH Pm_eqn4_rhs.JESSE_POW_LEMMA]\n    Pm_eqn4_rhs.RHS_4_BOUND in\nlet c2 =\n  SPECL [parse_term \"real_pow (&(PRE (LENGTH (c:(real)list)))) (p-1)\"]\n    REAL_MUL_SYM in\nlet c3 = ONCE_REWRITE_RULE [c2] c1 in\nlet c4 = ONCE_REWRITE_RULE [GSYM REAL_MUL_ASSOC] c3 in\nlet c5 = ONCE_REWRITE_RULE [GSYM REAL_POW_MUL] c4 in\nlet c6 = ONCE_REWRITE_RULE [REAL_MUL_SYM] (CONJUNCT2 real_pow) in\nlet c7 = ONCE_REWRITE_RULE [GSYM c6] c5 in\nlet c8 = REAL_ARITH (parse_term \"!x. (real_of_num 1)/x = inv x\") in\nlet c9 = ONCE_REWRITE_RULE [c8] c7 in\nlet c10 = REAL_ARITH (parse_term \"!x y z.(inv x) * y * z = y * inv x * z\") in\nlet c11 = ONCE_REWRITE_RULE [c10] c9 in\nlet t8 =\n  parse_term\n    \"!n. n >= N\\n        ==> abs\\n            ((sum (1..PRE (LENGTH c)) & *\\n              max_abs c *\\n              (exp (&(PRE (LENGTH c)))) *\\n              &(PRE (LENGTH c)) pow PRE (LENGTH c)) *\\n             inv (&(FACT n)) *\\n             &(PRE (LENGTH c)) pow SUC (PRE (LENGTH c)) pow n) <\\n            &1\" in\nlet int5 = ASSUME t8 in\nlet int50 =\n  REAL_ARITH\n    (parse_term\n       \"((x:real) * y * z * w) * (a * b) = x * y * z * w * a *\\n   b\") in\nlet int51 = ONCE_REWRITE_RULE [int50] int5 in\nlet int6 = SPEC (parse_term \"p - 1\") int51 in\nlet int7 = ARITH_RULE (parse_term \" (p > N ==> p - 1 >= N)\") in\nlet int8 = UNDISCH (IMP_TRANS int7 int6) in\nlet int9 =\n  ARITH_RULE\n    (parse_term \"(x:real) <= y ==> y < (real_of_num 1) ==> x < (&1)\") in\nlet int10 = MATCH_MP Pm_eqn4_rhs.JESSE_REAL_ABS_LE c11 in\nlet int11 = MATCH_MP int9 int10 in\nlet int12 = MP int11 int8 in MATCH_ACCEPT_TAC int12", hyp, hyp2, hyp3;
  end;
qed by exec_tactic "let t0 =\n  parse_term\n    \"sum (1..PRE (LENGTH c)) & *\\n     max_abs c *\\n     (exp (&(PRE (LENGTH c)))) *\\n     &(PRE (LENGTH c)) pow PRE (LENGTH c)\" in\nlet t1 =\n  parse_term\n    \"real_of_num (PRE (LENGTH (c:(real)list))) pow SUC (PRE (LENGTH c))\" in\nlet int0 =\n  SPECL [t0; t1; parse_term \"real_of_num 1\"] Pm_eqn4_rhs.OLDGERMAN_LEMMA in\nlet int1 = SIMP_RULE [REAL_ARITH (parse_term \"(real_of_num 0) < &1\")] int0 in\nlet int2 = SIMP_RULE [REAL_ARITH (parse_term \"x - (real_of_num 0) = x\")] int1 in\nCHOOSE_TAC int2", sufficient;
|miz}))
)
let LT_ONE = PROVE(
        `!c. ?p0. !p. p> p0 ==> abs (RHS c (g (PRE (LENGTH c)) p)) < &1`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_rhs.RHS_4_LT_ONE_MESSY",RHS_4_LT_ONE_MESSY] ("@binding:100/e_is_transcendental.ml:1305:4:Pm_eqn4_rhs.LT_ONE:0", {miz|!c. (exists p0. forall p. p > p0 ==> abs (RHS c (g (PRE (LENGTH c)) p)) < &1)
proof
  let c be (real)list;
  now [sufficient]
    let p0 be num;
    assume forall p. p > 1 ==> p > p0 ==> abs (RHS c (g (PRE (LENGTH c)) p)) < &1 [hyp];
    thus exists p0. forall p. p > p0 ==> abs (RHS c (g (PRE (LENGTH c)) p)) < &1
    proof
      take SUC p0;
    qed by ASM_MESON_TAC [ARITH_RULE `p > SUC p0 ==> (p > p0 /\ p > 1)`], hyp;
  end;
qed by CHOOSE_TAC Pm_eqn4_rhs.RHS_4_LT_ONE_MESSY, sufficient;
|miz}))
)
end;;




module Pm_eqn4_lhs = struct

let N_IS_INT = PROVE(
    `!n . integer (&n)`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:1317:4:Pm_eqn4_lhs.N_IS_INT:0", {miz|forall n. integer (&n) by MESON_TAC [is_int];
|miz}))
)
let NEG_N_IS_INT = PROVE(
    `!n . integer (--(&n))`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:1321:4:Pm_eqn4_lhs.NEG_N_IS_INT:0", {miz|forall n. integer (-- &n) by MESON_TAC [is_int];
|miz}))
)
let INT_OF_REAL_ADD = PROVE(
    `!x y.(integer x) /\ (integer y)
           ==> (int_of_real (x + y)) =
               (int_of_real x) + (int_of_real y)`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.NEG_N_IS_INT",NEG_N_IS_INT; "Pm_eqn4_lhs.N_IS_INT",N_IS_INT] ("@binding:100/e_is_transcendental.ml:1325:4:Pm_eqn4_lhs.INT_OF_REAL_ADD:0", {miz|forall x y.
    integer x /\ integer y
    ==> int_of_real (x + y) = int_of_real x + int_of_real y by SIMP_TAC
  [integer; int_add; int_rep; Pm_eqn4_lhs.N_IS_INT; Pm_eqn4_lhs.NEG_N_IS_INT];
|miz}))
)
let INT_OF_REAL_MUL = PROVE(
    `!x y.(integer x) /\ (integer y)
           ==> (int_of_real (x * y)) =
               (int_of_real x) * (int_of_real y)`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.NEG_N_IS_INT",NEG_N_IS_INT; "Pm_eqn4_lhs.N_IS_INT",N_IS_INT] ("@binding:100/e_is_transcendental.ml:1331:4:Pm_eqn4_lhs.INT_OF_REAL_MUL:0", {miz|forall x y.
    integer x /\ integer y
    ==> int_of_real (x * y) = int_of_real x * int_of_real y by SIMP_TAC
  [is_int; int_mul; int_rep; Pm_eqn4_lhs.N_IS_INT; Pm_eqn4_lhs.NEG_N_IS_INT];
|miz}))
)

let rec INT_OF_REAL_CONV_helper t =
    let real_op_2_int_op t =
        if (t = `real_add`) then `int_add`
        else if (t = `real_sub`) then `int_sub`
        else if (t = `real_mul`) then `int_mul`
        else if (t = `real_pow`) then `int_pow`
        else if (t = `real_neg`) then `int_neg`
        else t
    in
    if (is_var t) then (mk_comb (`int_of_real`,t),[],[t])
    else if ((rator t) = `real_of_num`) then
      (mk_comb (`int_of_real`, t),[t],[])
    else if ((rator t) = `real_neg`) then
      let rand1 = rand t in
      let (expr1,lst1,lst2) = INT_OF_REAL_CONV_helper rand1 in
      let lst = lst1 @ [t] in
      let expr = mk_comb (`int_neg`, expr1) in
      (expr,lst,lst2)
    else if ((rator (rator t)) = `real_pow`) then
      let rand1 = rand (rator t) in
      let exponent = rand t in
      let (expr1,lst1,lst2) = INT_OF_REAL_CONV_helper rand1 in
      let lst = lst1 @ [t] in
      let expr = mk_comb (mk_comb (`int_pow`,expr1),exponent) in
      (expr,lst,lst2)
    else if (   ((rator (rator t)) = `real_add`)
             || ((rator (rator t)) = `real_mul`)
             || ((rator (rator t)) = `real_sub`)  ) then
      let int_op = real_op_2_int_op (rator (rator t)) in
      let rand1 = rand (rator t) in
      let rand2 = rand t in
      let (expr1,lst11,lst12) = INT_OF_REAL_CONV_helper rand1 in
      let (expr2,lst21,lst22) = INT_OF_REAL_CONV_helper rand2 in
      let lst1 = lst11 @ lst21 @ [t] in
      let lst2 = lst12 @ lst22 in
      let expr = mk_comb (mk_comb (int_op,expr1),expr2) in
      (expr,lst1,lst2)
    else (t,[],[t])


(* ------------------------------------------------------------------------- *)
(* I wrote an initial version of this, but John Harrison proposed this       *)
(* version which is faster and also requires less theorems.                  *)
(* ------------------------------------------------------------------------- *)
let INT_OF_REAL_CONV =
  let final_tweak = MATCH_MP(MESON[int_tybij] `real_of_int x = y ==> int_of_real y = x`) in
  fun t ->
    let (exp,real_sub_terms,is_int_assumpts) = INT_OF_REAL_CONV_helper t in
    let is_int_assumpts = List.map (fun x -> mk_comb (`integer`,x)) is_int_assumpts in
    let fexp = rand(concl(PURE_REWRITE_CONV[GSYM int_of_num] exp)) in
    let rexp = mk_comb(`real_of_int`,fexp)
    and ths = map (GEN_REWRITE_RULE I [CONJUNCT2 int_tybij] o ASSUME) is_int_assumpts in
    let th3 = PURE_REWRITE_CONV(ths @ [int_pow_th; int_add_th; int_mul_th; int_sub_th; int_neg_th; int_of_num_th]) rexp in
    itlist DISCH is_int_assumpts (final_tweak th3)

let ALL_IS_INT = PROVE(
    `! h t . (ALL integer (CONS h t)) ==> (integer h)  /\ (ALL integer t)`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:1393:4:Pm_eqn4_lhs.ALL_IS_INT:0", {miz|forall h t. ALL integer (CONS h t) ==> integer h /\ ALL integer t by SIMP_TAC [ALL];
|miz}))
)

let ALL_IS_INT_POLY_ADD = PROVE(
    `! p1 p2 . (ALL integer p1) /\ (ALL integer p2) ==> (ALL integer (p1 ++ p2))`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.ALL_IS_INT",ALL_IS_INT] ("@binding:100/e_is_transcendental.ml:1398:4:Pm_eqn4_lhs.ALL_IS_INT_POLY_ADD:0", {miz|forall p1 p2.
    ALL integer p1 /\ ALL integer p2 ==> ALL integer (p1 ++ p2)
proof
  forall p2. ALL integer [] /\ ALL integer p2 ==> ALL integer ([] ++ p2) [first] by exec_tactic "let lem01 =\n  UNDISCH\n    (SPECL [parse_term \"h:real\"; parse_term \"t:(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem02::lem03::[] = CONJUNCTS lem01 in\nlet lem04 =\n  UNDISCH\n    (SPECL [parse_term \"h':real\"; parse_term \"t':(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem05::lem06::[] = CONJUNCTS lem04 in SIMP_TAC [poly_add]";
  now [second]
    let h be real;
    let t be (real)list;
    assume forall p2. ALL integer t /\ ALL integer p2 ==> ALL integer (t ++ p2) [hyp];
    thus forall p2.
        ALL integer (CONS h t) /\ ALL integer p2
        ==> ALL integer (CONS h t ++ p2)
    proof
      ALL integer (CONS h t) /\ ALL integer []
      ==> ALL integer (CONS h t ++ []) [first2] by exec_tactic "let lem01 =\n  UNDISCH\n    (SPECL [parse_term \"h:real\"; parse_term \"t:(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem02::lem03::[] = CONJUNCTS lem01 in\nlet lem04 =\n  UNDISCH\n    (SPECL [parse_term \"h':real\"; parse_term \"t':(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem05::lem06::[] = CONJUNCTS lem04 in SIMP_TAC [poly_add]", hyp;
      now [second2]
        let h' be real;
        let t' be (real)list;
        assume ALL integer (CONS h t) /\ ALL integer t'
        ==> ALL integer (CONS h t ++ t') [hyp2];
        thus ALL integer (CONS h t) /\ ALL integer (CONS h' t')
        ==> ALL integer (CONS h t ++ CONS h' t')
        proof
          ALL integer (CONS h t) /\ ALL integer (CONS h' t')
          ==> ALL integer (CONS (h + h') (t ++ t')) [sufficient4]
          proof
            assume ALL integer (CONS h t) /\ ALL integer (CONS h' t') [hyp3];
            ALL integer (CONS h t) [part] by MESON_TAC, hyp3;
            ALL integer (CONS h' t') [part2] by MESON_TAC, hyp3;
            integer (h + h') /\ ALL integer (t ++ t') [sufficient5]
            proof
              thus integer (h + h') by exec_tactic "let lem01 =\n  UNDISCH\n    (SPECL [parse_term \"h:real\"; parse_term \"t:(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem02::lem03::[] = CONJUNCTS lem01 in\nlet lem04 =\n  UNDISCH\n    (SPECL [parse_term \"h':real\"; parse_term \"t':(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem05::lem06::[] = CONJUNCTS lem04 in\nlet lem07 = CONJ lem02 lem05 in\nlet lem08 = MATCH_MP INTEGER_ADD lem07 in ACCEPT_TAC lem08", hyp, hyp2, part, part2;
              thus ALL integer (t ++ t') by exec_tactic "let lem01 =\n  UNDISCH\n    (SPECL [parse_term \"h:real\"; parse_term \"t:(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem02::lem03::[] = CONJUNCTS lem01 in\nlet lem04 =\n  UNDISCH\n    (SPECL [parse_term \"h':real\"; parse_term \"t':(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem05::lem06::[] = CONJUNCTS lem04 in\nlet lem09 =\n  ASSUME\n    (parse_term\n       \"! p2. ALL integer t /\\\\ ALL integer p2 ==> ALL integer (t ++ p2)\") in\nlet lem10 = SPEC (parse_term \"t':(real)list\") lem09 in\nlet lem11 = CONJ lem03 lem06 in\nlet lem12 = MP lem10 lem11 in ACCEPT_TAC lem12", hyp, hyp2, part, part2;
            end;
          qed by exec_tactic "let lem01 =\n  UNDISCH\n    (SPECL [parse_term \"h:real\"; parse_term \"t:(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem02::lem03::[] = CONJUNCTS lem01 in\nlet lem04 =\n  UNDISCH\n    (SPECL [parse_term \"h':real\"; parse_term \"t':(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem05::lem06::[] = CONJUNCTS lem04 in SIMP_TAC [ALL]", hyp, hyp2, part, part2, sufficient5;
          ALL integer (CONS h t) /\ ALL integer (CONS h' t')
          ==> ALL integer (CONS (h + HD (CONS h' t')) (t ++ TL (CONS h' t'))) [sufficient3] by exec_tactic "let lem01 =\n  UNDISCH\n    (SPECL [parse_term \"h:real\"; parse_term \"t:(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem02::lem03::[] = CONJUNCTS lem01 in\nlet lem04 =\n  UNDISCH\n    (SPECL [parse_term \"h':real\"; parse_term \"t':(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem05::lem06::[] = CONJUNCTS lem04 in SIMP_TAC [HD; TL]", hyp, hyp2, sufficient4;
          ALL integer (CONS h t) /\ ALL integer (CONS h' t')
          ==> ALL integer
              (if false
               then CONS h t
               else CONS (h + HD (CONS h' t')) (t ++ TL (CONS h' t'))) [sufficient2] by exec_tactic "let lem01 =\n  UNDISCH\n    (SPECL [parse_term \"h:real\"; parse_term \"t:(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem02::lem03::[] = CONJUNCTS lem01 in\nlet lem04 =\n  UNDISCH\n    (SPECL [parse_term \"h':real\"; parse_term \"t':(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem05::lem06::[] = CONJUNCTS lem04 in SIMP_TAC []", hyp, hyp2, sufficient3;
          ALL integer (CONS h t) /\ ALL integer (CONS h' t')
          ==> ALL integer
              (if CONS h' t' = []
               then CONS h t
               else CONS (h + HD (CONS h' t')) (t ++ TL (CONS h' t'))) [sufficient] by exec_tactic "let lem01 =\n  UNDISCH\n    (SPECL [parse_term \"h:real\"; parse_term \"t:(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem02::lem03::[] = CONJUNCTS lem01 in\nlet lem04 =\n  UNDISCH\n    (SPECL [parse_term \"h':real\"; parse_term \"t':(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem05::lem06::[] = CONJUNCTS lem04 in ONCE_REWRITE_TAC [NOT_CONS_NIL]", hyp, hyp2, sufficient2;
        qed by exec_tactic "let lem01 =\n  UNDISCH\n    (SPECL [parse_term \"h:real\"; parse_term \"t:(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem02::lem03::[] = CONJUNCTS lem01 in\nlet lem04 =\n  UNDISCH\n    (SPECL [parse_term \"h':real\"; parse_term \"t':(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem05::lem06::[] = CONJUNCTS lem04 in SIMP_TAC [poly_add]", hyp, hyp2, sufficient;
      end;
    qed by exec_tactic "let lem01 =\n  UNDISCH\n    (SPECL [parse_term \"h:real\"; parse_term \"t:(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem02::lem03::[] = CONJUNCTS lem01 in\nlet lem04 =\n  UNDISCH\n    (SPECL [parse_term \"h':real\"; parse_term \"t':(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem05::lem06::[] = CONJUNCTS lem04 in LIST_INDUCT_TAC", hyp, first2, second2;
  end;
qed by exec_tactic "let lem01 =\n  UNDISCH\n    (SPECL [parse_term \"h:real\"; parse_term \"t:(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem02::lem03::[] = CONJUNCTS lem01 in\nlet lem04 =\n  UNDISCH\n    (SPECL [parse_term \"h':real\"; parse_term \"t':(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem05::lem06::[] = CONJUNCTS lem04 in LIST_INDUCT_TAC", first, second;
|miz}))
)
let ALL_IS_INT_POLY_CMUL = PROVE(
    `! p c. (integer c) /\ (ALL integer p) ==> (ALL integer (c ## p))`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:1421:4:Pm_eqn4_lhs.ALL_IS_INT_POLY_CMUL:0", {miz|forall p c. integer c /\ ALL integer p ==> ALL integer (c ## p)
proof
  set P = (\p:(real)list. forall c. integer c /\ ALL integer p ==> ALL integer (c ## p));
  (P []) [empty] by SIMP_TAC, poly_cmul;
  now [step]
    let h be real;
    let t be (real)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, ALL, INTEGER_MUL, poly_cmul, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}))
)

let ALL_IS_INT_POLY_MUL = PROVE(
    `! p1 p2 . (ALL integer p1) /\ (ALL integer p2) ==> (ALL integer (p1 ** p2))`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.ALL_IS_INT",ALL_IS_INT; "Pm_eqn4_lhs.ALL_IS_INT_POLY_ADD",ALL_IS_INT_POLY_ADD; "Pm_eqn4_lhs.ALL_IS_INT_POLY_CMUL",ALL_IS_INT_POLY_CMUL; "Pm_eqn4_lhs.N_IS_INT",N_IS_INT] ("@binding:100/e_is_transcendental.ml:1426:4:Pm_eqn4_lhs.ALL_IS_INT_POLY_MUL:0", {miz|forall p1 p2.
    ALL integer p1 /\ ALL integer p2 ==> ALL integer (p1 ** p2)
proof
  forall p2. ALL integer [] /\ ALL integer p2 ==> ALL integer ([] ** p2) [first]
  proof
    ALL integer [] /\ ALL integer [] ==> ALL integer ([] ** []) [first2] by exec_tactic "let lem01 =\n  UNDISCH\n    (SPECL [parse_term \"h:real\"; parse_term \"t:(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem02 =\n  UNDISCH\n    (SPECL [parse_term \"h':real\"; parse_term \"t':(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem03::lem04::[] = CONJUNCTS lem01 in\nlet lem05::lem06::[] = CONJUNCTS lem02 in SIMP_TAC [ALL; poly_mul]";
    now [second]
      let h be real;
      let t be (real)list;
      assume ALL integer [] /\ ALL integer t ==> ALL integer ([] ** t) [hyp];
      thus ALL integer [] /\ ALL integer (CONS h t)
      ==> ALL integer ([] ** CONS h t) by exec_tactic "let lem01 =\n  UNDISCH\n    (SPECL [parse_term \"h:real\"; parse_term \"t:(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem02 =\n  UNDISCH\n    (SPECL [parse_term \"h':real\"; parse_term \"t':(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem03::lem04::[] = CONJUNCTS lem01 in\nlet lem05::lem06::[] = CONJUNCTS lem02 in SIMP_TAC [poly_mul]", hyp;
    end;
  qed by exec_tactic "let lem01 =\n  UNDISCH\n    (SPECL [parse_term \"h:real\"; parse_term \"t:(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem02 =\n  UNDISCH\n    (SPECL [parse_term \"h':real\"; parse_term \"t':(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem03::lem04::[] = CONJUNCTS lem01 in\nlet lem05::lem06::[] = CONJUNCTS lem02 in LIST_INDUCT_TAC", first2, second;
  now [second2]
    let h be real;
    let t be (real)list;
    assume forall p2. ALL integer t /\ ALL integer p2 ==> ALL integer (t ** p2) [hyp2];
    thus forall p2.
        ALL integer (CONS h t) /\ ALL integer p2
        ==> ALL integer (CONS h t ** p2)
    proof
      ALL integer (CONS h t) /\ ALL integer []
      ==> ALL integer (CONS h t ** []) [first3]
      proof
        ALL integer (CONS h t) /\ ALL integer []
        ==> ALL integer
            (if t = [] then h ## [] else h ## [] ++ CONS (&0) (t ** [])) [sufficient] by exec_tactic "let lem01 =\n  UNDISCH\n    (SPECL [parse_term \"h:real\"; parse_term \"t:(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem02 =\n  UNDISCH\n    (SPECL [parse_term \"h':real\"; parse_term \"t':(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem03::lem04::[] = CONJUNCTS lem01 in\nlet lem05::lem06::[] = CONJUNCTS lem02 in\nthenl_ (ASM_CASES_TAC (parse_term \"(t:(real)list) = []\"))\n  [then_ (ASM_SIMP_TAC [ALL; poly_cmul]) (SIMP_TAC [poly_cmul]);\n  then_ (ASM_SIMP_TAC [ALL; poly_cmul; poly_add])\n    (SIMP_TAC [SPEC (parse_term \"0\") Pm_eqn4_lhs.N_IS_INT])]", hyp2;
      qed by exec_tactic "let lem01 =\n  UNDISCH\n    (SPECL [parse_term \"h:real\"; parse_term \"t:(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem02 =\n  UNDISCH\n    (SPECL [parse_term \"h':real\"; parse_term \"t':(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem03::lem04::[] = CONJUNCTS lem01 in\nlet lem05::lem06::[] = CONJUNCTS lem02 in SIMP_TAC [poly_mul]", hyp2, sufficient;
      now [second3]
        let h' be real;
        let t' be (real)list;
        assume ALL integer (CONS h t) /\ ALL integer t'
        ==> ALL integer (CONS h t ** t') [hyp3];
        thus ALL integer (CONS h t) /\ ALL integer (CONS h' t')
        ==> ALL integer (CONS h t ** CONS h' t')
        proof
          assume ALL integer (CONS h t) /\ ALL integer (CONS h' t') [hyp4];
          ALL integer (CONS h t) [part] by MESON_TAC, hyp4;
          ALL integer (CONS h' t') [part2] by MESON_TAC, hyp4;
          ALL integer
          (if t = []
           then h ## CONS h' t'
           else h ## CONS h' t' ++ CONS (&0) (t ** CONS h' t')) [sufficient2]
          proof
            cases;
            suppose (t = []) [case_hyp];
              integer (h * h') /\ ALL integer (h ## t') [sufficient3]
              proof
                thus integer (h * h') by exec_tactic "let lem01 =\n  UNDISCH\n    (SPECL [parse_term \"h:real\"; parse_term \"t:(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem02 =\n  UNDISCH\n    (SPECL [parse_term \"h':real\"; parse_term \"t':(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem03::lem04::[] = CONJUNCTS lem01 in\nlet lem05::lem06::[] = CONJUNCTS lem02 in\nlet lem07 = MATCH_MP INTEGER_MUL (CONJ lem03 lem05) in ACCEPT_TAC lem07", hyp2, hyp3, part, part2, case_hyp;
                thus ALL integer (h ## t') by exec_tactic "let lem01 =\n  UNDISCH\n    (SPECL [parse_term \"h:real\"; parse_term \"t:(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem02 =\n  UNDISCH\n    (SPECL [parse_term \"h':real\"; parse_term \"t':(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem03::lem04::[] = CONJUNCTS lem01 in\nlet lem05::lem06::[] = CONJUNCTS lem02 in\nlet lem08 = MATCH_MP Pm_eqn4_lhs.ALL_IS_INT_POLY_CMUL (CONJ lem03 lem06) in\nACCEPT_TAC lem08", hyp2, hyp3, part, part2, case_hyp;
              end;
            qed by exec_tactic "let lem01 =\n  UNDISCH\n    (SPECL [parse_term \"h:real\"; parse_term \"t:(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem02 =\n  UNDISCH\n    (SPECL [parse_term \"h':real\"; parse_term \"t':(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem03::lem04::[] = CONJUNCTS lem01 in\nlet lem05::lem06::[] = CONJUNCTS lem02 in ASM_SIMP_TAC [ALL; poly_cmul]", hyp2, hyp3, part, part2, case_hyp, sufficient3;
            suppose ~(t = []) [case_hyp2];
              ALL integer (h ## CONS h' t') /\
              ALL integer (CONS (&0) (t ** CONS h' t')) [sufficient5]
              proof
                thus ALL integer (h ## CONS h' t')
                proof
                  integer h /\ ALL integer (CONS h' t') [sufficient7]
                  proof
                    thus integer h by exec_tactic "let lem01 =\n  UNDISCH\n    (SPECL [parse_term \"h:real\"; parse_term \"t:(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem02 =\n  UNDISCH\n    (SPECL [parse_term \"h':real\"; parse_term \"t':(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem03::lem04::[] = CONJUNCTS lem01 in\nlet lem05::lem06::[] = CONJUNCTS lem02 in ACCEPT_TAC lem03", hyp2, hyp3, part, part2, case_hyp2;
                    thus ALL integer (CONS h' t') by exec_tactic "let lem01 =\n  UNDISCH\n    (SPECL [parse_term \"h:real\"; parse_term \"t:(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem02 =\n  UNDISCH\n    (SPECL [parse_term \"h':real\"; parse_term \"t':(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem03::lem04::[] = CONJUNCTS lem01 in\nlet lem05::lem06::[] = CONJUNCTS lem02 in ASM_SIMP_TAC []", hyp2, hyp3, part, part2, case_hyp2;
                  end;
                qed by exec_tactic "let lem01 =\n  UNDISCH\n    (SPECL [parse_term \"h:real\"; parse_term \"t:(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem02 =\n  UNDISCH\n    (SPECL [parse_term \"h':real\"; parse_term \"t':(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem03::lem04::[] = CONJUNCTS lem01 in\nlet lem05::lem06::[] = CONJUNCTS lem02 in\nMATCH_MP_TAC Pm_eqn4_lhs.ALL_IS_INT_POLY_CMUL", hyp2, hyp3, part, part2, case_hyp2, sufficient7;
                thus ALL integer (CONS (&0) (t ** CONS h' t'))
                proof
                  integer (&0) /\ ALL integer (t ** CONS h' t') [sufficient6]
                  proof
                    thus integer (&0) by exec_tactic "let lem01 =\n  UNDISCH\n    (SPECL [parse_term \"h:real\"; parse_term \"t:(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem02 =\n  UNDISCH\n    (SPECL [parse_term \"h':real\"; parse_term \"t':(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem03::lem04::[] = CONJUNCTS lem01 in\nlet lem05::lem06::[] = CONJUNCTS lem02 in\nACCEPT_TAC (SPEC (parse_term \"0\") Pm_eqn4_lhs.N_IS_INT)", hyp2, hyp3, part, part2, case_hyp2;
                    thus ALL integer (t ** CONS h' t') by exec_tactic "let lem01 =\n  UNDISCH\n    (SPECL [parse_term \"h:real\"; parse_term \"t:(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem02 =\n  UNDISCH\n    (SPECL [parse_term \"h':real\"; parse_term \"t':(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem03::lem04::[] = CONJUNCTS lem01 in\nlet lem05::lem06::[] = CONJUNCTS lem02 in\nlet lem09 =\n  ASSUME\n    (parse_term\n       \"! p2. ALL integer t /\\\\ ALL integer p2 ==> ALL integer (t ** p2)\") in\nlet lem10 = SPEC (parse_term \"(CONS h' t'):(real)list\") lem09 in\nASM_SIMP_TAC [lem04; lem10]", hyp2, hyp3, part, part2, case_hyp2;
                  end;
                qed by exec_tactic "let lem01 =\n  UNDISCH\n    (SPECL [parse_term \"h:real\"; parse_term \"t:(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem02 =\n  UNDISCH\n    (SPECL [parse_term \"h':real\"; parse_term \"t':(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem03::lem04::[] = CONJUNCTS lem01 in\nlet lem05::lem06::[] = CONJUNCTS lem02 in SIMP_TAC [ALL]", hyp2, hyp3, part, part2, case_hyp2, sufficient6;
              end;
              ALL integer (h ## CONS h' t' ++ CONS (&0) (t ** CONS h' t')) [sufficient4] by exec_tactic "let lem01 =\n  UNDISCH\n    (SPECL [parse_term \"h:real\"; parse_term \"t:(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem02 =\n  UNDISCH\n    (SPECL [parse_term \"h':real\"; parse_term \"t':(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem03::lem04::[] = CONJUNCTS lem01 in\nlet lem05::lem06::[] = CONJUNCTS lem02 in\nMATCH_MP_TAC Pm_eqn4_lhs.ALL_IS_INT_POLY_ADD", hyp2, hyp3, part, part2, case_hyp2, sufficient5;
            qed by exec_tactic "let lem01 =\n  UNDISCH\n    (SPECL [parse_term \"h:real\"; parse_term \"t:(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem02 =\n  UNDISCH\n    (SPECL [parse_term \"h':real\"; parse_term \"t':(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem03::lem04::[] = CONJUNCTS lem01 in\nlet lem05::lem06::[] = CONJUNCTS lem02 in ASM_SIMP_TAC []", hyp2, hyp3, part, part2, case_hyp2, sufficient4;
          end;
        qed by exec_tactic "let lem01 =\n  UNDISCH\n    (SPECL [parse_term \"h:real\"; parse_term \"t:(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem02 =\n  UNDISCH\n    (SPECL [parse_term \"h':real\"; parse_term \"t':(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem03::lem04::[] = CONJUNCTS lem01 in\nlet lem05::lem06::[] = CONJUNCTS lem02 in ONCE_REWRITE_TAC [poly_mul]", hyp2, hyp3, part, part2, sufficient2;
      end;
    qed by exec_tactic "let lem01 =\n  UNDISCH\n    (SPECL [parse_term \"h:real\"; parse_term \"t:(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem02 =\n  UNDISCH\n    (SPECL [parse_term \"h':real\"; parse_term \"t':(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem03::lem04::[] = CONJUNCTS lem01 in\nlet lem05::lem06::[] = CONJUNCTS lem02 in LIST_INDUCT_TAC", hyp2, first3, second3;
  end;
qed by exec_tactic "let lem01 =\n  UNDISCH\n    (SPECL [parse_term \"h:real\"; parse_term \"t:(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem02 =\n  UNDISCH\n    (SPECL [parse_term \"h':real\"; parse_term \"t':(real)list\"]\n       Pm_eqn4_lhs.ALL_IS_INT) in\nlet lem03::lem04::[] = CONJUNCTS lem01 in\nlet lem05::lem06::[] = CONJUNCTS lem02 in LIST_INDUCT_TAC", first, second2;
|miz}))
)
let NOT_POLY_MUL_ITER_NIL = PROVE(
    `! n . ~((poly_mul_iter (\i.[ -- &i; &1]) n) = [])`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:1459:4:Pm_eqn4_lhs.NOT_POLY_MUL_ITER_NIL:0", {miz|forall n. ~(poly_mul_iter (\i. [-- &i; &1]) n = [])
proof
  ~(poly_mul_iter (\i. [-- &i; &1]) 0 = []) [base] by SIMP_TAC [Pm_eqn5.POLY_MUL_ITER; NOT_CONS_NIL];
  now [step]
    let n be num;
    assume ~(poly_mul_iter (\i. [-- &i; &1]) n = []) [hyp];
    thus ~(poly_mul_iter (\i. [-- &i; &1]) (SUC n) = []) by exec_tactic "let lem02 =\n  SIMP_RULE [NOT_CONS_NIL]\n    (ISPEC (parse_term \"[ -- &(SUC n); &1]\") NOT_POLY_MUL_NIL) in\nlet lem03 = ISPEC (parse_term \"(poly_mul_iter (\\\\i.[ -- &i; &1]) n)\") lem02 in\nlet lem04 = UNDISCH lem03 in SIMP_TAC [Pm_eqn5.POLY_MUL_ITER; lem04]", hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}))
)

let ALL_IS_INT_POLY_MUL_ITER = PROVE(
    `! n. (ALL integer (poly_mul_iter (\i.[-- &i; &1]) n))`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.ALL_IS_INT_POLY_MUL",ALL_IS_INT_POLY_MUL; "Pm_eqn4_lhs.NEG_N_IS_INT",NEG_N_IS_INT; "Pm_eqn4_lhs.N_IS_INT",N_IS_INT] ("@binding:100/e_is_transcendental.ml:1470:4:Pm_eqn4_lhs.ALL_IS_INT_POLY_MUL_ITER:0", {miz|forall n. ALL integer (poly_mul_iter (\i. [-- &i; &1]) n)
proof
  ALL integer (poly_mul_iter (\i. [-- &i; &1]) 0) [base]
  proof
    (ALL integer [&1]) [sufficient] by (ONCE_REWRITE_TAC [ALL] THEN SIMP_TAC [ALL; Pm_eqn4_lhs.N_IS_INT]);
  qed by ONCE_REWRITE_TAC [Pm_eqn5.POLY_MUL_ITER], sufficient;
  now [step]
    let n be num;
    assume ALL integer (poly_mul_iter (\i. [-- &i; &1]) n) [hyp];
    thus ALL integer (poly_mul_iter (\i. [-- &i; &1]) (SUC n))
    proof
      ALL integer [-- &(SUC n); &1] /\
      ALL integer (poly_mul_iter (\i. [-- &i; &1]) n) [sufficient4]
      proof
        thus (ALL integer [-- &(SUC n); &1]) by exec_tactic "let FOOBAR_LEMMA =\n  PROVE\n    ((parse_term \"ALL integer [-- &(SUC n); &1]\"),\n      (then_ (SIMP_TAC [ALL])\n         (SIMP_TAC [Pm_eqn4_lhs.N_IS_INT; Pm_eqn4_lhs.NEG_N_IS_INT]))) in\nACCEPT_TAC FOOBAR_LEMMA", hyp;
        thus ALL integer (poly_mul_iter (\i. [-- &i; &1]) n) by ASM_SIMP_TAC [], hyp;
      end;
      ALL integer ([-- &(SUC n); &1] ** poly_mul_iter (\i. [-- &i; &1]) n) [sufficient3] by MATCH_MP_TAC Pm_eqn4_lhs.ALL_IS_INT_POLY_MUL, sufficient4;
      ALL integer
      ((\i. [-- &i; &1]) (SUC n) ** poly_mul_iter (\i. [-- &i; &1]) n) [sufficient2] by BETA_TAC, hyp, sufficient3;
    qed by ONCE_REWRITE_TAC [Pm_eqn5.POLY_MUL_ITER], sufficient2;
  end;
qed by INDUCT_TAC, base, step;
|miz}))
)

let ALL_IS_INT_POLY_EXP = PROVE(
    `!n p. (ALL integer p) ==> (ALL integer (poly_exp p n))`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.ALL_IS_INT_POLY_MUL",ALL_IS_INT_POLY_MUL; "Pm_eqn4_lhs.N_IS_INT",N_IS_INT] ("@binding:100/e_is_transcendental.ml:1484:4:Pm_eqn4_lhs.ALL_IS_INT_POLY_EXP:0", {miz|forall n p. ALL integer p ==> ALL integer (poly_exp p n)
proof
  forall p. ALL integer p ==> ALL integer (poly_exp p 0) [base]
  proof
    (forall p. ALL integer p ==> integer (&1) /\ ALL integer []) [sufficient2] by (ONCE_REWRITE_TAC [ALL] THEN SIMP_TAC [SPEC `1` Pm_eqn4_lhs.N_IS_INT]);
    (forall p. ALL integer p ==> ALL integer [&1]) [sufficient] by ONCE_REWRITE_TAC [ALL], sufficient2;
  qed by ONCE_REWRITE_TAC [poly_exp], sufficient;
  now [step]
    let n be num;
    assume forall p. ALL integer p ==> ALL integer (poly_exp p n) [hyp];
    thus forall p. ALL integer p ==> ALL integer (poly_exp p (SUC n))
    proof
      forall p. ALL integer p ==> ALL integer (p ** poly_exp p n) [sufficient3]
      proof
        let p be (real)list;
        assume ALL integer p [hyp2];
      qed by exec_tactic "let lem01 =\n  ASSUME (parse_term \"! p. ALL integer p ==> ALL integer (poly_exp p n)\") in\nlet lem02 = ASSUME (parse_term \" ALL integer p\") in\nlet lem03 = MP (SPEC_ALL lem01) lem02 in\nlet lem04 = CONJ lem02 lem03 in\nlet lem05 = MATCH_MP Pm_eqn4_lhs.ALL_IS_INT_POLY_MUL lem04 in\nACCEPT_TAC lem05", hyp, hyp2;
    qed by ONCE_REWRITE_TAC [poly_exp], sufficient3;
  end;
qed by INDUCT_TAC, base, step;
|miz}))
)

let BLAHBLAH = PROVE(
    `! p1 p2. (LENGTH p1 <= LENGTH p2) ==> (&0 ## p1 ++ p2) = p2`,
     (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:1498:4:Pm_eqn4_lhs.BLAHBLAH:0", {miz|forall p1 p2. LENGTH p1 <= LENGTH p2 ==> &0 ## p1 ++ p2 = p2
proof
  forall p2.
      LENGTH ([] :(real)list) <= LENGTH p2
      ==> &0 ## ([] :(real)list) ++ p2 = p2 [base] by SIMP_TAC [LENGTH; poly_cmul; poly_add];
  now [step]
    let h be real;
    let t be (real)list;
    assume forall p2. LENGTH t <= LENGTH p2 ==> &0 ## t ++ p2 = p2 [hyp];
    thus forall p2. LENGTH (CONS h t) <= LENGTH p2 ==> &0 ## CONS h t ++ p2 = p2
    proof
      LENGTH (CONS h t) <= LENGTH ([] :(real)list)
      ==> &0 ## CONS h t ++ ([] :(real)list) = ([] :(real)list) [base2] by (SIMP_TAC [LENGTH] THEN ARITH_TAC), hyp;
      now [step2]
        let h' be real;
        let t' be (real)list;
        thus LENGTH (CONS h t) <= LENGTH (CONS h' t')
        ==> &0 ## CONS h t ++ CONS h' t' = CONS h' t' by ASM_SIMP_TAC
          [poly_cmul;
          poly_add;
          NOT_CONS_NIL;
          HD;
          TL;
          REAL_ARITH `&0 * h + h' = h'`;
          LENGTH;
          ARITH_RULE `(SUC x) <= (SUC y) <=> x <= y`], hyp;
      end;
    qed by LIST_INDUCT_TAC, base2, step2;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}))
)

let BLAHBLAH3 = PROVE(
    `! n h t. (LENGTH t) <= LENGTH (poly_exp [&0;&1] n ** CONS h t)`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.BLAHBLAH",BLAHBLAH] ("@binding:100/e_is_transcendental.ml:1510:4:Pm_eqn4_lhs.BLAHBLAH3:0", {miz|forall n h t. LENGTH t <= LENGTH (poly_exp [&0; &1] n ** CONS h t)
proof
  forall h t. LENGTH t <= LENGTH (poly_exp [&0; &1] 0 ** CONS h t) [base] by (SIMP_TAC [poly_exp; poly_mul; poly_cmul; POLY_CMUL_LID; LENGTH] THEN ARITH_TAC);
  now [step]
    let n be num;
    assume forall h t. LENGTH t <= LENGTH (poly_exp [&0; &1] n ** CONS h t) [hyp];
    thus forall h t. LENGTH t <= LENGTH (poly_exp [&0; &1] (SUC n) ** CONS h t)
    proof
      forall h t. LENGTH t <= SUC (LENGTH (poly_exp [&0; &1] n ** CONS h t)) [sufficient2] by exec_tactic "let lem04 =\n  ASSUME\n    (parse_term \"! h t . LENGTH t <= LENGTH (poly_exp [&0;&1] n ** CONS h t)\") in\nlet lem05 = SPECL [parse_term \"h:real\"; parse_term \"t:(real)list\"] lem04 in\nlet lem06 = ARITH_RULE (parse_term \"!(x:num) y . x <= y ==> x <= SUC y\") in\nlet lem07 = MATCH_MP lem06 lem05 in\nlet lem08 = GEN_ALL lem07 in ACCEPT_TAC lem08", hyp;
      forall h t.
          LENGTH t <=
          SUC (LENGTH (&0 ## t ++ poly_exp [&0; &1] n ** CONS h t)) [sufficient] by ASM_SIMP_TAC [Pm_eqn4_lhs.BLAHBLAH], hyp, sufficient2;
    qed by SIMP_TAC
      [POLY_EXP_X_REC;
      poly_mul;
      NOT_POLY_EXP_X_NIL;
      poly_cmul;
      poly_add;
      NOT_CONS_NIL;
      LENGTH;
      TL], hyp, sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}))
)
let TELEVISION = PROVE (
    `!n p.(~ (p = [])) ==>  EL n (poly_exp [&0;&1] n ** p) = HD p`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.BLAHBLAH",BLAHBLAH; "Pm_eqn4_lhs.BLAHBLAH3",BLAHBLAH3] ("@binding:100/e_is_transcendental.ml:1523:4:Pm_eqn4_lhs.TELEVISION:0", {miz|forall n p. ~(p = []) ==> EL n (poly_exp [&0; &1] n ** p) = HD p
proof
  forall p. ~(p = []) ==> EL 0 (poly_exp [&0; &1] 0 ** p) = HD p [base]
  proof
    ~(([] :(real)list) = ([] :(real)list))
    ==> HD (&1 ## ([] :(real)list)) = HD ([] :(real)list) [base2] by SIMP_TAC [];
    now [step]
      let h be real;
      let t be (real)list;
      thus ~(CONS h t = []) ==> HD (&1 ## CONS h t) = HD (CONS h t) by SIMP_TAC [NOT_CONS_NIL; POLY_CMUL_LID];
    end;
    forall p. ~(p = []) ==> HD (&1 ## p) = HD p [sufficient] by LIST_INDUCT_TAC, base2, step;
  qed by SIMP_TAC [EL; poly_exp; POLY_MUL_CLAUSES], sufficient;
  now [step2]
    let n be num;
    assume forall p. ~(p = []) ==> EL n (poly_exp [&0; &1] n ** p) = HD p [hyp2];
    thus forall p.
        ~(p = []) ==> EL (SUC n) (poly_exp [&0; &1] (SUC n) ** p) = HD p
    proof
      ~(([] :(real)list) = ([] :(real)list))
      ==> EL n
          (TL
          (&0 ## ([] :(real)list) ++
           CONS (&0) (poly_exp [&0; &1] n ** ([] :(real)list)))) =
          HD ([] :(real)list) [base3] by SIMP_TAC [];
      now [step3]
        let h be real;
        let t be (real)list;
        assume ~(t = [])
        ==> EL n (TL (&0 ## t ++ CONS (&0) (poly_exp [&0; &1] n ** t))) = HD t [hyp3];
        thus ~(CONS h t = [])
        ==> EL n
            (TL
            (&0 ## CONS h t ++ CONS (&0) (poly_exp [&0; &1] n ** CONS h t))) =
            HD (CONS h t)
        proof
          EL n (&0 ## t ++ poly_exp [&0; &1] n ** CONS h t) = h [sufficient3] by exec_tactic "let lem = MATCH_MP Pm_eqn4_lhs.BLAHBLAH (SPEC_ALL Pm_eqn4_lhs.BLAHBLAH3) in\nASM_SIMP_TAC [lem; NOT_CONS_NIL; HD]", hyp2, hyp3;
        qed by SIMP_TAC [poly_cmul; poly_add; NOT_CONS_NIL; TL; HD], hyp2, hyp3, sufficient3;
      end;
      forall p.
          ~(p = [])
          ==> EL n (TL (&0 ## p ++ CONS (&0) (poly_exp [&0; &1] n ** p))) =
              HD p [sufficient2] by LIST_INDUCT_TAC, base3, step3;
    qed by SIMP_TAC [EL; POLY_EXP_X_REC; poly_mul; NOT_POLY_EXP_X_NIL], hyp2, sufficient2;
  end;
qed by INDUCT_TAC, base, step2;
|miz}))
)
let JOSHUA = PROVE(
    `!i n p.(~ (p = [])) /\ (i < n) ==>  EL i (poly_exp [&0;&1] n ** p) = &0`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.BLAHBLAH",BLAHBLAH; "Pm_eqn4_lhs.BLAHBLAH3",BLAHBLAH3] ("@binding:100/e_is_transcendental.ml:1537:4:Pm_eqn4_lhs.JOSHUA:0", {miz|forall i n p.
    ~(p = []) /\ i < n ==> EL i (poly_exp [&0; &1] n ** p) = &0
proof
  forall n p. ~(p = []) /\ 0 < n ==> EL 0 (poly_exp [&0; &1] n ** p) = &0 [base]
  proof
    forall p. ~(p = []) /\ 0 < 0 ==> EL 0 (poly_exp [&0; &1] 0 ** p) = &0 [base2] by ARITH_TAC;
    now [step]
      let n be num;
      assume forall p. ~(p = []) /\ 0 < n ==> EL 0 (poly_exp [&0; &1] n ** p) = &0 [hyp];
      thus forall p.
          ~(p = []) /\ 0 < SUC n
          ==> EL 0 (poly_exp [&0; &1] (SUC n) ** p) = &0
      proof
        ~(([] :(real)list) = ([] :(real)list)) /\ 0 < SUC n
        ==> EL 0 (poly_exp [&0; &1] (SUC n) ** ([] :(real)list)) = &0 [base3] by SIMP_TAC [];
        now [step2]
          let h be real;
          let t be (real)list;
          assume ~(t = []) /\ 0 < SUC n ==> EL 0 (poly_exp [&0; &1] (SUC n) ** t) = &0 [hyp2];
          thus ~(CONS h t = []) /\ 0 < SUC n
          ==> EL 0 (poly_exp [&0; &1] (SUC n) ** CONS h t) = &0 by (SIMP_TAC
            [POLY_EXP_X_REC;
            EL;
            HD;
            poly_mul;
            NOT_POLY_EXP_NIL;
            NOT_CONS_NIL;
            HD_POLY_ADD;
            poly_cmul] THEN REAL_ARITH_TAC), hyp, hyp2;
        end;
      qed by LIST_INDUCT_TAC, base3, step2;
    end;
  qed by INDUCT_TAC, base2, step;
  now [step3]
    let i be num;
    assume forall n p. ~(p = []) /\ i < n ==> EL i (poly_exp [&0; &1] n ** p) = &0 [hyp3];
    thus forall n p.
        ~(p = []) /\ SUC i < n
        ==> EL (SUC i) (poly_exp [&0; &1] n ** p) = &0
    proof
      forall p.
          ~(p = []) /\ SUC i < 0
          ==> EL (SUC i) (poly_exp [&0; &1] 0 ** p) = &0 [base4] by ARITH_TAC, hyp3;
      now [step4]
        let n be num;
        assume forall p.
            ~(p = []) /\ SUC i < n
            ==> EL (SUC i) (poly_exp [&0; &1] n ** p) = &0 [hyp4];
        thus forall p.
            ~(p = []) /\ SUC i < SUC n
            ==> EL (SUC i) (poly_exp [&0; &1] (SUC n) ** p) = &0
        proof
          ~(([] :(real)list) = ([] :(real)list)) /\ SUC i < SUC n
          ==> EL i
              (TL
              (&0 ## ([] :(real)list) ++
               CONS (&0) (poly_exp [&0; &1] n ** ([] :(real)list)))) =
              &0 [base5] by SIMP_TAC [];
          now [step5]
            let h be real;
            let t be (real)list;
            assume ~(t = []) /\ SUC i < SUC n
            ==> EL i (TL (&0 ## t ++ CONS (&0) (poly_exp [&0; &1] n ** t))) = &0 [hyp5];
            thus ~(CONS h t = []) /\ SUC i < SUC n
            ==> EL i
                (TL
                (&0 ## CONS h t ++ CONS (&0) (poly_exp [&0; &1] n ** CONS h t))) =
                &0
            proof
              SUC i < SUC n ==> EL i (poly_exp [&0; &1] n ** CONS h t) = &0 [sufficient2] by exec_tactic "let lem0002 =\n  ASSUME\n    (parse_term\n       \"! n p . ~(p = []) /\\\\ i < n ==> EL i (poly_exp [&0;&1] n ** p) = &0\") in\nlet lem0003 =\n  SIMP_RULE [NOT_CONS_NIL]\n    (SPECL [parse_term \"n:num\"; parse_term \"(CONS (h:real) t)\"] lem0002) in\nSIMP_TAC [ARITH_RULE (parse_term \"(SUC i) < (SUC n) <=> i < n\"); lem0003]", hyp3, hyp4, hyp5;
            qed by exec_tactic "let lem0000 =\n  SPECL\n    [parse_term \"t:(real)list\";\n    parse_term \"poly_exp [&0;&1] n ** (CONS h t)\"] Pm_eqn4_lhs.BLAHBLAH in\nlet lem0001 = MATCH_MP lem0000 (SPEC_ALL Pm_eqn4_lhs.BLAHBLAH3) in\nSIMP_TAC [poly_cmul; poly_add; NOT_CONS_NIL; TL; lem0001]", hyp3, hyp4, hyp5, sufficient2;
          end;
          forall p.
              ~(p = []) /\ SUC i < SUC n
              ==> EL i (TL (&0 ## p ++ CONS (&0) (poly_exp [&0; &1] n ** p))) =
                  &0 [sufficient] by LIST_INDUCT_TAC, base5, step5;
        qed by SIMP_TAC [EL; POLY_EXP_X_REC; poly_mul; NOT_POLY_EXP_NIL; NOT_CONS_NIL], hyp3, hyp4, sufficient;
      end;
    qed by INDUCT_TAC, base4, step4;
  end;
qed by INDUCT_TAC, base, step3;
|miz}))
)
let POLY_MUL_HD = PROVE(
    `! p1 p2. (~(p1 = []) /\ ~(p2 = [])) ==> (HD (p1 ** p2)) = (HD p1) * (HD p2)`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:1563:4:Pm_eqn4_lhs.POLY_MUL_HD:0", {miz|forall p1 p2.
    ~(p1 = []) /\ ~(p2 = []) ==> HD (p1 ** p2) = HD p1 * HD p2
proof
  forall p2.
      ~(([] :(real)list) = ([] :(real)list)) /\ ~(p2 = ([] :(real)list))
      ==> HD (([] :(real)list) ** p2) = HD ([] :(real)list) * HD p2 [base] by SIMP_TAC [];
  now [step]
    let h be real;
    let t be (real)list;
    assume forall p2. ~(t = []) /\ ~(p2 = []) ==> HD (t ** p2) = HD t * HD p2 [hyp];
    thus forall p2.
        ~(CONS h t = []) /\ ~(p2 = [])
        ==> HD (CONS h t ** p2) = HD (CONS h t) * HD p2
    proof
      ~(CONS h t = ([] :(real)list)) /\
      ~(([] :(real)list) = ([] :(real)list))
      ==> HD (CONS h t ** ([] :(real)list)) =
          HD (CONS h t) * HD ([] :(real)list) [base2] by SIMP_TAC [];
      now [step2]
        let h' be real;
        let t' be (real)list;
        assume ~(CONS h t = []) /\ ~(t' = [])
        ==> HD (CONS h t ** t') = HD (CONS h t) * HD t' [hyp2];
        thus ~(CONS h t = []) /\ ~(CONS h' t' = [])
        ==> HD (CONS h t ** CONS h' t') = HD (CONS h t) * HD (CONS h' t')
        proof
          HD
          (if t = []
           then h ## CONS h' t'
           else h ## CONS h' t' ++ CONS (&0) (t ** CONS h' t')) =
          HD (CONS h t) * HD (CONS h' t') [sufficient2]
          proof
            cases;
            suppose (t = []) [case_hyp];
            qed by ASM_SIMP_TAC [HD; poly_cmul], case_hyp;
            suppose ~(t = []) [case_hyp2];
              HD
              (if CONS (&0) (t ** CONS h' t') = []
               then CONS (h * h') (h ## t')
               else CONS (h * h' + &0) (h ## t' ++ TL (CONS (&0) (t ** CONS h' t')))) =
              h * h' [sufficient3] by (SIMP_TAC [NOT_CONS_NIL; HD] THEN REAL_ARITH_TAC), hyp, hyp2, case_hyp2;
            qed by ASM_SIMP_TAC [HD; poly_cmul; poly_add], hyp, hyp2, case_hyp2, sufficient3;
          end;
          HD (CONS h t ** CONS h' t') = HD (CONS h t) * HD (CONS h' t') [sufficient] by ONCE_REWRITE_TAC [poly_mul], sufficient2;
        qed by SIMP_TAC [NOT_CONS_NIL], hyp, hyp2, sufficient;
      end;
    qed by LIST_INDUCT_TAC, base2, step2;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}))
)
let POLY_MUL_ITER_HD_FACTORIAL = PROVE(
    `! n. (HD (poly_mul_iter (\i.[-- &i; &1]) n)) = ((-- &1) pow n) * (&(FACT n))`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.NOT_POLY_MUL_ITER_NIL",NOT_POLY_MUL_ITER_NIL; "Pm_eqn4_lhs.POLY_MUL_HD",POLY_MUL_HD] ("@binding:100/e_is_transcendental.ml:1578:4:Pm_eqn4_lhs.POLY_MUL_ITER_HD_FACTORIAL:0", {miz|!n. (HD (poly_mul_iter (\i. [-- &i; &1]) n) = -- &1 pow n * &(FACT n))
proof
  HD (poly_mul_iter (\i. [-- &i; &1]) 0) = -- &1 pow 0 * &(FACT 0) [base]
  proof
    HD [&1] = -- &1 pow 0 * &(FACT 0) [sufficient] by (SIMP_TAC [HD; FACT] THEN REAL_ARITH_TAC);
  qed by ONCE_REWRITE_TAC [Pm_eqn5.POLY_MUL_ITER], sufficient;
  now [step]
    let n be num;
    assume HD (poly_mul_iter (\i. [-- &i; &1]) n) = -- &1 pow n * &(FACT n) [hyp];
    thus HD (poly_mul_iter (\i. [-- &i; &1]) (SUC n)) =
    -- &1 pow SUC n * &(FACT (SUC n))
    proof
      -- &(SUC n) * --(-- &1 pow SUC n) * &(FACT n) =
      -- &1 pow SUC n * &(SUC n) * &(FACT n) [sufficient9] by REAL_ARITH_TAC, hyp;
      -- &(SUC n) * -- &1 pow n * &(FACT n) =
      -- &1 pow SUC n * &(SUC n) * &(FACT n) [sufficient8] by exec_tactic "let lem05 =\n  PROVE\n    ((parse_term \"!n. ((-- &1) pow n) = -- ((-- &1) pow (SUC n))\"),\n      (then_ (then_ STRIP_TAC (ONCE_REWRITE_TAC [pow])) REAL_ARITH_TAC)) in\nCONV_TAC (RATOR_CONV (ONCE_REWRITE_CONV [lem05]))", hyp, sufficient9;
      -- &(SUC n) * -- &1 pow n * &(FACT n) =
      -- &1 pow SUC n * &(SUC n * FACT n) [sufficient7] by ONCE_REWRITE_TAC [GSYM REAL_OF_NUM_MUL], sufficient8;
      -- &(SUC n) * -- &1 pow n * &(FACT n) =
      -- &1 pow SUC n * &(FACT (SUC n)) [sufficient6] by ONCE_REWRITE_TAC [FACT], sufficient7;
      -- &(SUC n) * HD (poly_mul_iter (\i. [-- &i; &1]) n) =
      -- &1 pow SUC n * &(FACT (SUC n)) [sufficient5] by ASM_SIMP_TAC [], hyp, sufficient6;
      HD [-- &(SUC n); &1] * HD (poly_mul_iter (\i. [-- &i; &1]) n) =
      -- &1 pow SUC n * &(FACT (SUC n)) [sufficient4] by ONCE_REWRITE_TAC [HD], sufficient5;
      HD ([-- &(SUC n); &1] ** poly_mul_iter (\i. [-- &i; &1]) n) =
      -- &1 pow SUC n * &(FACT (SUC n)) [sufficient3] by exec_tactic "let lem01 =\n  PROVE ((parse_term \"~([-- &(SUC n); &1] = [])\"), (SIMP_TAC [NOT_CONS_NIL])) in\nlet lem02 =\n  ISPECL\n    [parse_term \"[-- &(SUC n); &1]\";\n    parse_term \"poly_mul_iter (\\\\i.[-- &i; &1]) n\"] Pm_eqn4_lhs.POLY_MUL_HD in\nlet lem03 = CONJ lem01 (SPEC_ALL Pm_eqn4_lhs.NOT_POLY_MUL_ITER_NIL) in\nlet lem04 = MP lem02 lem03 in ONCE_REWRITE_TAC [lem04]", hyp, sufficient4;
      HD ((\i. [-- &i; &1]) (SUC n) ** poly_mul_iter (\i. [-- &i; &1]) n) =
      -- &1 pow SUC n * &(FACT (SUC n)) [sufficient2] by BETA_TAC, hyp, sufficient3;
    qed by ONCE_REWRITE_TAC [Pm_eqn5.POLY_MUL_ITER], sufficient2;
  end;
qed by INDUCT_TAC, base, step;
|miz}))
)
let PLANETMATH_THM_5_1 =  PROVE(
    `! n p.
       p > 0 ==>
       n > 0 ==>
       ? As .
          ((g n p) = (&1/(&(FACT (p  - 1)))) ## As)
       /\ (! i. i< (p-1) ==> (EL i As) = &0)
       /\ ((EL (p-1) As) = ((-- &1) pow (n * p)) * ((&(FACT n)) pow p))
       /\ (ALL integer As)`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.ALL_IS_INT_POLY_EXP",ALL_IS_INT_POLY_EXP; "Pm_eqn4_lhs.ALL_IS_INT_POLY_MUL",ALL_IS_INT_POLY_MUL; "Pm_eqn4_lhs.ALL_IS_INT_POLY_MUL_ITER",ALL_IS_INT_POLY_MUL_ITER; "Pm_eqn4_lhs.BLAHBLAH3",BLAHBLAH3; "Pm_eqn4_lhs.JOSHUA",JOSHUA; "Pm_eqn4_lhs.NOT_POLY_MUL_ITER_NIL",NOT_POLY_MUL_ITER_NIL; "Pm_eqn4_lhs.N_IS_INT",N_IS_INT; "Pm_eqn4_lhs.POLY_MUL_ITER_HD_FACTORIAL",POLY_MUL_ITER_HD_FACTORIAL; "Pm_eqn4_lhs.TELEVISION",TELEVISION] ("@binding:100/e_is_transcendental.ml:1599:4:Pm_eqn4_lhs.PLANETMATH_THM_5_1:0", {miz|!n p. (p > 0
==> n > 0
==> (exists As.
         g n p = &1 / &(FACT (p - 1)) ## As /\
         (forall i. i < p - 1 ==> EL i As = &0) /\
         EL (p - 1) As = -- &1 pow (n * p) * &(FACT n) pow p /\
         ALL integer As))
proof
  let n p be num;
  assume p > 0 [hyp];
  assume n > 0 [hyp2];
  take poly_exp [&0; &1] (p - 1) **
  poly_exp (poly_mul_iter (\i. [-- &i; &1]) n) p;
  thus g n p =
  &1 / &(FACT (p - 1)) ##
  (poly_exp [&0; &1] (p - 1) **
   poly_exp (poly_mul_iter (\i. [-- &i; &1]) n) p) by (ONCE_REWRITE_TAC [Pm_eqn5.PLANETMATH_EQN_5] THEN SIMP_TAC []), hyp, hyp2;
  thus (forall i.
       i < p - 1
       ==> EL i
           (poly_exp [&0; &1] (p - 1) **
            poly_exp (poly_mul_iter (\i. [-- &i; &1]) n) p) =
           &0) /\
  EL (p - 1)
  (poly_exp [&0; &1] (p - 1) **
   poly_exp (poly_mul_iter (\i. [-- &i; &1]) n) p) =
  -- &1 pow (n * p) * &(FACT n) pow p /\
  ALL integer
  (poly_exp [&0; &1] (p - 1) **
   poly_exp (poly_mul_iter (\i. [-- &i; &1]) n) p)
  proof
    thus forall i.
        i < p - 1
        ==> EL i
            (poly_exp [&0; &1] (p - 1) **
             poly_exp (poly_mul_iter (\i. [-- &i; &1]) n) p) =
            &0 by exec_tactic "let lem10 =\n  SPECL\n    [parse_term \"i:num\";\n    parse_term \"p - 1\";\n    parse_term \"poly_exp (poly_mul_iter (\\\\i. [ -- &i; &1]) n ) p\"]\n    Pm_eqn4_lhs.JOSHUA in\nlet lem11 =\n  SIMP_RULE [Pm_eqn4_lhs.NOT_POLY_MUL_ITER_NIL; NOT_POLY_EXP_NIL] lem10 in\nSIMP_TAC [lem11]", hyp, hyp2;
    thus EL (p - 1)
    (poly_exp [&0; &1] (p - 1) **
     poly_exp (poly_mul_iter (\i. [-- &i; &1]) n) p) =
    -- &1 pow (n * p) * &(FACT n) pow p /\
    ALL integer
    (poly_exp [&0; &1] (p - 1) **
     poly_exp (poly_mul_iter (\i. [-- &i; &1]) n) p)
    proof
      thus EL (p - 1)
      (poly_exp [&0; &1] (p - 1) **
       poly_exp (poly_mul_iter (\i. [-- &i; &1]) n) p) =
      -- &1 pow (n * p) * &(FACT n) pow p
      proof
        HD (poly_exp (poly_mul_iter (\i. [-- &i; &1]) 0) p) =
        -- &1 pow (0 * p) * &(FACT 0) pow p [base] by SIMP_TAC
          [NOT_CONS_NIL;
          HD_POLY_EXP;
          HD;
          Pm_eqn5.POLY_MUL_ITER;
          FACT;
          pow;
          REAL_POW_ONE;
          ARITH_RULE `0 * p = 0`;
          REAL_ARITH `&1 * &1 = &1`];
        now [step]
          let n' be num;
          thus HD (poly_exp (poly_mul_iter (\i. [-- &i; &1]) (SUC n')) p) =
          -- &1 pow (SUC n' * p) * &(FACT (SUC n')) pow p by SIMP_TAC [HD_POLY_EXP; Pm_eqn4_lhs.NOT_POLY_MUL_ITER_NIL; Pm_eqn4_lhs.POLY_MUL_ITER_HD_FACTORIAL; REAL_POW_MUL; REAL_POW_POW; Pm_eqn4_lhs.BLAHBLAH3];
        end;
        forall n.
            HD (poly_exp (poly_mul_iter (\i. [-- &i; &1]) n) p) =
            -- &1 pow (n * p) * &(FACT n) pow p [sufficient2] by INDUCT_TAC, base, step;
        HD (poly_exp (poly_mul_iter (\i. [-- &i; &1]) n) p) =
        -- &1 pow (n * p) * &(FACT n) pow p [sufficient] by SPEC_TAC (`n:num`, `n:num`), hyp, hyp2, sufficient2;
      qed by exec_tactic "let lem08 =\n  SPECL\n    [parse_term \"p-1\";\n    parse_term \"poly_exp (poly_mul_iter (\\\\i.[-- &i; &1]) n) p\"]\n    Pm_eqn4_lhs.TELEVISION in\nlet lem09 =\n  SIMP_RULE [NOT_POLY_EXP_NIL; Pm_eqn4_lhs.NOT_POLY_MUL_ITER_NIL] lem08 in\nONCE_REWRITE_TAC [lem09]", hyp, hyp2, sufficient;
      thus ALL integer
      (poly_exp [&0; &1] (p - 1) **
       poly_exp (poly_mul_iter (\i. [-- &i; &1]) n) p) by exec_tactic "let lem01 =\n  SPECL\n    [parse_term \"poly_exp [&0;&1] (p - 1)\";\n    parse_term \"poly_exp (poly_mul_iter (\\\\i.[-- &i; &1]) n) p\"]\n    Pm_eqn4_lhs.ALL_IS_INT_POLY_MUL in\nlet lem02 =\n  SPECL [parse_term \"p-1\"; parse_term \"[&0;&1]\"]\n    Pm_eqn4_lhs.ALL_IS_INT_POLY_EXP in\nlet lem03 =\n  PROVE\n    ((parse_term \"ALL integer [&0;&1]\"),\n      (then_ (REWRITE_TAC [ALL]) (SIMP_TAC [Pm_eqn4_lhs.N_IS_INT]))) in\nlet lem04 = MP lem02 lem03 in\nlet lem05 =\n  SPECL [parse_term \"p:num\"; parse_term \"poly_mul_iter (\\\\i.[-- &i; &1]) n\"]\n    Pm_eqn4_lhs.ALL_IS_INT_POLY_EXP in\nlet lem06 = MP lem05 (SPEC_ALL Pm_eqn4_lhs.ALL_IS_INT_POLY_MUL_ITER) in\nlet lem07 = MP lem01 (CONJ lem04 lem06) in ACCEPT_TAC lem07", hyp, hyp2;
    end;
  end;
end;
|miz}))
)
let as_def =
    let ll01 = SPEC_ALL PLANETMATH_THM_5_1 in
    let FO_LEMMA1 = PROVE(`((p > 0) ==> (n > 0) ==> (? z. C p n z))
                            <=> (? z. (p > 0) ==> (n > 0) ==> C p n z)`,MESON_TAC[]) in
    let ll02 = GEN_ALL (SIMP_RULE [FO_LEMMA1] ll01) in
    let ll03 = ONCE_REWRITE_RULE [SKOLEM_CONV (concl ll02)] ll02 in
    new_specification ["As"] ll03
(* split up def of As into its four conjuncts *)
let g_eq_As
    = (Miz3_inline.theorem ~facts:["Pm_eqn4_lhs.as_def",as_def] "@binding:100/e_is_transcendental.ml:1645:4:Pm_eqn4_lhs.g_eq_As:0" {miz|forall n p. p > 0 ==> n > 0 ==> g n p = &1 / &(FACT (p - 1)) ## As n p by MESON_TAC, Pm_eqn4_lhs.as_def;
|miz})
let prefix_As_zero
    = (Miz3_inline.theorem ~facts:["Pm_eqn4_lhs.as_def",as_def] "@binding:100/e_is_transcendental.ml:1647:4:Pm_eqn4_lhs.prefix_As_zero:0" {miz|forall n p.
    p > 0 ==> n > 0 ==> (forall i. i < p - 1 ==> EL i (As n p) = &0) by MESON_TAC, Pm_eqn4_lhs.as_def;
|miz})
let fact_As
    = (Miz3_inline.theorem ~facts:["Pm_eqn4_lhs.as_def",as_def] "@binding:100/e_is_transcendental.ml:1649:4:Pm_eqn4_lhs.fact_As:0" {miz|!n p. (p > 0
==> n > 0
==> EL (p - 1) (As n p) = -- &1 pow (n * p) * &(FACT n) pow p) by MESON_TAC, Pm_eqn4_lhs.as_def;
|miz})
let ALL_integer_As
    = (Miz3_inline.theorem ~facts:["Pm_eqn4_lhs.as_def",as_def] "@binding:100/e_is_transcendental.ml:1651:4:Pm_eqn4_lhs.ALL_integer_As:0" {miz|forall n p. p > 0 ==> n > 0 ==> ALL integer (As n p) by MESON_TAC, Pm_eqn4_lhs.as_def;
|miz})

let POLY_DIFF_AUX_LEM1 = PROVE(
    `! i p k. i < (LENGTH p) ==> EL i (poly_diff_aux k p) = (EL i p) * &(i + k)`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:1654:4:Pm_eqn4_lhs.POLY_DIFF_AUX_LEM1:0", {miz|forall i p k.
    i < LENGTH p ==> EL i (poly_diff_aux k p) = EL i p * &(i + k)
proof
  forall p k.
      0 < LENGTH p ==> EL 0 (poly_diff_aux k p) = EL 0 p * &(0 + k) [base]
  proof
    forall k.
        0 < LENGTH ([] :(real)list)
        ==> EL 0 (poly_diff_aux k ([] :(real)list)) =
            EL 0 ([] :(real)list) * &(0 + k) [base2] by (SIMP_TAC [poly_diff_aux; LENGTH] THEN ARITH_TAC);
    now [step]
      let h be real;
      let t be (real)list;
      assume forall k. 0 < LENGTH t ==> EL 0 (poly_diff_aux k t) = EL 0 t * &(0 + k) [hyp];
      thus forall k.
          0 < LENGTH (CONS h t)
          ==> EL 0 (poly_diff_aux k (CONS h t)) = EL 0 (CONS h t) * &(0 + k) by (SIMP_TAC
        [poly_diff_aux;
        ARITH_RULE `0 + k = k`;
        poly_diff;
        LENGTH;
        EL;
        HD;
        TL] THEN REAL_ARITH_TAC), hyp;
    end;
  qed by LIST_INDUCT_TAC, base2, step;
  now [step2]
    let i be num;
    assume forall p k.
        i < LENGTH p ==> EL i (poly_diff_aux k p) = EL i p * &(i + k) [hyp2];
    thus forall p k.
        SUC i < LENGTH p
        ==> EL (SUC i) (poly_diff_aux k p) = EL (SUC i) p * &(SUC i + k)
    proof
      forall k.
          SUC i < LENGTH ([] :(real)list)
          ==> EL (SUC i) (poly_diff_aux k ([] :(real)list)) =
              EL (SUC i) ([] :(real)list) * &(SUC i + k) [base3] by (SIMP_TAC [LENGTH] THEN ARITH_TAC), hyp2;
      now [step3]
        let h be real;
        let t be (real)list;
        assume forall k.
            SUC i < LENGTH t
            ==> EL (SUC i) (poly_diff_aux k t) = EL (SUC i) t * &(SUC i + k) [hyp3];
        thus forall k.
            SUC i < LENGTH (CONS h t)
            ==> EL (SUC i) (poly_diff_aux k (CONS h t)) =
                EL (SUC i) (CONS h t) * &(SUC i + k)
        proof
          forall k.
              SUC i < LENGTH (CONS h t)
              ==> EL i (poly_diff_aux (SUC k) t) = EL i t * &(SUC i + k) [sufficient]
          proof
            let k be num;
          qed by exec_tactic "let lem0001 =\n  ASSUME\n    (parse_term\n       \"! p k . i < LENGTH p ==> EL i (poly_diff_aux k p ) = EL i p * &(i + k)\") in\nlet lem0002 = SPECL [parse_term \" t:(real)list\"; parse_term \"SUC k\"] lem0001 in\nlet lem0003 =\n  PROVE\n    ((parse_term \"SUC i < LENGTH (CONS (h:real) t) <=> i < LENGTH t\"),\n      (then_ (SIMP_TAC [LENGTH]) ARITH_TAC)) in\nSIMP_TAC [lem0003; lem0002; ARITH_RULE (parse_term \"i + SUC k = SUC i + k\")]", hyp2, hyp3;
        qed by SIMP_TAC [poly_diff_aux; EL; TL], hyp2, hyp3, sufficient;
      end;
    qed by LIST_INDUCT_TAC, base3, step3;
  end;
qed by INDUCT_TAC, base, step2;
|miz}))
)
let EL_POLY_DIFF = PROVE(
    `! i p. i < (LENGTH (poly_diff p)) ==> EL i (poly_diff p) = (EL (SUC i) p) * &(SUC i)`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.POLY_DIFF_AUX_LEM1",POLY_DIFF_AUX_LEM1] ("@binding:100/e_is_transcendental.ml:1669:4:Pm_eqn4_lhs.EL_POLY_DIFF:0", {miz|forall i p.
    i < LENGTH (poly_diff p)
    ==> EL i (poly_diff p) = EL (SUC i) p * &(SUC i)
proof
  forall p.
      0 < LENGTH (poly_diff p)
      ==> EL 0 (poly_diff p) = EL (SUC 0) p * &(SUC 0) [base]
  proof
    0 < LENGTH (poly_diff [])
    ==> EL 0 (poly_diff []) = EL (SUC 0) [] * &(SUC 0) [base2] by (SIMP_TAC [LENGTH; poly_diff] THEN ARITH_TAC);
    now [step]
      let h be real;
      let t be (real)list;
      assume 0 < LENGTH (poly_diff t)
      ==> EL 0 (poly_diff t) = EL (SUC 0) t * &(SUC 0) [hyp];
      thus 0 < LENGTH (poly_diff (CONS h t))
      ==> EL 0 (poly_diff (CONS h t)) = EL (SUC 0) (CONS h t) * &(SUC 0)
      proof
        (0 < LENGTH (poly_diff_aux 1 []) ==> HD (poly_diff_aux 1 []) = HD []) [base3] by SIMP_TAC [LENGTH; poly_diff_aux];
        now [step2]
          let h be real;
          let t' be (real)list;
          thus 0 < LENGTH (poly_diff_aux 1 (CONS h t'))
          ==> HD (poly_diff_aux 1 (CONS h t')) = HD (CONS h t') by SIMP_TAC [HD; poly_diff_aux; REAL_ARITH `&1 * h = h`];
        end;
        forall t.
            0 < LENGTH (poly_diff_aux 1 t) ==> HD (poly_diff_aux 1 t) = HD t [sufficient2] by LIST_INDUCT_TAC, base3, step2;
        0 < LENGTH (poly_diff_aux 1 t) ==> HD (poly_diff_aux 1 t) = HD t [sufficient] by SPEC_TAC (`t:(real)list`, `t:(real)list`), hyp, sufficient2;
      qed by SIMP_TAC
        [LENGTH;
        PRE;
        EL;
        HD;
        TL;
        ARITH_RULE `SUC 0 = 1`;
        REAL_ARITH `x * &1 = x`;
        poly_diff;
        NOT_CONS_NIL], hyp, sufficient;
    end;
  qed by LIST_INDUCT_TAC, base2, step;
  now [step3]
    let i be num;
    assume forall p.
        i < LENGTH (poly_diff p)
        ==> EL i (poly_diff p) = EL (SUC i) p * &(SUC i) [hyp3];
    thus forall p.
        SUC i < LENGTH (poly_diff p)
        ==> EL (SUC i) (poly_diff p) = EL (SUC (SUC i)) p * &(SUC (SUC i))
    proof
      SUC i < LENGTH (poly_diff [])
      ==> EL (SUC i) (poly_diff []) = EL (SUC (SUC i)) [] * &(SUC (SUC i)) [base4] by (SIMP_TAC [LENGTH; HD; poly_diff; REAL_ARITH `&1 * h = h`] THEN ARITH_TAC), hyp3;
      now [step4]
        let h be real;
        let t be (real)list;
        assume SUC i < LENGTH (poly_diff t)
        ==> EL (SUC i) (poly_diff t) = EL (SUC (SUC i)) t * &(SUC (SUC i)) [hyp4];
        thus SUC i < LENGTH (poly_diff (CONS h t))
        ==> EL (SUC i) (poly_diff (CONS h t)) =
            EL (SUC (SUC i)) (CONS h t) * &(SUC (SUC i))
        proof
          SUC i < LENGTH t
          ==> EL i (TL t) * &(SUC i + 1) = EL i (TL t) * &(SUC (SUC i)) [sufficient4] by ARITH_TAC, hyp3, hyp4;
          SUC i < LENGTH t
          ==> EL (SUC i) (poly_diff_aux 1 t) =
              EL (SUC (SUC i)) (CONS h t) * &(SUC (SUC i)) [sufficient3] by exec_tactic "let lem01 =\n  SPECL [parse_term \"SUC i\"; parse_term \"t:(real)list\"; parse_term \"1\"]\n    Pm_eqn4_lhs.POLY_DIFF_AUX_LEM1 in\nSIMP_TAC [lem01; EL; TL]", hyp3, hyp4, sufficient4;
        qed by SIMP_TAC [poly_diff; NOT_CONS_NIL; TL; LENGTH_POLY_DIFF_AUX], hyp3, hyp4, sufficient3;
      end;
    qed by LIST_INDUCT_TAC, base4, step4;
  end;
qed by INDUCT_TAC, base, step3;
|miz}))
)
let POLY_AT_ZERO = PROVE(
    `!p .(~(p = [])) ==> poly p (&0) = HD p`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:1685:4:Pm_eqn4_lhs.POLY_AT_ZERO:0", {miz|forall p. ~(p = []) ==> poly p (&0) = HD p
proof
  ~(([] :(real)list) = ([] :(real)list))
  ==> poly ([] :(real)list) (&0) = HD ([] :(real)list) [base] by SIMP_TAC [];
  now [step]
    let h be real;
    let t be (real)list;
    assume ~(t = []) ==> poly t (&0) = HD t [hyp];
    thus ~(CONS h t = []) ==> poly (CONS h t) (&0) = HD (CONS h t) by (SIMP_TAC [poly; HD] THEN REAL_ARITH_TAC), hyp;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}))
)
let PDI_POLY_DIFF_COMM = PROVE(
    `! p n.(poly_diff_iter (poly_diff p) n) = (poly_diff (poly_diff_iter p n))`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:1689:4:Pm_eqn4_lhs.PDI_POLY_DIFF_COMM:0", {miz|forall p n.
    poly_diff_iter (poly_diff p) n = poly_diff (poly_diff_iter p n)
proof
  let p be (real)list;
  poly_diff_iter (poly_diff p) 0 = poly_diff (poly_diff_iter p 0) [base] by SIMP_TAC [Pm_lemma1.PDI_DEF];
  now [step]
    let n be num;
    assume poly_diff_iter (poly_diff p) n = poly_diff (poly_diff_iter p n) [hyp];
    thus poly_diff_iter (poly_diff p) (SUC n) =
    poly_diff (poly_diff_iter p (SUC n)) by (ONCE_REWRITE_TAC [Pm_lemma1.PDI_DEF] THEN ASM_SIMP_TAC []), hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}))
)
let EL_PDI_AT_ZERO = PROVE(
     `!i p. (i < (LENGTH p))
         ==> ( poly (poly_diff_iter p i) (&0)) = ((EL i p) * (&(FACT i)))`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.EL_POLY_DIFF",EL_POLY_DIFF; "Pm_eqn4_lhs.PDI_POLY_DIFF_COMM",PDI_POLY_DIFF_COMM; "Pm_eqn4_lhs.POLY_AT_ZERO",POLY_AT_ZERO] ("@binding:100/e_is_transcendental.ml:1695:4:Pm_eqn4_lhs.EL_PDI_AT_ZERO:0", {miz|forall i p.
    i < LENGTH p
    ==> poly (poly_diff_iter p i) (&0) = EL i p * &(FACT i)
proof
  forall p.
      0 < LENGTH p
      ==> poly (poly_diff_iter p 0) (&0) = EL 0 p * &(FACT 0) [base]
  proof
    0 < LENGTH ([] :(real)list)
    ==> poly (poly_diff_iter ([] :(real)list) 0) (&0) =
        EL 0 ([] :(real)list) * &(FACT 0) [base2] by (SIMP_TAC [LENGTH] THEN ARITH_TAC);
    now [step]
      let h be real;
      let t be (real)list;
      assume 0 < LENGTH t ==> poly (poly_diff_iter t 0) (&0) = EL 0 t * &(FACT 0) [hyp];
      thus 0 < LENGTH (CONS h t)
      ==> poly (poly_diff_iter (CONS h t) 0) (&0) =
          EL 0 (CONS h t) * &(FACT 0) by (SIMP_TAC
        [Pm_lemma1.PDI_DEF; FACT; EL; NOT_CONS_NIL; Pm_eqn4_lhs.POLY_AT_ZERO] THEN REAL_ARITH_TAC), hyp;
    end;
  qed by LIST_INDUCT_TAC, base2, step;
  now [step2]
    let i be num;
    assume forall p.
        i < LENGTH p
        ==> poly (poly_diff_iter p i) (&0) = EL i p * &(FACT i) [hyp2];
    thus forall p.
        SUC i < LENGTH p
        ==> poly (poly_diff_iter p (SUC i)) (&0) =
            EL (SUC i) p * &(FACT (SUC i))
    proof
      SUC i < LENGTH ([] :(real)list)
      ==> poly (poly_diff_iter ([] :(real)list) (SUC i)) (&0) =
          EL (SUC i) ([] :(real)list) * &(FACT (SUC i)) [base3] by (SIMP_TAC [LENGTH] THEN ARITH_TAC), hyp2;
      now [step3]
        let h be real;
        let t be (real)list;
        assume SUC i < LENGTH t
        ==> poly (poly_diff_iter t (SUC i)) (&0) =
            EL (SUC i) t * &(FACT (SUC i)) [hyp3];
        thus SUC i < LENGTH (CONS h t)
        ==> poly (poly_diff_iter (CONS h t) (SUC i)) (&0) =
            EL (SUC i) (CONS h t) * &(FACT (SUC i))
        proof
          i < LENGTH t
          ==> EL i (poly_diff (CONS h t)) * &(FACT i) =
              EL (SUC i) (CONS h t) * &(FACT (SUC i)) [sufficient] by exec_tactic "let lem06 =\n  PROVE\n    ((parse_term \"i < LENGTH t ==> i < LENGTH (poly_diff (CONS h t))\"),\n      (SIMP_TAC [LENGTH_POLY_DIFF; PRE; LENGTH])) in\nSIMP_TAC\n  [lem06;\n  Pm_eqn4_lhs.EL_POLY_DIFF;\n  FACT;\n  REAL_OF_NUM_MUL;\n  GSYM REAL_MUL_ASSOC]", hyp2, hyp3;
        qed by exec_tactic "let lem03 =\n  PROVE\n    ((parse_term \"SUC i < LENGTH (CONS (h:real) t) <=> i < LENGTH t\"),\n      (then_ (SIMP_TAC [LENGTH]) ARITH_TAC)) in\nlet lem04 =\n  ASSUME\n    (parse_term\n       \"!p . i < LENGTH p ==> poly (poly_diff_iter p i) (&0) = EL i p * &(FACT i)\") in\nlet lem05 =\n  SIMP_RULE [LENGTH_POLY_DIFF; LENGTH; PRE]\n    (SPEC (parse_term \"poly_diff (CONS h t)\") lem04) in\nSIMP_TAC\n  [Pm_lemma1.PDI_DEF; GSYM Pm_eqn4_lhs.PDI_POLY_DIFF_COMM; lem03; lem05]", hyp2, hyp3, sufficient;
      end;
    qed by LIST_INDUCT_TAC, base3, step3;
  end;
qed by INDUCT_TAC, base, step2;
|miz}))
)
let EL_PDI_AT_ZERO2 = PROVE(
    `!i p. ((~ (p = [])) /\ (i <= (LENGTH p) - 1)) ==> ( poly (poly_diff_iter p i) (&0)) = ((EL i p) * (&(FACT i)))`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.EL_PDI_AT_ZERO",EL_PDI_AT_ZERO] ("@binding:100/e_is_transcendental.ml:1712:4:Pm_eqn4_lhs.EL_PDI_AT_ZERO2:0", {miz|forall i p.
    ~(p = []) /\ i <= LENGTH p - 1
    ==> poly (poly_diff_iter p i) (&0) = EL i p * &(FACT i)
proof
  let i be num;
  ~(([] :(real)list) = ([] :(real)list)) /\
  i <= LENGTH ([] :(real)list) - 1
  ==> poly (poly_diff_iter ([] :(real)list) i) (&0) =
      EL i ([] :(real)list) * &(FACT i) [base] by SIMP_TAC
    [NOT_CONS_NIL;
    LENGTH;
    ARITH_RULE `(i <= (SUC x) -1) <=> (i < (SUC x))`;
    Pm_eqn4_lhs.EL_PDI_AT_ZERO];
  now [step]
    let h be real;
    let t be (real)list;
    thus ~(CONS h t = []) /\ i <= LENGTH (CONS h t) - 1
    ==> poly (poly_diff_iter (CONS h t) i) (&0) =
        EL i (CONS h t) * &(FACT i) by SIMP_TAC
      [NOT_CONS_NIL;
      LENGTH;
      ARITH_RULE `(i <= (SUC x) -1) <=> (i < (SUC x))`;
      Pm_eqn4_lhs.EL_PDI_AT_ZERO];
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}))
)
let POLY_CMUL_PDI = PROVE(
    `!p c i. (poly_diff_iter (c ## p) i) = c ##(poly_diff_iter p i)`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:1717:4:Pm_eqn4_lhs.POLY_CMUL_PDI:0", {miz|forall p c i. poly_diff_iter (c ## p) i = c ## poly_diff_iter p i
proof
  let p be (real)list;
  let c be real;
  poly_diff_iter (c ## p) 0 = c ## poly_diff_iter p 0 [base] by ASM_SIMP_TAC [Pm_lemma1.PDI_DEF; POLY_CMUL_POLY_DIFF];
  now [step]
    let i be num;
    assume poly_diff_iter (c ## p) i = c ## poly_diff_iter p i [hyp];
    thus poly_diff_iter (c ## p) (SUC i) = c ## poly_diff_iter p (SUC i) by ASM_SIMP_TAC [Pm_lemma1.PDI_DEF; POLY_CMUL_POLY_DIFF], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}))
)
let LENGTH_g = PROVE(
    `! n p . (LENGTH (g n p)) >= p `,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.NOT_POLY_MUL_ITER_NIL",NOT_POLY_MUL_ITER_NIL] ("@binding:100/e_is_transcendental.ml:1721:4:Pm_eqn4_lhs.LENGTH_g:0", {miz|forall n p. LENGTH (g n p) >= p
proof
  forall n p.
      LENGTH
      (poly_exp [&0; &1] (p - 1) **
       poly_exp (poly_mul_iter (\i. [-- &i; &1]) n) p) >=
      p [sufficient]
  proof
    let n be num;
    LENGTH
    (poly_exp [&0; &1] (0 - 1) **
     poly_exp (poly_mul_iter (\i. [-- &i; &1]) n) 0) >=
    0 [base] by ARITH_TAC;
    now [step]
      let p be num;
      assume LENGTH
      (poly_exp [&0; &1] (p - 1) **
       poly_exp (poly_mul_iter (\i. [-- &i; &1]) n) p) >=
      p [hyp];
      thus LENGTH
      (poly_exp [&0; &1] (SUC p - 1) **
       poly_exp (poly_mul_iter (\i. [-- &i; &1]) n) (SUC p)) >=
      SUC p by exec_tactic "let lem00 = ARITH_RULE (parse_term \"SUC ((SUC p ) - 1) = SUC p\") in\nlet lem01 =\n  PROVE\n    ((parse_term\n        \"! n p. ~((poly_exp (poly_mul_iter (\\\\i.[-- &i; &1]) n ) (SUC p)) = [])\"),\n      (SIMP_TAC [NOT_POLY_EXP_NIL; Pm_eqn4_lhs.NOT_POLY_MUL_ITER_NIL])) in\nlet lem02 = MATCH_MP POLY_MUL_LENGTH2 (SPEC_ALL lem01) in\nlet lem03 = SPECL [parse_term \"poly_exp [&0;&1] (SUC p - 1)\"] lem02 in\nlet lem04 = SIMP_RULE [POLY_EXP_X_LENGTH] lem03 in\nlet lem05 = SIMP_RULE [lem00] lem04 in SIMP_TAC [lem05]", hyp;
    end;
  qed by INDUCT_TAC, base, step;
qed by SIMP_TAC [Pm_eqn5.PLANETMATH_EQN_5; POLY_CMUL_LENGTH], sufficient;
|miz}))
)
let LENGTH_As = PROVE(
    `! n p . p > 0 ==> n > 0 ==> LENGTH (As n p) >= p`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.LENGTH_g",LENGTH_g; "Pm_eqn4_lhs.g_eq_As",g_eq_As] ("@binding:100/e_is_transcendental.ml:1733:4:Pm_eqn4_lhs.LENGTH_As:0", {miz|forall n p. p > 0 ==> n > 0 ==> LENGTH (As n p) >= p by exec_tactic "let lem50 =\n  ADD_ASSUM (parse_term \"p > 0\")\n    (ADD_ASSUM (parse_term \"n > 0\") (SPEC_ALL Pm_eqn4_lhs.LENGTH_g)) in\nlet lem51 =\n  ONCE_REWRITE_RULE [UNDISCH_ALL (SPEC_ALL Pm_eqn4_lhs.g_eq_As)] lem50 in\nlet lem52 = ONCE_REWRITE_RULE [POLY_CMUL_LENGTH] lem51 in SIMP_TAC [lem52]";
|miz}))
)
let REAL_MUL_RDIV = PROVE(
    `!x y. ~(y = &0) ==> ((x * y) / y = x)`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:1740:4:Pm_eqn4_lhs.REAL_MUL_RDIV:0", {miz|forall x y. ~(y = &0) ==> (x * y) / y = x by SIMP_TAC [real_div; GSYM REAL_MUL_ASSOC; REAL_MUL_RINV; REAL_MUL_RID];
|miz}))
)
let REAL_MUL_DIV_ASSOC = PROVE(
    `!x y z.((x * z) / y = x * (z / y))`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:1744:4:Pm_eqn4_lhs.REAL_MUL_DIV_ASSOC:0", {miz|forall x y z. (x * z) / y = x * z / y by SIMP_TAC [real_div; GSYM REAL_MUL_ASSOC];
|miz}))
)
let IS_INT_FACT_DIV = PROVE(
    `! n m. n >= m ==> integer ( (&(FACT n))/(&(FACT m)) )`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.N_IS_INT",N_IS_INT; "Pm_eqn4_lhs.REAL_MUL_DIV_ASSOC",REAL_MUL_DIV_ASSOC; "Pm_eqn4_lhs.REAL_MUL_RDIV",REAL_MUL_RDIV] ("@binding:100/e_is_transcendental.ml:1748:4:Pm_eqn4_lhs.IS_INT_FACT_DIV:0", {miz|forall n m. n >= m ==> integer (&(FACT n) / &(FACT m))
proof
  forall m. 0 >= m ==> integer (&(FACT 0) / &(FACT m)) [base] by SIMP_TAC
    [ARITH_RULE `0 >= m ==> m = 0`;
    FACT_NZ;
    REAL_OF_NUM_EQ;
    REAL_DIV_REFL;
    Pm_eqn4_lhs.N_IS_INT];
  now [step]
    let n be num;
    assume forall m. n >= m ==> integer (&(FACT n) / &(FACT m)) [hyp];
    thus forall m. SUC n >= m ==> integer (&(FACT (SUC n)) / &(FACT m))
    proof
      let m be num;
      cases;
      suppose n >= m [case_hyp];
        SUC n >= m ==> integer ((&(SUC n) * &(FACT n)) / &(FACT m)) [sufficient] by exec_tactic "let lem4 =\n  ASSUME (parse_term \"! m. n >= m ==> integer (&(FACT n)/ &(FACT m))\") in\nlet lem5 = UNDISCH (SPEC_ALL lem4) in\nlet lem6 =\n  PROVE ((parse_term \"integer(&(SUC n))\"), (SIMP_TAC [Pm_eqn4_lhs.N_IS_INT])) in\nlet lem7 = CONJ lem6 lem5 in\nlet lem8 = MATCH_MP INTEGER_MUL lem7 in\nSIMP_TAC [FACT; GSYM REAL_OF_NUM_MUL; Pm_eqn4_lhs.REAL_MUL_DIV_ASSOC; lem8]", hyp, case_hyp;
      qed by exec_tactic "let lem0 =\n  SPEC_ALL\n    (ONCE_REWRITE_RULE\n       [GSYM (SPECL [parse_term \"FACT n\"; parse_term \"0\"] REAL_OF_NUM_EQ)]\n       FACT_NZ) in\nlet lem1 =\n  SPECL [parse_term \"&(SUC n)\"; parse_term \"&(FACT n)\"]\n    Pm_eqn4_lhs.REAL_MUL_RDIV in\nlet lem2 = MP lem1 lem0 in\nASM_SIMP_TAC [FACT; GSYM REAL_OF_NUM_MUL; lem2; Pm_eqn4_lhs.N_IS_INT]", hyp, case_hyp, sufficient;
      suppose ~(n >= m) [case_hyp2];
        assume SUC n >= m [hyp2];
      qed by exec_tactic "let lem9 =\n  UNDISCH_ALL\n    (ARITH_RULE (parse_term \"(~(n >= m)) ==> (SUC n >= m) ==>  m = SUC n\")) in\nSIMP_TAC [lem9; FACT_NZ; REAL_OF_NUM_EQ; REAL_DIV_REFL; Pm_eqn4_lhs.N_IS_INT]", hyp, case_hyp2, hyp2;
    end;
  end;
qed by INDUCT_TAC, base, step;
|miz}))
)
let SATURDAY_LEMMA = PROVE(
    `!x. p > 1 ==> m >= p ==> x * ((&(FACT m))/(&(FACT (p-1)))) = x * (&p) * ((&(FACT m))/(&(FACT p)))`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:1769:4:Pm_eqn4_lhs.SATURDAY_LEMMA:0", {miz|parameter m p be num;
!x. (p > 1
==> m >= p
==> x * &(FACT m) / &(FACT (p - 1)) = x * &p * &(FACT m) / &(FACT p))
proof
  let x be real;
  assume p > 1 [hyp];
  assume m >= p [hyp2];
  ((x * &p) * &(FACT m)) * inv (&(FACT p)) =
  ((x * &p) * &(FACT m)) * inv (&(FACT p)) [sufficient8] by SIMP_TAC [REAL_MUL_ASSOC; GSYM REAL_OF_NUM_MUL];
  ((x * &p) * &(FACT m)) * inv (&(p * FACT (p - 1))) =
  ((x * &p) * &(FACT m)) * inv (&(FACT p)) [sufficient7] by exec_tactic "let lem01 = UNDISCH (ARITH_RULE (parse_term \"p > 1 ==> SUC (p -1) = p\")) in\nlet lem02 =\n  ADD_ASSUM (parse_term \"p > 1\") (SPEC (parse_term \"p - 1\") (CONJUNCT2 FACT)) in\nlet lem03 = GSYM (ONCE_REWRITE_RULE [lem01] lem02) in\nONCE_REWRITE_TAC [lem03]", hyp, hyp2, sufficient8;
  x * &p * &(FACT m) * inv (&(p * FACT (p - 1))) =
  x * &p * &(FACT m) * inv (&(FACT p)) [sufficient6] by SIMP_TAC [REAL_MUL_ASSOC; GSYM REAL_INV_MUL], hyp, hyp2, sufficient7;
  x * &p * &(FACT m) * inv (&p * &(FACT (p - 1))) =
  x * &p * &(FACT m) * inv (&(FACT p)) [sufficient5] by ONCE_REWRITE_TAC [REAL_OF_NUM_MUL], sufficient6;
  x * &p * &(FACT m) * inv (&p) * inv (&(FACT (p - 1))) =
  x * &p * &(FACT m) * inv (&(FACT p)) [sufficient4] by ONCE_REWRITE_TAC [GSYM REAL_INV_MUL], sufficient5;
  (&p * inv (&p)) * x * &(FACT m) * inv (&(FACT (p - 1))) =
  x * &p * &(FACT m) * inv (&(FACT p)) [sufficient3] by ONCE_REWRITE_TAC
    [REAL_ARITH
       `((x1:real) * x2) * x * (x3 * x4) = x * x1 * (x3 * (x2 * x4))`], sufficient4;
  &p / &p * x * &(FACT m) / &(FACT (p - 1)) =
  x * &p * &(FACT m) / &(FACT p) [sufficient2] by ONCE_REWRITE_TAC [real_div], sufficient3;
  &1 * x * &(FACT m) / &(FACT (p - 1)) = x * &p * &(FACT m) / &(FACT p) [sufficient] by exec_tactic "let lem04 = SPEC (parse_term \"&p\") REAL_DIV_REFL in\nlet lem05 =\n  ADD_ASSUM (parse_term \"p > 1\")\n    (SPECL [parse_term \"p:num\"; parse_term \"0\"] REAL_OF_NUM_EQ) in\nlet lem06 =\n  SIMP_RULE [UNDISCH (ARITH_RULE (parse_term \"p > 1 ==> ~(p = 0)\"))] lem05 in\nlet lem07 = GSYM (MP lem04 lem06) in ONCE_REWRITE_TAC [lem07]", hyp, hyp2, sufficient2;
qed by CONV_TAC (RATOR_CONV (ONCE_REWRITE_CONV [GSYM REAL_MUL_LID])), hyp, hyp2, sufficient;
|miz}))
)
let SHRIVER = PROVE(
    `!f0. (!i. m <= i /\ i <= SUC n ==> (f0 i))
       ==> (!i. m <= i /\ i <= n ==> (f0 i)) `,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:1789:4:Pm_eqn4_lhs.SHRIVER:0", {miz|parameter m n be num;
!f0. ((forall i. m <= i /\ i <= SUC n ==> f0 i)
==> (forall i. m <= i /\ i <= n ==> f0 i))
proof
  let f0 be num->bool;
  assume forall i. m <= i /\ i <= SUC n ==> f0 i [hyp];
  let i be num;
  assume m <= i /\ i <= n [hyp2];
  m <= i [part] by MESON_TAC, hyp2;
  i <= n [part2] by MESON_TAC, hyp2;
qed by exec_tactic "let lem01 = UNDISCH_ALL (ARITH_RULE (parse_term \"i <= n ==> i <= SUC n\")) in\nlet lem02 = CONJ (ASSUME (parse_term \"(m:num) <= (i:num)\")) lem01 in\nlet lem03 = ASSUME (parse_term \"!i. m <= i /\\\\ i <= SUC n ==> (f0 i)\") in\nlet lem04 = SPEC_ALL lem03 in let lem05 = MP lem04 lem02 in ACCEPT_TAC lem05", hyp, part, part2;
|miz}))
)
let IS_INT_SUM = PROVE(
 `!f n m.(!i.m <= i /\  i <= n ==> integer (f i)) ==> integer (sum (m..n) f)`,
  (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.N_IS_INT",N_IS_INT; "Pm_eqn4_lhs.SHRIVER",SHRIVER] ("@binding:100/e_is_transcendental.ml:1799:4:Pm_eqn4_lhs.IS_INT_SUM:0", {miz|forall f n m.
    (forall i. m <= i /\ i <= n ==> integer (f i))
    ==> integer (sum (m..n) f)
proof
  forall f n m.
      (forall i. i IN m..n ==> integer (f i)) ==> integer (sum (m..n) f) [sufficient]
  proof
    let f be num->real;
    forall m.
        (forall i. i IN m..0 ==> integer (f i)) ==> integer (sum (m..0) f) [base]
    proof
      let m be num;
      cases;
      suppose m = 0 [case_hyp];
        (forall i. i = 0 ==> integer (f 0)) ==> integer (f 0) [sufficient5]
        proof
          assume forall i. i = 0 ==> integer (f 0) [hyp];
        qed by exec_tactic "let l21 = ASSUME (parse_term \"!i . i = 0 ==> integer (f 0)\") in\nlet l22 = SIMP_RULE [] (SPEC (parse_term \"0\") l21) in SIMP_TAC [l22]", case_hyp, hyp;
        (forall i. i IN {0} ==> integer (f i)) ==> integer (f 0) [sufficient4] by SIMP_TAC [IN_SING], case_hyp, sufficient5;
        (forall i. i IN {0} ==> integer (f i)) ==> integer (sum {0} f) [sufficient3] by ONCE_REWRITE_TAC [SUM_SING], sufficient4;
        (forall i. i IN 0..0 ==> integer (f i)) ==> integer (sum (0..0) f) [sufficient2] by ONCE_REWRITE_TAC [NUMSEG_CONV `0..0`], sufficient3;
      qed by ASM_SIMP_TAC [], case_hyp, sufficient2;
      suppose ~(m = 0) [case_hyp2];
      qed by ASM_SIMP_TAC [NUMSEG_CLAUSES; SUM_CLAUSES; Pm_eqn4_lhs.N_IS_INT], case_hyp2;
    end;
    now [step]
      let n be num;
      assume forall m.
          (forall i. i IN m..n ==> integer (f i)) ==> integer (sum (m..n) f) [hyp2];
      thus forall m.
          (forall i. i IN m..SUC n ==> integer (f i))
          ==> integer (sum (m..SUC n) f)
      proof
        let m be num;
        cases;
        suppose SUC n < m [case_hyp3];
        qed by exec_tactic "let l1 = SPECL [parse_term \"m:num\"; parse_term \"SUC n\"] NUMSEG_EMPTY in\nlet l2 = ADD_ASSUM (parse_term \"SUC n < m\") l1 in\nlet l3 = ASM_REWRITE_RULE [] l2 in\nASM_SIMP_TAC [l3; SUM_CLAUSES; Pm_eqn4_lhs.N_IS_INT]", hyp2, case_hyp3;
        suppose ~(SUC n < m) [case_hyp4];
          (forall i. i IN m..SUC n ==> integer (f i))
          ==> integer (sum (m..n) f + f (SUC n)) [sufficient6] by exec_tactic "let l5 = ONCE_REWRITE_RULE [GSYM IN_NUMSEG] Pm_eqn4_lhs.SHRIVER in\nlet l6 = SPEC (parse_term \"\\\\(i:num).(integer (f i))\") l5 in\nlet l7 = BETA_RULE l6 in\nlet l8 =\n  ASSUME\n    (parse_term\n       \"! m. (!i. i IN m..n ==> integer (f i)) ==> integer (sum (m..n) f)\") in\nlet l9 = SPEC_ALL l8 in\nlet l10 = UNDISCH (IMP_TRANS l7 l9) in\nlet jj0 =\n  ARITH_RULE\n    (parse_term \"(~(SUC n < m)) ==> m <= SUC n /\\\\ (SUC n) <= SUC n\") in\nlet jj1 = UNDISCH (ONCE_REWRITE_RULE [GSYM IN_NUMSEG] jj0) in\nlet jj2 =\n  SPEC (parse_term \"SUC n\")\n    (ASSUME (parse_term \"!i. i IN m.. SUC n ==> integer (f i)\")) in\nlet jj3 = MP jj2 jj1 in\nlet l18 = CONJ l10 jj3 in\nlet l19 = MATCH_MP INTEGER_ADD l18 in\nlet l20 = DISCH (parse_term \"!i. i IN m..SUC n ==> integer (f i)\") l19 in\nACCEPT_TAC l20", hyp2, case_hyp4;
        qed by exec_tactic "let l4 = (o) UNDISCH ARITH_RULE (parse_term \"~(SUC n < m) ==> m <= SUC n\") in\nASM_SIMP_TAC [l4; SUM_CLAUSES_NUMSEG]", hyp2, case_hyp4, sufficient6;
      end;
    end;
  qed by INDUCT_TAC, base, step;
qed by exec_tactic "let l0 =\n  SPECL [parse_term \"m:num\"; parse_term \"n:num\"; parse_term \"i:num\"]\n    IN_NUMSEG in\nONCE_REWRITE_TAC [GSYM l0]", sufficient;
|miz}))
)
let ALL_IMP_EL = PROVE(
    `! (l:(a)list) i P. (ALL P l) ==> (i < LENGTH l) ==> P (EL i l)`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:1838:4:Pm_eqn4_lhs.ALL_IMP_EL:0", {miz|!(l:(a)list) i P. (ALL P l ==> i < LENGTH l ==> P (EL i l)) by SIMP_TAC [GSYM ALL_EL];
|miz}))
)
let KEY_LEMMA = PROVE(
    `n > 0 ==>
     p > 0 ==>
    ! i . p <= i /\ i <= (LENGTH (As n p) - 1) ==> integer ((&(FACT i)/ &(FACT p)) * (EL i (As n p)))`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.ALL_IMP_EL",ALL_IMP_EL; "Pm_eqn4_lhs.ALL_integer_As",ALL_integer_As; "Pm_eqn4_lhs.IS_INT_FACT_DIV",IS_INT_FACT_DIV; "Pm_eqn4_lhs.LENGTH_As",LENGTH_As] ("@binding:100/e_is_transcendental.ml:1842:4:Pm_eqn4_lhs.KEY_LEMMA:0", {miz|parameter n p be num;
n > 0
==> p > 0
==> (forall i.
         p <= i /\ i <= LENGTH (As n p) - 1
         ==> integer (&(FACT i) / &(FACT p) * EL i (As n p)))
proof
  assume n > 0 [hyp];
  assume p > 0 [hyp2];
  let i be num;
  assume p <= i /\ i <= LENGTH (As n p) - 1 [hyp3];
  p <= i [part] by MESON_TAC, hyp3;
  i <= LENGTH (As n p) - 1 [part2] by MESON_TAC, hyp3;
qed by exec_tactic "let jem0 =\n  ISPECL [parse_term \"(As n p)\"; parse_term \"i:num\"; parse_term \"integer\"]\n    Pm_eqn4_lhs.ALL_IMP_EL in\nlet jem1 = MP jem0 (UNDISCH (UNDISCH (SPEC_ALL Pm_eqn4_lhs.ALL_integer_As))) in\nlet jem3 =\n  ARITH_RULE\n    (parse_term\n       \"LENGTH (As n p) > 0 ==> ((i < LENGTH (As n p)) <=> i <= LENGTH (As n p) - 1)\") in\nlet jem4 = UNDISCH_ALL (SPEC_ALL Pm_eqn4_lhs.LENGTH_As) in\nlet jem5 =\n  UNDISCH\n    (ARITH_RULE\n       (parse_term\n          \"p > 0 ==> (LENGTH (As n p) >= p) ==> (LENGTH (As n p) > 0)\")) in\nlet jem6 = MP jem5 jem4 in\nlet jem7 = MP jem3 jem6 in\nlet jem8 = ONCE_REWRITE_RULE [jem7] jem1 in\nlet kem0 =\n  SPECL [parse_term \"i:num\"; parse_term \"p:num\"] Pm_eqn4_lhs.IS_INT_FACT_DIV in\nlet kem1 =\n  ADD_ASSUM (parse_term \"p <= (i:num)\")\n    (ADD_ASSUM (parse_term \"i <= (LENGTH (As n p) - 1)\") kem0) in\nlet kem2 =\n  SIMP_RULE\n    [UNDISCH_ALL\n       (ARITH_RULE\n          (parse_term \"p <= i ==> i <= LENGTH (As n p) -1 ==> i >= p\"))] kem1 in\nSIMP_TAC [UNDISCH jem8; kem2; INTEGER_MUL]", hyp, hyp2, part, part2;
|miz}))
)

let KEY_LEMMA2 = PROVE(
    `p > 1 ==>
     n > 0 ==>
     ? K0 .   integer K0
           /\ (&1 / &(FACT ( p - 1))) * (sum (p.. LENGTH (As n p) -1) (\m. EL m (As n p) * &(FACT m))) = (&p) * K0`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.IS_INT_SUM",IS_INT_SUM; "Pm_eqn4_lhs.KEY_LEMMA",KEY_LEMMA; "Pm_eqn4_lhs.SATURDAY_LEMMA",SATURDAY_LEMMA] ("@binding:100/e_is_transcendental.ml:1860:4:Pm_eqn4_lhs.KEY_LEMMA2:0", {miz|parameter n p be num;
p > 1
==> n > 0
==> (exists K0.
         integer K0 /\
         &1 / &(FACT (p - 1)) *
         sum (p..LENGTH (As n p) - 1) (\m. EL m (As n p) * &(FACT m)) =
         &p * K0)
proof
  assume p > 1 [hyp];
  assume n > 0 [hyp2];
  exists K0.
      integer K0 /\
      &p *
      sum (p..LENGTH (As n p) - 1)
      (\x. &(FACT x) / &(FACT p) * EL x (As n p)) =
      &p * K0 [sufficient9]
  proof
    take sum (p..LENGTH (As n p) - 1)
    (\x. &(FACT x) / &(FACT p) * EL x (As n p));
  qed by exec_tactic "let nem2 =\n  SPECL\n    [parse_term \"\\\\x.(&(FACT x)/ &(FACT p)) * (EL x (As n p))\";\n    parse_term \"LENGTH (As n p) - 1\";\n    parse_term \"p:num\"] Pm_eqn4_lhs.IS_INT_SUM in\nlet nem3 = BETA_RULE nem2 in\nlet nem4 = SIMP_RULE [UNDISCH (UNDISCH Pm_eqn4_lhs.KEY_LEMMA)] nem3 in\nlet nem5 = ADD_ASSUM (parse_term \"p > 1\") (DISCH (parse_term \"p > 0\") nem4) in\nlet nem6 =\n  SIMP_RULE [(o) UNDISCH ARITH_RULE (parse_term \"(p:num) > 1 ==> p > 0\")]\n    nem5 in\nSIMP_TAC [nem6]", hyp, hyp2;
  exists K0.
      integer K0 /\
      sum (p..LENGTH (As n p) - 1)
      (\x. &p * &(FACT x) / &(FACT p) * EL x (As n p)) =
      &p * K0 [sufficient8] by ONCE_REWRITE_TAC [SUM_LMUL], sufficient9;
  exists K0.
      integer K0 /\
      sum (p..LENGTH (As n p) - 1)
      (\x. EL x (As n p) * &p * &(FACT x) / &(FACT p)) =
      &p * K0 [sufficient7] by ONCE_REWRITE_TAC
    [REAL_ARITH `(x1:real) * x2 * x3 = x2 * (x3 * x1)`], sufficient8;
  exists K0.
      integer K0 /\
      sum (p..LENGTH (As n p) - 1)
      (\x. EL x (As n p) * &(FACT x) / &(FACT (p - 1))) =
      &p * K0 [sufficient6] by exec_tactic "let lem0000 = SPEC (parse_term \"EL m (As n p)\") Pm_eqn4_lhs.SATURDAY_LEMMA in\nlet lem1000 =\n  DISCH (parse_term \"m <= LENGTH (As n p) -1\")\n    (ADD_ASSUM (parse_term \"m <= LENGTH (As n p) -1\") (UNDISCH_ALL lem0000)) in\nlet lem2000 = DISCH (parse_term \"(m:num) >= p\") lem1000 in\nlet lem3000 =\n  ONCE_REWRITE_RULE [ARITH_RULE (parse_term \"(m:num) >= p <=> p <= m\")]\n    lem2000 in\nlet lem4000 =\n  ONCE_REWRITE_RULE\n    [TAUT (parse_term \"(a ==> b ==> c) <=> ((a  /\\\\ b) ==> c)\")]\n    (GEN (parse_term \"m:num\") lem3000) in\nlet lem5000 = MATCH_MP SUM_EQ_NUMSEG lem4000 in ONCE_REWRITE_TAC [lem5000]", hyp, hyp2, sufficient7;
  exists K0.
      integer K0 /\
      sum (p..LENGTH (As n p) - 1)
      (\x. EL x (As n p) * &(FACT x) * inv (&(FACT (p - 1)))) =
      &p * K0 [sufficient5] by ONCE_REWRITE_TAC [GSYM real_div], sufficient6;
  exists K0.
      integer K0 /\
      sum (p..LENGTH (As n p) - 1)
      (\x. inv (&(FACT (p - 1))) * EL x (As n p) * &(FACT x)) =
      &p * K0 [sufficient4] by ONCE_REWRITE_TAC
    [REAL_ARITH `(x1:real) * x2 * x3 = x2 * (x3 * x1)`], sufficient5;
  exists K0.
      integer K0 /\
      sum (p..LENGTH (As n p) - 1)
      (\x. (&1 * inv (&(FACT (p - 1)))) * EL x (As n p) * &(FACT x)) =
      &p * K0 [sufficient3] by ONCE_REWRITE_TAC [REAL_MUL_LID], sufficient4;
  exists K0.
      integer K0 /\
      sum (p..LENGTH (As n p) - 1)
      (\x. &1 / &(FACT (p - 1)) * EL x (As n p) * &(FACT x)) =
      &p * K0 [sufficient2] by ONCE_REWRITE_TAC [real_div], sufficient3;
  exists K0.
      integer K0 /\
      sum (p..LENGTH (As n p) - 1)
      (\x. &1 / &(FACT (p - 1)) * (\m. EL m (As n p) * &(FACT m)) x) =
      &p * K0 [sufficient] by BETA_TAC, hyp, hyp2, sufficient2;
qed by ONCE_REWRITE_TAC [GSYM SUM_LMUL], sufficient;
|miz}))
)
let NOT_g_NIL = PROVE(
    `!n p . ~ ((g n p ) = [])`,
     (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.NOT_POLY_MUL_ITER_NIL",NOT_POLY_MUL_ITER_NIL] ("@binding:100/e_is_transcendental.ml:1885:4:Pm_eqn4_lhs.NOT_g_NIL:0", {miz|forall n p. ~(g n p = []) by SIMP_TAC
  [Pm_eqn5.PLANETMATH_EQN_5;
  NOT_CONS_NIL;
  NOT_POLY_EXP_NIL;
  NOT_POLY_CMUL_NIL;
  NOT_POLY_MUL_NIL;
  Pm_eqn4_lhs.NOT_POLY_MUL_ITER_NIL];
|miz}))
)
let FACT_DIV_RCANCELS = PROVE(
    `!n x. x / &(FACT n) * &(FACT n) = x`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:1890:4:Pm_eqn4_lhs.FACT_DIV_RCANCELS:0", {miz|forall n x. x / &(FACT n) * &(FACT n) = x by MESON_TAC
  [REAL_ARITH `!x. &0 < x ==> ~(x = &0)`;
  REAL_DIV_RMUL;
  FACT_LT;
  REAL_OF_NUM_LT];
|miz}))
)

let PSUM_ITERATE = PROVE(
    `! n m f. psum (m,n) f
              = if (n > 0) then (iterate (+) (m..((n+m)-1)) f) else &0`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:1896:4:Pm_eqn4_lhs.PSUM_ITERATE:0", {miz|forall n m f.
    sum (m,n) f =
    (if n > 0 then iterate (+) (m..(n + m) - 1) f else &0)
proof
  forall m f.
      sum (m,0) f =
      (if 0 > 0 then iterate (+) (m..(0 + m) - 1) f else &0) [base] by SIMP_TAC [ARITH_RULE (parse_term "~(0 > 0)"); sum_DEF];
  now [step]
    let n be num;
    assume forall m f.
        sum (m,n) f =
        (if n > 0 then iterate (+) (m..(n + m) - 1) f else &0) [hyp];
    thus forall m f.
        sum (m,SUC n) f =
        (if SUC n > 0 then iterate (+) (m..(SUC n + m) - 1) f else &0)
    proof
      forall m f. sum (m,SUC n) f = iterate (+) (m..(SUC n + m) - 1) f [sufficient]
      proof
        let m be num;
        let f be num->real;
        cases;
        suppose n + m = 0 [case_hyp];
          sum (m,SUC 0) f = f m [sufficient3] by MESON_TAC [sum_DEF; ADD_CLAUSES; REAL_ARITH (parse_term "&0 + x = x")], hyp, case_hyp;
          sum (m,SUC 0) f = iterate (+) (m..(SUC 0 + m) - 1) f [sufficient2] by exec_tactic "let lem02 = MP (ISPEC (parse_term \"(+)\") ITERATE_SING) MONOIDAL_REAL_ADD in\nREWRITE_TAC [lem02; NUMSEG_SING; ARITH_RULE (parse_term \"(SUC 0 +m) -1 = m\")]", hyp, case_hyp, sufficient3;
        qed by REWRITE_TAC [UNDISCH (ARITH_RULE (parse_term "n + m = 0 ==> n = 0"))], sufficient2;
        suppose ~(n + m = 0) [case_hyp2];
          sum (m,n) f + f (m + n) =
          f (SUC ((n + m) - 1)) + iterate (+) (m..(n + m) - 1) f [sufficient5]
          proof
            cases;
            suppose n = 0 [case_hyp3];
            qed by exec_tactic "let lem04 =\n  UNDISCH (UNDISCH (ARITH_RULE (parse_term \"~(n+m=0) ==> n=0 ==> m-1 < m\"))) in\nlet lem05 =\n  SIMP_RULE [lem04]\n    (SPECL [parse_term \"m:num\"; parse_term \"m-1\"] NUMSEG_EMPTY) in\nASM_SIMP_TAC\n  [ARITH_RULE (parse_term \"~(0 > 0)\");\n  ADD_CLAUSES;\n  REAL_ADD_LID;\n  REAL_ADD_RID;\n  lem05;\n  ITERATE_CLAUSES_GEN;\n  MONOIDAL_REAL_ADD;\n  NEUTRAL_REAL_ADD;\n  REAL_ADD_SYM;\n  ADD_SYM;\n  ARITH_RULE (parse_term \"~(n=0) ==> n>0 /\\\\ SUC (n-1) = n\")]", hyp, case_hyp2, case_hyp3;
            suppose ~(n = 0) [case_hyp4];
            qed by exec_tactic "let lem04 =\n  UNDISCH (UNDISCH (ARITH_RULE (parse_term \"~(n+m=0) ==> n=0 ==> m-1 < m\"))) in\nlet lem05 =\n  SIMP_RULE [lem04]\n    (SPECL [parse_term \"m:num\"; parse_term \"m-1\"] NUMSEG_EMPTY) in\nASM_SIMP_TAC\n  [ARITH_RULE (parse_term \"~(0 > 0)\");\n  ADD_CLAUSES;\n  REAL_ADD_LID;\n  REAL_ADD_RID;\n  lem05;\n  ITERATE_CLAUSES_GEN;\n  MONOIDAL_REAL_ADD;\n  NEUTRAL_REAL_ADD;\n  REAL_ADD_SYM;\n  ADD_SYM;\n  ARITH_RULE (parse_term \"~(n=0) ==> n>0 /\\\\ SUC (n-1) = n\")]", hyp, case_hyp2, case_hyp4;
          end;
          sum (m,n) f + f (m + n) = iterate (+) (m..SUC ((n + m) - 1)) f [sufficient4] by exec_tactic "let lem03 =\n  PROVE\n    ((parse_term\n        \"iterate (+) (m..SUC ((n + m) - 1)) f\\n           = f (SUC ((n+m)-1)) + iterate (+) (m..(n+m)-1) f\"),\n      (MESON_TAC\n         [ARITH_RULE (parse_term \"m <= SUC ((n+m)-1)\");\n         ITERATE_CLAUSES_NUMSEG;\n         MONOIDAL_REAL_ADD;\n         REAL_ADD_SYM])) in\nREWRITE_TAC [lem03]", hyp, case_hyp2, sufficient5;
        qed by exec_tactic "let lem01 =\n  ARITH_RULE (parse_term \"~(n+m=0) ==> (SUC n + m) -1 = SUC ((n + m) -1)\") in\nONCE_REWRITE_TAC [sum_DEF; UNDISCH lem01]", hyp, case_hyp2, sufficient4;
      end;
    qed by SIMP_TAC [ARITH_RULE (parse_term "(SUC n) > 0")], hyp, sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}))
)


let PLANETMATH_EQN_5_2 = PROVE(
    `p > 1 ==>
     n > 0 ==>
     (? K0.   integer K0
           /\ poly (SOD (g n p)) (&0) =
              &(FACT n) pow p * -- &1 pow (n * p) + &p * K0)`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.EL_PDI_AT_ZERO",EL_PDI_AT_ZERO; "Pm_eqn4_lhs.EL_PDI_AT_ZERO2",EL_PDI_AT_ZERO2; "Pm_eqn4_lhs.FACT_DIV_RCANCELS",FACT_DIV_RCANCELS; "Pm_eqn4_lhs.KEY_LEMMA2",KEY_LEMMA2; "Pm_eqn4_lhs.LENGTH_As",LENGTH_As; "Pm_eqn4_lhs.NOT_g_NIL",NOT_g_NIL; "Pm_eqn4_lhs.POLY_CMUL_PDI",POLY_CMUL_PDI; "Pm_eqn4_lhs.PSUM_ITERATE",PSUM_ITERATE; "Pm_eqn4_lhs.fact_As",fact_As; "Pm_eqn4_lhs.g_eq_As",g_eq_As; "Pm_eqn4_lhs.prefix_As_zero",prefix_As_zero] ("@binding:100/e_is_transcendental.ml:1926:4:Pm_eqn4_lhs.PLANETMATH_EQN_5_2:0", {miz|parameter n p be num;
p > 1
==> n > 0
==> (exists K0.
         integer K0 /\
         poly (SOD (g n p)) (&0) =
         &(FACT n) pow p * -- &1 pow (n * p) + &p * K0) by exec_tactic "let lem01 =\n  SPECL [parse_term \"g n p\"; parse_term \"x:real\"; parse_term \"(&0):real\"]\n    Pm_lemma2.PLANETMATH_LEMMA_2_B in\nlet lem02 = GEN_ALL lem01 in\nlet lem03 = SPEC_ALL (BETA_RULE lem02) in\nlet lem04 = SIMP_RULE [Pm_eqn4_lhs.FACT_DIV_RCANCELS] lem03 in\nlet lem05 = SIMP_RULE [Pm_eqn4_lhs.PSUM_ITERATE] lem04 in\nlet lem06 = SIMP_RULE [ARITH_RULE (parse_term \"(n:num) + 0 = n\")] lem05 in\nlet lem07 =\n  ADD_ASSUM (parse_term \"n > 0\") (ADD_ASSUM (parse_term \"p > 0\") lem06) in\nlet lem08 =\n  REWRITE_RULE\n    [GSYM LENGTH_EQ_NIL; ARITH_RULE (parse_term \"~(x = 0) <=> x > 0\")]\n    Pm_eqn4_lhs.NOT_g_NIL in\nlet lem09 = SIMP_RULE [lem08] lem07 in\nlet lem10 =\n  CONV_RULE\n    (RAND_CONV (REWRITE_CONV [UNDISCH_ALL (SPEC_ALL Pm_eqn4_lhs.g_eq_As)]))\n    lem09 in\nlet lem11 = SIMP_RULE [POLY_CMUL_LENGTH] lem10 in\nlet lem12 =\n  SPECL [parse_term \"m:num\"; parse_term \"(As n p)\"]\n    Pm_eqn4_lhs.EL_PDI_AT_ZERO in\nlet lem13 = SIMP_RULE [Pm_eqn4_lhs.POLY_CMUL_PDI; POLY_CMUL; lem12] lem11 in\nlet lem14 =\n  GSYM (BETA (parse_term \"(\\\\m. poly (poly_diff_iter (As n p) m) (&0)) m\")) in\nlet lem15 =\n  ISPECL\n    [parse_term \"(\\\\m. poly (poly_diff_iter (As n p) m) (&0))\";\n    parse_term \"&1/ &(FACT (p - 1))\";\n    parse_term \"0..LENGTH (As n p) -1\"] SUM_LMUL in\nlet lem16 = ONCE_REWRITE_RULE [lem14] lem13 in\nlet lem17 = ONCE_REWRITE_RULE [GSYM sum] lem16 in\nlet lem18 = SIMP_RULE [GSYM lem17] lem15 in\nlet lem20 =\n  SPECL\n    [parse_term \"(\\\\m.  poly (poly_diff_iter (As n p) m) (&0))\";\n    parse_term \"(\\\\m. EL m (As n p) * &(FACT m))\";\n    parse_term \"0\";\n    parse_term \"LENGTH (As n p) - 1\"] SUM_EQ_NUMSEG in\nlet lem21 =\n  ONCE_REWRITE_RULE [ARITH_RULE (parse_term \"0 <= i\")] (BETA_RULE lem20) in\nlet lem22 =\n  ADD_ASSUM (parse_term \"~(As n p = [])\")\n    (ONCE_REWRITE_RULE [Pm_eqn4_lhs.EL_PDI_AT_ZERO2] lem21) in\nlet lem30 =\n  SPECL [parse_term \"i:num\"; parse_term \"As n p\"] Pm_eqn4_lhs.EL_PDI_AT_ZERO2 in\nlet lem31 =\n  ASM_REWRITE_RULE [] (ADD_ASSUM (parse_term \"~(As n p = [])\") lem30) in\nlet lem23 = ONCE_REWRITE_RULE [lem31] lem22 in\nlet lem24 = REWRITE_RULE [GSYM lem16] lem23 in\nlet lem25 = ONCE_REWRITE_RULE [lem24] lem18 in\nlet lem30 =\n  ISPECL\n    [parse_term \"\\\\m. EL m (As n p) * &(FACT m)\";\n    parse_term \"0\";\n    parse_term \"p-1\";\n    parse_term \"(LENGTH (As n p) - 1) - (p - 1)\"] SUM_ADD_SPLIT in\nlet lem31 = SIMP_RULE [ARITH_RULE (parse_term \"0 <= x\")] lem30 in\nlet lem32 =\n  UNDISCH_ALL\n    (ARITH_RULE\n       (parse_term \"! x. x  >= p ==> (p - 1) + (x - 1) - (p -1)=  x - 1\")) in\nlet lem33 = UNDISCH_ALL (SPEC_ALL Pm_eqn4_lhs.LENGTH_As) in\nlet lem34 = SPEC (parse_term \"LENGTH (As n p)\") lem32 in\nlet lem35 = MP lem34 lem33 in\nlet lem36 =\n  ONCE_REWRITE_RULE\n    [UNDISCH (ARITH_RULE (parse_term \"p > 1 ==> (p - 1) + 1 = p\")); lem35]\n    lem31 in\nlet lem37 = ONCE_REWRITE_RULE [lem36] lem25 in\nlet lem38 =\n  SIMP_RULE [UNDISCH (ARITH_RULE (parse_term \"p > 1 ==> p > 0\"))]\n    (DISCH (parse_term \"p > 0\") lem37) in\nlet lem39 =\n  ISPECL\n    [parse_term \"\\\\m. EL m (As n p) * &(FACT m)\";\n    parse_term \"0\";\n    parse_term \"p-2\";\n    parse_term \"1\"] SUM_ADD_SPLIT in\nlet lem40 =\n  ADD_ASSUM (parse_term \"n > 0\") (ADD_ASSUM (parse_term \"p > 1\") lem39) in\nlet lem41 =\n  SIMP_RULE\n    (map ((o) UNDISCH ARITH_RULE)\n       [parse_term \"p > 1 ==> p - 2 + 1 = p-1\";\n       parse_term \"p > 1 ==> (p - 2) + 1 = p - 1\"]) lem40 in\nlet lem42 =\n  SIMP_RULE [SUM_SING_NUMSEG; ARITH_RULE (parse_term \"0 <= x\")] lem41 in\nlet lem45 =\n  ADD_ASSUM (parse_term \"p > 1\") (SPEC_ALL Pm_eqn4_lhs.prefix_As_zero) in\nlet lem46 =\n  SIMP_RULE [UNDISCH_ALL (ARITH_RULE (parse_term \"p > 1 ==> p > 0\"))] lem45 in\nlet lem47 =\n  UNDISCH\n    (ONCE_REWRITE_RULE\n       [UNDISCH_ALL\n          (ARITH_RULE (parse_term \"p > 1 ==> (i < p-1 <=> i <= p-2)\"))] lem46) in\nlet lem48 =\n  SIMP_RULE\n    [REAL_ARITH (parse_term \"((&0):real) + x = x\");\n    SUM_EQ_0_NUMSEG;\n    REAL_ARITH (parse_term \"((&0):real) * x = &0\");\n    lem47] lem42 in\nlet lem49 =\n  SIMP_RULE [UNDISCH (ARITH_RULE (parse_term \"p > 1 ==> p > 0\"))]\n    (ADD_ASSUM (parse_term \"p > 1\") (SPEC_ALL Pm_eqn4_lhs.fact_As)) in\nlet lem50 = SIMP_RULE [UNDISCH lem49] lem48 in\nlet lem51 = ONCE_REWRITE_RULE [lem50] lem38 in\nlet lem52 =\n  SPECL [parse_term \"p - 1\"; parse_term \"(&1):real\"]\n    Pm_eqn4_lhs.FACT_DIV_RCANCELS in\nlet lem53 =\n  SIMP_RULE\n    [REAL_ARITH (parse_term \"(x:real) * (y * z) = (x * z) * y\");\n    lem52;\n    REAL_ARITH (parse_term \"(x:real) * (y + z) = (x * y) + (x * z)\")] lem51 in\nlet lem54 = SIMP_RULE [REAL_ARITH (parse_term \"&1 * x = (x:real)\")] lem53 in\nlet josh0 = UNDISCH_ALL Pm_eqn4_lhs.KEY_LEMMA2 in\nlet josh1 =\n  REAL_ARITH (parse_term \"!(y:real) x1 x2 . x1  = x2 <=> y + x1 = y + x2\") in\nlet josh2 =\n  SPEC (parse_term \"(&(FACT n) pow p * -- &1 pow (n * p)):real\") josh1 in\nlet josh3 = ONCE_REWRITE_RULE [josh2] josh0 in\nlet josh4 = ONCE_REWRITE_RULE [GSYM lem54] josh3 in\nlet josh5 = DISCH (parse_term \"~ (As n p = [])\") josh4 in\nlet jem4 = ADD_ASSUM (parse_term \"p > 1\") (SPEC_ALL Pm_eqn4_lhs.LENGTH_As) in\nlet jem5 =\n  UNDISCH\n    (SIMP_RULE [UNDISCH (ARITH_RULE (parse_term \"(p:num) > 1 ==> p > 0\"))]\n       jem4) in\nlet jem6 =\n  UNDISCH\n    (ARITH_RULE\n       (parse_term\n          \"p > 1 ==> (LENGTH (As n p) >= p) ==> ~((LENGTH (As n p) = 0))\")) in\nlet jem7 = MP jem6 jem5 in\nlet jem8 = SIMP_RULE [LENGTH_EQ_NIL] jem7 in\nlet josh6 = MP josh5 jem8 in\nlet josh7 = DISCH_ALL josh6 in\nlet josh11 = ONCE_REWRITE_RULE [GSYM OLD_SUM] lem17 in\nlet josh12 = REWRITE_RULE [GSYM josh11] josh7 in\nlet josh13 = SIMP_RULE [] (DISCH_ALL josh12) in\nlet josh14 =\n  BRW (parse_term \"(X ==> Y ==> Z ==> W) <=> ((X /\\\\ Y /\\\\ Z) ==> W)\") josh13 in\nlet josh15 =\n  ONCE_REWRITE_RULE\n    [ARITH_RULE\n       (parse_term \"(p > 0 /\\\\ n > 0 /\\\\ p > 1) <=> (p > 1 /\\\\ n > 0)\")]\n    (DISCH_ALL josh14) in\nlet josh16 = BRW1 josh15 in\nlet josh17 =\n  SIMP_RULE [Pm_eqn4_lhs.PSUM_ITERATE; ARITH_RULE (parse_term \"~(0 > 0)\")]\n    josh16 in\nACCEPT_TAC josh17";
|miz}))
)
let PLANETMATH_DIVIDES_FACT_PRIME_1 = PROVE (
    `!p n. (prime p) /\ p > n ==> ~(num_divides p (FACT n))`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:2004:4:Pm_eqn4_lhs.PLANETMATH_DIVIDES_FACT_PRIME_1:0", {miz|forall p n. prime p /\ p > n ==> ~(p divides FACT n) by (SIMP_TAC [DIVIDES_FACT_PRIME] THEN ARITH_TAC);
|miz}))
)
let INT_OF_REAL_NEG_NUM = PROVE(
    `!(n:num).int_of_real (-- (real_of_num n)) = -- (int_of_real (real_of_num n))`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:2008:4:Pm_eqn4_lhs.INT_OF_REAL_NEG_NUM:0", {miz|forall n. int_of_real (-- &n) = --int_of_real (&n) by SIMP_TAC [GSYM int_of_num; GSYM int_of_num_th; GSYM int_neg];
|miz}))
)
let ABS_EQ_ONE = PROVE(
    `!(x:real) .((abs x) = &1) ==> ((x = &1) \/ (x = -- &1))`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:2012:4:Pm_eqn4_lhs.ABS_EQ_ONE:0", {miz|forall x. abs x = &1 ==> x = &1 \/ x = -- &1 by ARITH_TAC;
|miz}))
)
let POW_NEG_1 = PROVE(
   `!(x:num). (((-- (&1 :real)) pow x) = -- &1) \/  (((-- (&1 : real)) pow x) = &1)`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.ABS_EQ_ONE",ABS_EQ_ONE] ("@binding:100/e_is_transcendental.ml:2016:4:Pm_eqn4_lhs.POW_NEG_1:0", {miz|forall x. -- &1 pow x = -- &1 \/ -- &1 pow x = &1
proof
  let x be num;
qed by exec_tactic "let lem00 =\n  ONCE_REWRITE_RULE [TAUT (parse_term \"x \\\\/ y <=> y \\\\/ x\")]\n    Pm_eqn4_lhs.ABS_EQ_ONE in\nlet lem01 = SPEC (parse_term \"(-- (&1 :real)) pow x\") lem00 in\nlet lem02 = SPEC (parse_term \"x:num\") POW_M1 in\nlet lem03 = MP lem01 lem02 in ACCEPT_TAC lem03";
|miz}))
)
let NUM_DIVIDES_INT_DIVIDES = PROVE(
    `!(x:num) (y:num).(x divides y) <=> ((&x):int divides ((&y):int))`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:2024:4:Pm_eqn4_lhs.NUM_DIVIDES_INT_DIVIDES:0", {miz|forall x y. x divides y <=> &x divides &y by (ONCE_REWRITE_TAC [num_divides] THEN SIMP_TAC []);
|miz}))
)
let SON_OF_A_GUN = PROVE(
    `! (p:num) (n:num) .
     p > n
     ==> (prime p)
     ==> ~(int_divides (& p) (&(FACT n) pow p * -- &1 pow (n * p) ))`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.NUM_DIVIDES_INT_DIVIDES",NUM_DIVIDES_INT_DIVIDES; "Pm_eqn4_lhs.PLANETMATH_DIVIDES_FACT_PRIME_1",PLANETMATH_DIVIDES_FACT_PRIME_1; "Pm_eqn4_lhs.POW_NEG_1",POW_NEG_1] ("@binding:100/e_is_transcendental.ml:2028:4:Pm_eqn4_lhs.SON_OF_A_GUN:0", {miz|!p n. (p > n ==> prime p ==> ~(&p divides &(FACT n) pow p * -- &1 pow (n * p)))
proof
  let p be num;
  let n be num;
  assume p > n [hyp];
  assume prime p [hyp2];
  now [first]
    assume -- (&1 :int) pow (n * p) = -- (&1 :int) [hyp3];
    thus ~(&p divides &(FACT n) pow p * -- &1 pow (n * p))
    proof
      ~(p divides FACT n EXP p) [sufficient4] by exec_tactic "let lem0000 = TAUT (parse_term \"(A /\\\\ B ==> C) <=> (A ==> B ==> C)\") in\nlet lem0001 =\n  ONCE_REWRITE_RULE [lem0000] Pm_eqn4_lhs.PLANETMATH_DIVIDES_FACT_PRIME_1 in\nlet lem0002 = UNDISCH_ALL (SPEC_ALL lem0001) in\nlet lem0008 =\n  ONCE_REWRITE_RULE\n    [TAUT (parse_term \"(x /\\\\ y ==> z) <=> (x ==> ~z ==> ~y)\")] PRIME_DIVEXP in\nlet lem0009 =\n  SPECL [parse_term \"p:num\"; parse_term \"p:num\"; parse_term \"FACT n\"] lem0008 in\nlet lem0010 = UNDISCH lem0009 in\nlet lem0011 = MP lem0010 lem0002 in ACCEPT_TAC lem0011", hyp, hyp2, hyp3;
      ~(&p divides &(FACT n EXP p)) [sufficient3] by ONCE_REWRITE_TAC [GSYM Pm_eqn4_lhs.NUM_DIVIDES_INT_DIVIDES], sufficient4;
      ~(&p divides -- -- &(FACT n EXP p)) [sufficient2] by ONCE_REWRITE_TAC [ARITH_RULE `-- -- (x:int) = x`], sufficient3;
      ~(&p divides -- &(FACT n EXP p)) [sufficient] by ONCE_REWRITE_TAC [GSYM INT_DIVIDES_RNEG], sufficient2;
    qed by ASM_SIMP_TAC
      [INT_OF_NUM_POW;
      ARITH_RULE `x * (--(&1):int) = -- x`;
      ARITH_RULE `x * ((&1):int) = x`], hyp, hyp2, hyp3, sufficient;
  end;
  now [second]
    assume -- (&1 :int) pow (n * p) = (&1 :int) [hyp4];
    thus ~(&p divides &(FACT n) pow p * -- &1 pow (n * p))
    proof
      ~(p divides FACT n EXP p) [sufficient6] by exec_tactic "let lem0000 = TAUT (parse_term \"(A /\\\\ B ==> C) <=> (A ==> B ==> C)\") in\nlet lem0001 =\n  ONCE_REWRITE_RULE [lem0000] Pm_eqn4_lhs.PLANETMATH_DIVIDES_FACT_PRIME_1 in\nlet lem0002 = UNDISCH_ALL (SPEC_ALL lem0001) in\nlet lem0008 =\n  ONCE_REWRITE_RULE\n    [TAUT (parse_term \"(x /\\\\ y ==> z) <=> (x ==> ~z ==> ~y)\")] PRIME_DIVEXP in\nlet lem0009 =\n  SPECL [parse_term \"p:num\"; parse_term \"p:num\"; parse_term \"FACT n\"] lem0008 in\nlet lem0010 = UNDISCH lem0009 in\nlet lem0011 = MP lem0010 lem0002 in ACCEPT_TAC lem0011", hyp, hyp2, hyp4;
      ~(&p divides &(FACT n EXP p)) [sufficient5] by ONCE_REWRITE_TAC [GSYM Pm_eqn4_lhs.NUM_DIVIDES_INT_DIVIDES], sufficient6;
    qed by ASM_SIMP_TAC
      [INT_OF_NUM_POW;
      ARITH_RULE `x * (--(&1):int) = -- x`;
      ARITH_RULE `x * ((&1):int) = x`], hyp, hyp2, hyp4, sufficient5;
  end;
qed by exec_tactic "let POW_INT_NEG_1 = INT_OF_REAL_THM Pm_eqn4_lhs.POW_NEG_1 in\nDISJ_CASES_TAC (SPEC (parse_term \"(n * p):num\") POW_INT_NEG_1)", hyp, hyp2, first, second;
|miz}))
)
let MAY_LEMMA = PROVE(
    `(p:num) > (n:num)
      ==> (prime p)
      ==> ~(int_divides (& p) ((int_of_num (FACT n)) pow p * -- &1 pow (n * p) + &p * K0))`,
      (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.SON_OF_A_GUN",SON_OF_A_GUN] ("@binding:100/e_is_transcendental.ml:2053:4:Pm_eqn4_lhs.MAY_LEMMA:0", {miz|parameter n p be num;
parameter K0 be int;
p > n
==> prime p
==> ~(&p divides &(FACT n) pow p * -- &1 pow (n * p) + &p * K0) by exec_tactic "let lem00 =\n  BRW (parse_term \"(x /\\\\ y ==> z) <=> (x ==> ~z ==> ~y)\")\n    INT_DIVIDES_ADD_REVR in\nlet lem0 =\n  PROVE ((parse_term \"int_divides ((&p):int) (&p * K0)\"), INTEGER_TAC) in\nlet lem1 = (o) UNDISCH_ALL SPEC_ALL Pm_eqn4_lhs.SON_OF_A_GUN in\nlet lem2 =\n  SPECL\n    [parse_term \"(&p):int\";\n    parse_term \"((&p):int) * K0\";\n    parse_term \"(&(FACT n) pow p):int *\\n      -- &1 pow (n * p)\"] lem00 in\nlet lem3 = MP (MP lem2 lem0) lem1 in\nlet lem4 = DISCH_ALL lem3 in\nlet lem5 =\n  ONCE_REWRITE_RULE [ARITH_RULE (parse_term \"(x:int) + y = y + x\")] lem4 in\nACCEPT_TAC lem5";
|miz}))
)
let PLANET_MATH_alpha_1 = PROVE(
    `n > 0 ==> p > n ==> prime p ==> (integer (poly (SOD (g n p )) (&0)))`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.NEG_N_IS_INT",NEG_N_IS_INT; "Pm_eqn4_lhs.N_IS_INT",N_IS_INT; "Pm_eqn4_lhs.PLANETMATH_EQN_5_2",PLANETMATH_EQN_5_2] ("@binding:100/e_is_transcendental.ml:2067:4:Pm_eqn4_lhs.PLANET_MATH_alpha_1:0", {miz|parameter n p be num;
n > 0 ==> p > n ==> prime p ==> integer (poly (SOD (g n p)) (&0))
proof
  assume n > 0 [hyp];
  assume p > n [hyp2];
  assume prime p [hyp3];
  now [sufficient]
    let K0 be real;
    assume integer K0 /\
    poly (SOD (g n p)) (&0) = &(FACT n) pow p * -- &1 pow (n * p) + &p * K0 [hyp4];
    thus integer (poly (SOD (g n p)) (&0))
    proof
      now [sufficient2]
        assume integer K0 [hyp5];
        assume poly (SOD (g n p)) (&0) = &(FACT n) pow p * -- &1 pow (n * p) + &p * K0 [hyp6];
        thus integer (poly (SOD (g n p)) (&0)) by (ASM_REWRITE_TAC [] THEN ASM_SIMP_TAC
          [Pm_eqn4_lhs.N_IS_INT;
          INTEGER_ADD;
          Pm_eqn4_lhs.NEG_N_IS_INT;
          INTEGER_POW;
          INTEGER_MUL]), hyp, hyp2, hyp3, hyp5, hyp6;
      end;
    qed by exec_tactic "let t1 =\n  parse_term\n    \"integer K0 /\\\\\\n              poly (SOD (g n p)) (&0) =\\n              &(FACT n) pow p * -- &1 pow (n * p) + &p * K0\" in\nSPLIT_CONJOINED_ASSUMPT_TAC t1", hyp, hyp2, hyp3, hyp4, sufficient2;
  end;
qed by exec_tactic "let a1 =\n  UNDISCH (UNDISCH (ARITH_RULE (parse_term \"n > 0 ==> p > n ==> p > 1\"))) in\nlet a2 =\n  UNDISCH\n    (SIMP_RULE []\n       (DISCH (parse_term \"n > 0\") (MP Pm_eqn4_lhs.PLANETMATH_EQN_5_2 a1))) in\nCHOOSE_TAC a2", hyp, hyp2, hyp3, sufficient;
|miz}))
)
let PLANET_MATH_alpha_2 = PROVE(
    `n > 0 ==> p > n ==> prime p ==>
     ( ~((&p) divides (int_of_real (poly (SOD (g n p )) (&0)))))`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.MAY_LEMMA",MAY_LEMMA; "Pm_eqn4_lhs.PLANETMATH_EQN_5_2",PLANETMATH_EQN_5_2] ~conversions:["Pm_eqn4_lhs.INT_OF_REAL_CONV",INT_OF_REAL_CONV] ("@binding:100/e_is_transcendental.ml:2078:4:Pm_eqn4_lhs.PLANET_MATH_alpha_2:0", {miz|parameter n p be num;
n > 0
==> p > n
==> prime p
==> ~(&p divides int_of_real (poly (SOD (g n p)) (&0)))
proof
  assume n > 0 [hyp];
  assume p > n [hyp2];
  assume prime p [hyp3];
  now [sufficient]
    let K0 be real;
    assume integer K0 /\
    poly (SOD (g n p)) (&0) = &(FACT n) pow p * -- &1 pow (n * p) + &p * K0 [hyp4];
    thus ~(&p divides int_of_real (poly (SOD (g n p)) (&0)))
    proof
      now [sufficient2]
        assume integer K0 [hyp5];
        assume poly (SOD (g n p)) (&0) = &(FACT n) pow p * -- &1 pow (n * p) + &p * K0 [hyp6];
        thus ~(&p divides int_of_real (poly (SOD (g n p)) (&0))) by exec_tactic "let t =\n  parse_term\n    \"((real_of_num (FACT n)) pow p) * (-- &1 pow (n * p)) + (&p * K0)\" in\nlet arch0 = Pm_eqn4_lhs.INT_OF_REAL_CONV t in\nlet a3 =\n  SPEC (parse_term \"int_of_real K0\")\n    (GEN (parse_term \"K0:int\") Pm_eqn4_lhs.MAY_LEMMA) in\nlet a4 = GSYM (UNDISCH arch0) in\nlet a5 = ONCE_REWRITE_RULE [a4] a3 in ASM_SIMP_TAC [a5]", hyp, hyp2, hyp3, hyp5, hyp6;
      end;
    qed by exec_tactic "let t1 =\n  parse_term\n    \"integer K0 /\\\\\\n              poly (SOD (g n p)) (&0) =\\n              &(FACT n) pow p * -- &1 pow (n * p) + &p * K0\" in\nSPLIT_CONJOINED_ASSUMPT_TAC t1", hyp, hyp2, hyp3, hyp4, sufficient2;
  end;
qed by exec_tactic "let a1 =\n  UNDISCH (UNDISCH (ARITH_RULE (parse_term \"n > 0 ==> p > n ==> p > 1\"))) in\nlet a2 =\n  UNDISCH\n    (SIMP_RULE []\n       (DISCH (parse_term \"n > 0\") (MP Pm_eqn4_lhs.PLANETMATH_EQN_5_2 a1))) in\nCHOOSE_TAC a2", hyp, hyp2, hyp3, sufficient;
|miz}))
)
let INT_OF_REAL_NEG_INT_OF_NUM = PROVE(
    `!n. int_of_real(-- (real_of_num n)) = -- int_of_num n`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.INT_OF_REAL_NEG_NUM",INT_OF_REAL_NEG_NUM] ("@binding:100/e_is_transcendental.ml:2094:4:Pm_eqn4_lhs.INT_OF_REAL_NEG_INT_OF_NUM:0", {miz|forall n. int_of_real (-- &n) = -- &n by SIMP_TAC [int_of_num; Pm_eqn4_lhs.INT_OF_REAL_NEG_NUM];
|miz}))
)
let PLANET_MATH_alpha_3 = PROVE(
     `n > 0 ==> p > n ==> prime p ==>
      (~((poly (SOD (g n p)) (&0)) = &0))`,
      (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.INT_OF_REAL_NEG_INT_OF_NUM",INT_OF_REAL_NEG_INT_OF_NUM; "Pm_eqn4_lhs.PLANET_MATH_alpha_1",PLANET_MATH_alpha_1; "Pm_eqn4_lhs.PLANET_MATH_alpha_2",PLANET_MATH_alpha_2] ("@binding:100/e_is_transcendental.ml:2098:4:Pm_eqn4_lhs.PLANET_MATH_alpha_3:0", {miz|parameter n p be num;
n > 0 ==> p > n ==> prime p ==> ~(poly (SOD (g n p)) (&0) = &0) by exec_tactic "let lem0 =\n  PROVE\n    ((parse_term\n        \"!(x:num) (y:real).\\n               (x > 0) ==>\\n               (integer y) ==>\\n               (~(&x divides (int_of_real y))) ==>\\n               ~(y = &0)\"),\n      (MESON_TAC\n         [is_int;\n         INT_OF_NUM_GT;\n         INT_DIVIDES_RNEG;\n         REAL_OF_NUM_EQ;\n         int_of_num;\n         Pm_eqn4_lhs.INT_OF_REAL_NEG_INT_OF_NUM;\n         INT_OF_NUM_EQ;\n         INT_DIVIDES_0])) in\nlet lem1 = ARITH_RULE (parse_term \"n > 0 ==> p > n ==> p > 0\") in\nMESON_TAC\n  [lem0;\n  lem1;\n  Pm_eqn4_lhs.PLANET_MATH_alpha_1;\n  Pm_eqn4_lhs.PLANET_MATH_alpha_2]";
|miz}))
)
let PLANET_MATH_alpha = PROVE(
    `n > 0 ==> p > n ==> prime p ==>
     (     (integer (poly (SOD (g n p )) (&0)))
       /\ ~((&p) divides (int_of_real (poly (SOD (g n p )) (&0))))
       /\ ~((poly (SOD (g n p)) (&0)) = &0))`,
     (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.PLANET_MATH_alpha_1",PLANET_MATH_alpha_1; "Pm_eqn4_lhs.PLANET_MATH_alpha_2",PLANET_MATH_alpha_2; "Pm_eqn4_lhs.PLANET_MATH_alpha_3",PLANET_MATH_alpha_3] ("@binding:100/e_is_transcendental.ml:2111:4:Pm_eqn4_lhs.PLANET_MATH_alpha:0", {miz|parameter n p be num;
n > 0
==> p > n
==> prime p
==> integer (poly (SOD (g n p)) (&0)) /\
    ~(&p divides int_of_real (poly (SOD (g n p)) (&0))) /\
    ~(poly (SOD (g n p)) (&0) = &0) by SIMP_TAC
  [Pm_eqn4_lhs.PLANET_MATH_alpha_1;
  Pm_eqn4_lhs.PLANET_MATH_alpha_2;
  Pm_eqn4_lhs.PLANET_MATH_alpha_3];
|miz}))
)
let REAL_FACT_NZ = PROVE(
    `~((&(FACT n)) = (real_of_num 0))`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:2118:4:Pm_eqn4_lhs.REAL_FACT_NZ:0", {miz|parameter n be num;
~(&(FACT n) = &0) by exec_tactic "let l0 = GSYM (SPECL [parse_term \"FACT n\"; parse_term \"0\"] REAL_OF_NUM_EQ) in\nACCEPT_TAC (SPEC_ALL (ONCE_REWRITE_RULE [l0] FACT_NZ))";
|miz}))
)

let IS_INT_FACT_DIV_FACT_DIV_FACT = PROVE(
    `! i k.integer ((&(FACT (i+k)))/(&(FACT i))/(&(FACT k)))`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:2124:4:Pm_eqn4_lhs.IS_INT_FACT_DIV_FACT_DIV_FACT:0", {miz|forall i k. integer (&(FACT (i + k)) / &(FACT i) / &(FACT k))
proof
  let i k be num;
  exists n.
      &(FACT (i + k)) = (&n * &(FACT k)) * &(FACT i) \/
      &(FACT (i + k)) = (-- &n * &(FACT k)) * &(FACT i) [sufficient]
  proof
    take binom (i + k,k);
  qed by (DISJ1_TAC THEN MESON_TAC [BINOM_FACT; MULT_SYM; MULT_ASSOC; REAL_OF_NUM_MUL; REAL_OF_NUM_EQ]);
qed by exec_tactic "let l0 =\n  MATCH_MP (ARITH_RULE (parse_term \"(~(x=0)) ==> 0 < x\"))\n    (SPEC (parse_term \"k:num\") FACT_NZ) in\nlet l1 = ONCE_REWRITE_RULE [GSYM REAL_OF_NUM_LT] l0 in\nlet l2 = MATCH_MP REAL_EQ_LDIV_EQ l1 in REWRITE_TAC [is_int; l2]", sufficient;
|miz}))
)

(*  if you replace the second SIMP_TAC with MESON_TAC, it fails!!
 *  (i alwasy thought MESON_TAC was strictly stronger than SIMP_TAC
 *)
let POLY_CMUL_EL = PROVE(
    `!p c i.(i < (LENGTH p)) ==> (EL i (c ## p)) = c * (EL i p)`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:2137:4:Pm_eqn4_lhs.POLY_CMUL_EL:0", {miz|forall p c i. i < LENGTH p ==> EL i (c ## p) = c * EL i p
proof
  forall c i.
      i < LENGTH ([] :(real)list)
      ==> EL i (c ## ([] :(real)list)) = c * EL i ([] :(real)list) [base] by SIMP_TAC [LENGTH; ARITH_RULE `~(n < (0:num))`];
  now [step]
    let h be real;
    let t be (real)list;
    assume forall c i. i < LENGTH t ==> EL i (c ## t) = c * EL i t [hyp];
    thus forall c i.
        i < LENGTH (CONS h t)
        ==> EL i (c ## CONS h t) = c * EL i (CONS h t)
    proof
      let c be real;
      0 < LENGTH (CONS h t) ==> EL 0 (c ## CONS h t) = c * EL 0 (CONS h t) [base2] by SIMP_TAC [poly_cmul; HD; EL];
      now [step2]
        let i be num;
        assume i < LENGTH (CONS h t) ==> EL i (c ## CONS h t) = c * EL i (CONS h t) [hyp2];
        thus SUC i < LENGTH (CONS h t)
        ==> EL (SUC i) (c ## CONS h t) = c * EL (SUC i) (CONS h t) by exec_tactic "let l0 = ARITH_RULE (parse_term \"(SUC i) < (SUC j) <=> i < j\") in\nASM_SIMP_TAC [LENGTH; poly_cmul; TL; EL; l0]", hyp, hyp2;
      end;
    qed by INDUCT_TAC, base2, step2;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}))
)
let PDI_COEFF_FACT = PROVE(
    `! k q i.(i < LENGTH (poly_diff_iter q k)) ==>
            (EL i (poly_diff_iter q k)) = ((&(FACT (i+k)))/(&(FACT i))) * (EL (i+k) q)`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.EL_POLY_DIFF",EL_POLY_DIFF] ("@binding:100/e_is_transcendental.ml:2148:4:Pm_eqn4_lhs.PDI_COEFF_FACT:0", {miz|forall k q i.
    i < LENGTH (poly_diff_iter q k)
    ==> EL i (poly_diff_iter q k) =
        &(FACT (i + k)) / &(FACT i) * EL (i + k) q
proof
  forall q i.
      i < LENGTH (poly_diff_iter q 0)
      ==> EL i (poly_diff_iter q 0) =
          &(FACT (i + 0)) / &(FACT i) * EL (i + 0) q [base]
  proof
    forall q i. i < LENGTH q ==> EL i q = &(FACT i) / &(FACT i) * EL i q [sufficient] by MESON_TAC
      [REAL_DIV_REFL;
      FACT_NZ;
      REAL_OF_NUM_EQ;
      REAL_ARITH `(real_of_num 1) * x = x`];
  qed by REWRITE_TAC [Pm_lemma1.PDI_DEF; ARITH_RULE `i + 0 = i`], sufficient;
  now [step]
    let k be num;
    assume forall q i.
        i < LENGTH (poly_diff_iter q k)
        ==> EL i (poly_diff_iter q k) =
            &(FACT (i + k)) / &(FACT i) * EL (i + k) q [hyp];
    thus forall q i.
        i < LENGTH (poly_diff_iter q (SUC k))
        ==> EL i (poly_diff_iter q (SUC k)) =
            &(FACT (i + SUC k)) / &(FACT i) * EL (i + SUC k) q
    proof
      forall q i.
          i < LENGTH (poly_diff (poly_diff_iter q k))
          ==> EL (SUC i) (poly_diff_iter q k) * &(SUC i) =
              (&(FACT (SUC i + k)) * inv (&(FACT i))) * EL (SUC i + k) q [sufficient5] by exec_tactic "let t0 =\n  parse_term\n    \"!q i.  i < LENGTH (poly_diff_iter q k)\\n                  ==> EL i (poly_diff_iter q k) = &(FACT (i + k)) / &(FACT i) * EL (i + k) q\" in\nlet l0 = SPECL [parse_term \"q:(real)list\"; parse_term \"SUC i\"] (ASSUME t0) in\nlet l1 =\n  ONCE_REWRITE_RULE [ARITH_RULE (parse_term \"(SUC i) < x <=> i < (PRE x)\")]\n    l0 in\nlet l2 = ONCE_REWRITE_RULE [GSYM LENGTH_POLY_DIFF] l1 in\nlet l3 = ONCE_REWRITE_RULE [FACT; GSYM REAL_OF_NUM_MUL] l2 in\nlet l4 = ONCE_REWRITE_RULE [GSYM REAL_OF_NUM_MUL] l3 in\nlet l5 = REWRITE_RULE [real_div; REAL_INV_MUL] l4 in\nlet l6 =\n  REAL_ARITH (parse_term \"(w * (inv x) * y ) * z = (w * y * z) * (inv x)\") in\nlet l9 =\n  ONCE_REWRITE_RULE [GSYM REAL_OF_NUM_LT]\n    (ARITH_RULE (parse_term \"0 < SUC i\")) in\nlet l10 = MATCH_MP REAL_EQ_RDIV_EQ l9 in\nlet l11 = ONCE_REWRITE_RULE [l6] l5 in\nlet l12 = ONCE_REWRITE_RULE [real_div] l10 in\nlet l13 = ONCE_REWRITE_RULE [l12] l11 in\nSIMP_TAC [l13; real_div; REAL_MUL_ASSOC]", hyp;
      forall q i.
          i < LENGTH (poly_diff (poly_diff_iter q k))
          ==> EL (SUC i) (poly_diff_iter q k) * &(SUC i) =
              &(FACT (SUC i + k)) / &(FACT i) * EL (SUC i + k) q [sufficient4] by ONCE_REWRITE_TAC [real_div], sufficient5;
      forall q i.
          i < LENGTH (poly_diff (poly_diff_iter q k))
          ==> EL (SUC i) (poly_diff_iter q k) * &(SUC i) =
              &(FACT (i + SUC k)) / &(FACT i) * EL (i + SUC k) q [sufficient3] by ONCE_REWRITE_TAC [ARITH_RULE `i + (SUC k) = (SUC i) + k`], sufficient4;
      forall q i.
          i < LENGTH (poly_diff (poly_diff_iter q k))
          ==> EL i (poly_diff (poly_diff_iter q k)) =
              &(FACT (i + SUC k)) / &(FACT i) * EL (i + SUC k) q [sufficient2] by SIMP_TAC [Pm_eqn4_lhs.EL_POLY_DIFF], hyp, sufficient3;
    qed by ONCE_REWRITE_TAC [Pm_lemma1.PDI_DEF], sufficient2;
  end;
qed by INDUCT_TAC, base, step;
|miz}))
)
(* I think this should hold if we replace [--a;&1] with an arbitrary polynomial q,
 * however the existing ORDER* theorems would not be sufficient to prove it and
 * I don't feel like putting in the effort right now
 *)
let POLY_DIVIDES_POLY_DIFF = PROVE(
    `!p n a.
         (poly_divides (poly_exp [--a;&1] (SUC n)) p)
         ==> (poly_divides (poly_exp [--a;&1] n) (poly_diff p))`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:2178:4:Pm_eqn4_lhs.POLY_DIVIDES_POLY_DIFF:0", {miz|forall p n a.
    poly_divides (poly_exp [--a; &1] (SUC n)) p
    ==> poly_divides (poly_exp [--a; &1] n) (poly_diff p) by exec_tactic "let l0 = ARITH_RULE (parse_term \"op = SUC odp ==> SUC n <= op ==> n <= odp\") in\nlet l1 = ARITH_RULE (parse_term \"(SUC n <= m ) ==> ~(m = 0)\") in\nMESON_TAC [l0; l1; POLY_DIFF_ZERO; ORDER_DIVIDES; ORDER_DIFF]";
|miz}))
)
let POLY_DIVIDES_MUL = PROVE(
    `!p1 p2 p3.poly_divides p1 p2 ==> poly_divides p1 (p2 ** p3)`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:2186:4:Pm_eqn4_lhs.POLY_DIVIDES_MUL:0", {miz|forall p1 p2 p3. poly_divides p1 p2 ==> poly_divides p1 (p2 ** p3)
proof
  now [sufficient2]
    let q p2 p3 p1 be (real)list;
    assume poly p2 = poly (p1 ** q) [hyp];
    thus exists q. poly (p2 ** p3) = poly (p1 ** q)
    proof
      take q ** p3;
    qed by ASM_MESON_TAC [FUN_EQ_THM; POLY_MUL; POLY_MUL_ASSOC], hyp;
  end;
  forall p1 p2 p3.
      (exists q. poly p2 = poly (p1 ** q))
      ==> (exists q. poly (p2 ** p3) = poly (p1 ** q)) [sufficient] by REPEAT STRIP_TAC, sufficient2;
qed by ONCE_REWRITE_TAC [divides], sufficient;
|miz}))
)
let POLY_DIVIDES_MUL3 = PROVE(
    `!p1 p2 p3.(poly_divides p1 p2) ==> (poly_divides p1 (p3 ** p2))`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:2192:4:Pm_eqn4_lhs.POLY_DIVIDES_MUL3:0", {miz|forall p1 p2 p3. poly_divides p1 p2 ==> poly_divides p1 (p3 ** p2)
proof
  now [sufficient2]
    let q p3 p2 p1 be (real)list;
    assume poly p2 = poly (p1 ** q) [hyp];
    thus exists q. poly (p3 ** p2) = poly (p1 ** q)
    proof
      take p3 ** q;
      (forall x. poly p2 x = poly (p1 ** q) x)
      ==> (forall x. poly (p3 ** p2) x = poly (p1 ** p3 ** q) x) [sufficient4] by (REWRITE_TAC [POLY_MUL] THEN MESON_TAC [REAL_MUL_ASSOC; REAL_MUL_SYM]);
      poly p2 = poly (p1 ** q) ==> poly (p3 ** p2) = poly (p1 ** p3 ** q) [sufficient3] by ONCE_REWRITE_TAC [FUN_EQ_THM], sufficient4;
    qed by MATCH_MP_TAC, sufficient3, hyp;
  end;
  forall p1 p2 p3.
      (exists q. poly p2 = poly (p1 ** q))
      ==> (exists q. poly (p3 ** p2) = poly (p1 ** q)) [sufficient] by REPEAT STRIP_TAC, sufficient2;
qed by ONCE_REWRITE_TAC [divides], sufficient;
|miz}))
)
let POLY_DIVIDES_POLY_MUL_ITER = PROVE(
    `!f n v. 1 <= v ==> v <= n ==> poly_divides (f v) (poly_mul_iter f n)`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.POLY_DIVIDES_MUL",POLY_DIVIDES_MUL; "Pm_eqn4_lhs.POLY_DIVIDES_MUL3",POLY_DIVIDES_MUL3] ("@binding:100/e_is_transcendental.ml:2199:4:Pm_eqn4_lhs.POLY_DIVIDES_POLY_MUL_ITER:0", {miz|forall f n v.
    1 <= v ==> v <= n ==> poly_divides (f v) (poly_mul_iter f n)
proof
  let f be num->(real)list;
  forall v. 1 <= v ==> v <= 0 ==> poly_divides (f v) (poly_mul_iter f 0) [base] by ARITH_TAC;
  now [step]
    let n be num;
    assume forall v. 1 <= v ==> v <= n ==> poly_divides (f v) (poly_mul_iter f n) [hyp];
    thus forall v.
        1 <= v
        ==> v <= SUC n
        ==> poly_divides (f v) (poly_mul_iter f (SUC n))
    proof
      forall v.
          1 <= v
          ==> v <= SUC n
          ==> poly_divides (f v) (f (SUC n) ** poly_mul_iter f n) [sufficient]
      proof
        let v be num;
        cases;
        suppose v <= n [case_hyp];
        qed by ASM_MESON_TAC [Pm_eqn4_lhs.POLY_DIVIDES_MUL3], hyp, case_hyp;
        suppose ~(v <= n) [case_hyp2];
          assume 1 <= v [hyp2];
          assume v <= SUC n [hyp3];
        qed by exec_tactic "let l1 = ARITH_RULE (parse_term \"~(v <= n) ==> (v <= SUC n) ==> v = SUC n\") in\nlet l2 = UNDISCH (UNDISCH l1) in\nMESON_TAC [l2; Pm_eqn4_lhs.POLY_DIVIDES_MUL; POLY_DIVIDES_REFL]", hyp, case_hyp2, hyp2, hyp3;
      end;
    qed by ONCE_REWRITE_TAC [Pm_eqn5.POLY_MUL_ITER], sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}))
)
(*
 *  This one was suprisingly tricky to prove...
 *)
let POLY_DIVIDES_POLY_EXP2 = PROVE(
    `!n p1 p2.(poly_divides p1 p2) ==> poly_divides (poly_exp p1 n) (poly_exp p2 n)`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:2215:4:Pm_eqn4_lhs.POLY_DIVIDES_POLY_EXP2:0", {miz|forall n p1 p2.
    poly_divides p1 p2 ==> poly_divides (poly_exp p1 n) (poly_exp p2 n)
proof
  forall p1 p2.
      (exists q. poly p2 = poly (p1 ** q))
      ==> (exists q. poly (poly_exp p2 0) = poly (poly_exp p1 0 ** q)) [base] by MESON_TAC [divides; poly_exp; POLY_DIVIDES_REFL];
  now [step]
    let n be num;
    assume forall p1 p2.
        (exists q. poly p2 = poly (p1 ** q))
        ==> (exists q. poly (poly_exp p2 n) = poly (poly_exp p1 n ** q)) [hyp];
    thus forall p1 p2.
        (exists q. poly p2 = poly (p1 ** q))
        ==> (exists q.
                 poly (poly_exp p2 (SUC n)) =
                 poly (poly_exp p1 (SUC n) ** q))
    proof
      let p1 be (real)list;
      let p2 be (real)list;
      assume exists q. poly p2 = poly (p1 ** q) [hyp2];
      now [sufficient2]
        let q be (real)list;
        assume poly (poly_exp p2 n) = poly (poly_exp p1 n ** q) [hyp3];
        thus exists q. poly (poly_exp p2 (SUC n)) = poly (poly_exp p1 (SUC n) ** q)
        proof
          (exists q. poly p2 = poly (p1 ** q))
          ==> (exists q.
                   poly (poly_exp p2 (SUC n)) = poly (poly_exp p1 (SUC n) ** q)) [sufficient3]
          proof
            assume exists q. poly p2 = poly (p1 ** q) [given];
            consider q' such that poly p2 = poly (p1 ** q') [given_fact] by MESON_TAC, given;
            exists q.
                poly (p2 ** poly_exp p2 n) = poly ((p1 ** poly_exp p1 n) ** q) [sufficient4]
            proof
              take q ** q';
              forall x.
                  poly p2 x * poly (poly_exp p2 n) x =
                  (poly p1 x * poly (poly_exp p1 n) x) * poly q x * poly q' x [sufficient5] by exec_tactic "let l3 =\n  PROVE\n    ((parse_term\n        \"(x2 = x5 * x6 /\\\\ x1 = x4 * x7) ==> (x1:real) * x2 = (x4 * x5) * x6 * x7\"),\n      (MESON_TAC [REAL_MUL_SYM; REAL_MUL_ASSOC])) in\nASM_MESON_TAC [l3; FUN_EQ_THM; POLY_MUL]", hyp, hyp3, given_fact;
            qed by REWRITE_TAC [poly_exp; FUN_EQ_THM; POLY_MUL], sufficient5;
          qed by ONCE_REWRITE_TAC [poly_exp], sufficient4;
        qed by MATCH_MP_TAC, sufficient3, hyp2;
      end;
    qed by exec_tactic "let t0 =\n  parse_term\n    \"!p1 p2.\\n                (?q. poly p2 = poly (p1 ** q))\\n                ==> (?q. poly (poly_exp p2 n) = poly (poly_exp p1 n ** q))\" in\nlet l0 = ASSUME t0 in\nlet l1 = UNDISCH (REWRITE_RULE [divides] (SPEC_ALL l0)) in CHOOSE_TAC l1", hyp, hyp2, sufficient2;
  end;
  forall n p1 p2.
      (exists q. poly p2 = poly (p1 ** q))
      ==> (exists q. poly (poly_exp p2 n) = poly (poly_exp p1 n ** q)) [sufficient] by INDUCT_TAC, base, step;
qed by ONCE_REWRITE_TAC [divides], sufficient;
|miz}))
)
let POLY_EXP_ONE = PROVE(
    `!p .p = poly_exp p 1`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:2234:4:Pm_eqn4_lhs.POLY_EXP_ONE:0", {miz|forall p. p = poly_exp p 1 by MESON_TAC [poly_exp; ARITH_RULE `1 = SUC 0`; POLY_MUL_RID];
|miz}))
)
let POLY_DIVIDES_ROOT = PROVE(
    `!p a.poly_divides [--a;&1] p ==> (poly p a) = &0`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.POLY_EXP_ONE",POLY_EXP_ONE] ("@binding:100/e_is_transcendental.ml:2238:4:Pm_eqn4_lhs.POLY_DIVIDES_ROOT:0", {miz|forall p a. poly_divides [--a; &1] p ==> poly p a = &0 by MESON_TAC
  [ORDER_ROOT;
  ORDER_DIVIDES;
  Pm_eqn4_lhs.POLY_EXP_ONE;
  ARITH_RULE `1 <= ord ==> ~(ord = 0)`];
|miz}))
)

let POLY_DIVIDES_PDI = PROVE(
    `!n p a.
         (poly_divides (poly_exp [--a;&1] (SUC n)) p)
         ==> (poly_divides [--a;&1] (poly_diff_iter p n))`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.PDI_POLY_DIFF_COMM",PDI_POLY_DIFF_COMM; "Pm_eqn4_lhs.POLY_DIVIDES_POLY_DIFF",POLY_DIVIDES_POLY_DIFF] ("@binding:100/e_is_transcendental.ml:2244:4:Pm_eqn4_lhs.POLY_DIVIDES_PDI:0", {miz|forall n p a.
    poly_divides (poly_exp [--a; &1] (SUC n)) p
    ==> poly_divides [--a; &1] (poly_diff_iter p n)
proof
  forall p a.
      poly_divides (poly_exp [--a; &1] (SUC 0)) p
      ==> poly_divides [--a; &1] (poly_diff_iter p 0) [base] by SIMP_TAC [poly_exp; POLY_MUL_RID; Pm_lemma1.PDI_DEF];
  now [step]
    let n be num;
    assume forall p a.
        poly_divides (poly_exp [--a; &1] (SUC n)) p
        ==> poly_divides [--a; &1] (poly_diff_iter p n) [hyp];
    thus forall p a.
        poly_divides (poly_exp [--a; &1] (SUC (SUC n))) p
        ==> poly_divides [--a; &1] (poly_diff_iter p (SUC n))
    proof
      let p be (real)list;
      let a be real;
      assume poly_divides (poly_exp [--a; &1] (SUC (SUC n))) p [hyp2];
    qed by exec_tactic "let t0 =\n  parse_term\n    \"!p a.  poly_divides (poly_exp [--a; &1] (SUC n)) p\\n                     ==> poly_divides [--a; &1] (poly_diff_iter p n)\" in\nlet l0 = ASSUME t0 in\nlet l1 = SPEC (parse_term \"poly_diff p\") l0 in\nlet l2 =\n  SPECL [parse_term \"p:(real)list\"; parse_term \"SUC n\"; parse_term \"a:real\"]\n    Pm_eqn4_lhs.POLY_DIVIDES_POLY_DIFF in\nlet l3 = UNDISCH l2 in\nlet l4 = MATCH_MP l1 l3 in\nASM_MESON_TAC [l4; Pm_lemma1.PDI_DEF; Pm_eqn4_lhs.PDI_POLY_DIFF_COMM]", hyp, hyp2;
  end;
qed by INDUCT_TAC, base, step;
|miz}))
)
let POLY_DIVIDES_PDI2 = PROVE(
     `!n m p a.
          m > n
          ==> (poly_divides (poly_exp [--a;&1] m) p)
          ==> (poly_divides [--a;&1] (poly_diff_iter p n))`,
     (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.POLY_DIVIDES_PDI",POLY_DIVIDES_PDI] ("@binding:100/e_is_transcendental.ml:2260:4:Pm_eqn4_lhs.POLY_DIVIDES_PDI2:0", {miz|forall n m p a.
    m > n
    ==> poly_divides (poly_exp [--a; &1] m) p
    ==> poly_divides [--a; &1] (poly_diff_iter p n) by MESON_TAC
  [POLY_EXP_DIVIDES;
  Pm_eqn4_lhs.POLY_DIVIDES_PDI;
  ARITH_RULE `m > n <=> (SUC n) <= m`];
|miz}))
)
let TAIL_GUNNER = PROVE(
    ` x < p ==> 1 <= v ==> v <= n ==>
      poly (poly_diff_iter
           (poly_exp [&0; &1] (p - 1) **
            poly_exp (poly_mul_iter (\i. [-- &i; &1]) n) p)
          x)
          (&v)
       = &0 `,
     (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.POLY_DIVIDES_MUL3",POLY_DIVIDES_MUL3; "Pm_eqn4_lhs.POLY_DIVIDES_PDI2",POLY_DIVIDES_PDI2; "Pm_eqn4_lhs.POLY_DIVIDES_POLY_EXP2",POLY_DIVIDES_POLY_EXP2; "Pm_eqn4_lhs.POLY_DIVIDES_POLY_MUL_ITER",POLY_DIVIDES_POLY_MUL_ITER; "Pm_eqn4_lhs.POLY_DIVIDES_ROOT",POLY_DIVIDES_ROOT] ("@binding:100/e_is_transcendental.ml:2268:4:Pm_eqn4_lhs.TAIL_GUNNER:0", {miz|parameter n p x v be num;
x < p
==> 1 <= v
==> v <= n
==> poly
    (poly_diff_iter
     (poly_exp [&0; &1] (p - 1) **
      poly_exp (poly_mul_iter (\i. [-- &i; &1]) n) p)
    x)
    (&v) =
    &0 by MESON_TAC
  [Pm_eqn4_lhs.POLY_DIVIDES_ROOT;
  ARITH_RULE `x < p <=> (p:num) > x`;
  Pm_eqn4_lhs.POLY_DIVIDES_PDI2;
  Pm_eqn4_lhs.POLY_DIVIDES_MUL3;
  Pm_eqn4_lhs.POLY_DIVIDES_POLY_EXP2;
  Pm_eqn4_lhs.POLY_DIVIDES_POLY_MUL_ITER];
|miz}))
)

let IS_INT_POLY = PROVE(
    `!p x.(integer x) ==> (ALL integer p) ==> integer (poly p x)`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.N_IS_INT",N_IS_INT] ("@binding:100/e_is_transcendental.ml:2281:4:Pm_eqn4_lhs.IS_INT_POLY:0", {miz|forall p x. integer x ==> ALL integer p ==> integer (poly p x)
proof
  forall x. integer x ==> ALL integer [] ==> integer (poly [] x) [base] by ASM_MESON_TAC [Pm_eqn4_lhs.N_IS_INT; ALL; poly; INTEGER_ADD; INTEGER_MUL];
  now [step]
    let h be real;
    let t be (real)list;
    assume forall x. integer x ==> ALL integer t ==> integer (poly t x) [hyp];
    thus forall x.
        integer x
        ==> ALL integer (CONS h t)
        ==> integer (poly (CONS h t) x) by ASM_MESON_TAC [Pm_eqn4_lhs.N_IS_INT; ALL; poly; INTEGER_ADD; INTEGER_MUL], hyp;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}))
)
(*  surprising the MESON needs so much help with the rewrites here
 *  (i.e. i though i could just hit it with ASM_MESON_TAC with all four thms
 *)
let INV_POLY_CMUL = PROVE(
    `!y x . (~(x = &0)) ==> (x) ## (inv x) ## y = y`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:2289:4:Pm_eqn4_lhs.INV_POLY_CMUL:0", {miz|!(y:(real)list) (x:real).
    ~((x:real) = (real_of_num:num->real)0)
    ==> (poly_cmul:real->(real)list->(real)list) (x:real)
        ((poly_cmul:real->(real)list->(real)list)
         ((real_inv:real->real) (x:real))
        (y:(real)list)) =
        (y:(real)list) [1]
proof
  !(x:real).
      ~((x:real) = (real_of_num:num->real)0)
      ==> (poly_cmul:real->(real)list->(real)list) (x:real)
          ((poly_cmul:real->(real)list->(real)list)
           ((real_inv:real->real) (x:real))
          []) =
          [] [2] by ASM_MESON_TAC [poly_cmul];
  !(h:real) (t:(real)list).
      (!(x:real).
           ~((x:real) = (real_of_num:num->real)0)
           ==> (poly_cmul:real->(real)list->(real)list) (x:real)
               ((poly_cmul:real->(real)list->(real)list)
                ((real_inv:real->real) (x:real))
               (t:(real)list)) =
               (t:(real)list))
      ==> (!(x:real).
               ~((x:real) = (real_of_num:num->real)0)
               ==> (poly_cmul:real->(real)list->(real)list) (x:real)
                   ((poly_cmul:real->(real)list->(real)list)
                    ((real_inv:real->real) (x:real))
                   ((CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list))) =
                   (CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list)) [3]
  proof
    let h be real;
    let t be (real)list;
    assume !(x:real).
               ~((x:real) = (real_of_num:num->real)0)
               ==> (poly_cmul:real->(real)list->(real)list) (x:real)
                   ((poly_cmul:real->(real)list->(real)list)
                    ((real_inv:real->real) (x:real))
                   (t:(real)list)) =
                   (t:(real)list) [4];
    !(x:real).
    ~((x:real) = (real_of_num:num->real)0)
    ==> (poly_cmul:real->(real)list->(real)list) (x:real)
    ((poly_cmul:real->(real)list->(real)list)
    ((real_inv:real->real) (x:real))
    ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) =
    (CONS:real->(real)list->(real)list) (h:real) (t:(real)list) [5]
    proof
      let x be real;
      assume ~((x:real) = (real_of_num:num->real)0) [6];
      (CONS:real->(real)list->(real)list)
      ((real_mul:real->real->real)
       ((real_mul:real->real->real) (x:real)
       ((real_inv:real->real) (x:real)))
      (h:real))
      ((poly_cmul:real->(real)list->(real)list) (x:real)
      ((poly_cmul:real->(real)list->(real)list)
       ((real_inv:real->real) (x:real))
      (t:(real)list))) =
      (CONS:real->(real)list->(real)list) (h:real) (t:(real)list) [7]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [REAL_MUL_RINV; REAL_MUL_LID]),4,6;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [poly_cmul; REAL_MUL_ASSOC]),4,6,7;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}))
)
let INV_POLY_CMUL2 = PROVE(
    `!y x . (~(x = &0)) ==> (inv x) ## (x) ## y = y`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.INV_POLY_CMUL",INV_POLY_CMUL] ("@binding:100/e_is_transcendental.ml:2298:4:Pm_eqn4_lhs.INV_POLY_CMUL2:0", {miz|forall y x. ~(x = &0) ==> inv x ## x ## y = y by MESON_TAC [Pm_eqn4_lhs.INV_POLY_CMUL; REAL_INV_INV; REAL_INV_EQ_0];
|miz}))
)
(* the final ASM_MESON_TAC fails if poly_cmul is rolled into the thm list *)
let POLY_CMUL_EQUALS = PROVE(
    `!z x y. (~(z = &0)) ==> ((x = y) <=> (z ## x = z ## y))`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:2303:4:Pm_eqn4_lhs.POLY_CMUL_EQUALS:0", {miz|forall z x y. ~(z = &0) ==> (x = y <=> z ## x = z ## y)
proof
  let z be real;
  let x y be (real)list;
  assume ~(z = &0) [hyp];
  x = y ==> z ## x = z ## y [forward] by SIMP_TAC [];
  z ## x = z ## y ==> x = y [backward]
  proof
    (forall x. z ## x = z ## [] ==> x = []) [base]
    proof
      z ## ([] :(real)list) = z ## ([] :(real)list)
      ==> ([] :(real)list) = ([] :(real)list) [base2] by SIMP_TAC [POLY_CMUL_CLAUSES];
      now [step]
        let h be real;
        let t be (real)list;
        assume (z ## t = z ## [] ==> t = []) [hyp2];
        thus (z ## CONS h t = z ## [] ==> CONS h t = []) by ASM_MESON_TAC [POLY_CMUL_CLAUSES; NOT_CONS_NIL], hyp, hyp2;
      end;
    qed by LIST_INDUCT_TAC, base2, step;
    now [step2]
      let h be real;
      let t be (real)list;
      assume forall x. z ## x = z ## t ==> x = t [hyp3];
      thus forall x. z ## x = z ## CONS h t ==> x = CONS h t
      proof
        z ## [] = z ## CONS h t ==> [] = CONS h t [base3] by ASM_MESON_TAC [POLY_CMUL_CLAUSES; NOT_CONS_NIL], hyp, hyp3;
        now [step3]
          let h' be real;
          let t' be (real)list;
          assume z ## t' = z ## CONS h t ==> t' = CONS h t [hyp4];
          thus z ## CONS h' t' = z ## CONS h t ==> CONS h' t' = CONS h t by (ONCE_REWRITE_TAC [poly_cmul] THEN ASM_MESON_TAC [REAL_EQ_LCANCEL_IMP; CONS_11]), hyp, hyp3, hyp4;
        end;
      qed by LIST_INDUCT_TAC, base3, step3;
    end;
    forall y x. z ## x = z ## y ==> x = y [sufficient2] by LIST_INDUCT_TAC, base, step2;
    forall x. z ## x = z ## y ==> x = y [sufficient] by SPEC_TAC (`y:(real)list`, `y:(real)list`), hyp, sufficient2;
  qed by SPEC_TAC (`x:(real)list`, `x:(real)list`), hyp, sufficient;
qed by EQ_TAC, forward, backward;
|miz}))
)
let PDI_LENGTH_THM = PROVE(
    `!f n. LENGTH(poly_diff_iter f n) = (LENGTH f) - n`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:2320:4:Pm_eqn4_lhs.PDI_LENGTH_THM:0", {miz|forall f n. LENGTH (poly_diff_iter f n) = LENGTH f - n
proof
  let f be (real)list;
  LENGTH (poly_diff_iter f 0) = LENGTH f - 0 [base] by SIMP_TAC [Pm_lemma1.PDI_DEF; ARITH_RULE `(x:num) - 0 = x`];
  now [step]
    let n be num;
    assume LENGTH (poly_diff_iter f n) = LENGTH f - n [hyp];
    thus LENGTH (poly_diff_iter f (SUC n)) = LENGTH f - SUC n
    proof
      LENGTH (poly_diff (poly_diff_iter f n)) = LENGTH f - SUC n [sufficient] by (ONCE_REWRITE_TAC [LENGTH_POLY_DIFF] THEN ASM_ARITH_TAC), hyp;
    qed by ONCE_REWRITE_TAC [Pm_lemma1.PDI_DEF], sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}))
)
let CAPTAINS_CLOTHES = PROVE(
    `! k q.
     (ALL integer q) ==>
     ? r .(ALL integer r) /\ r = (inv (&(FACT k))) ## (poly_diff_iter q k)`
    ,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.ALL_IMP_EL",ALL_IMP_EL; "Pm_eqn4_lhs.IS_INT_FACT_DIV_FACT_DIV_FACT",IS_INT_FACT_DIV_FACT_DIV_FACT; "Pm_eqn4_lhs.PDI_COEFF_FACT",PDI_COEFF_FACT; "Pm_eqn4_lhs.PDI_LENGTH_THM",PDI_LENGTH_THM; "Pm_eqn4_lhs.POLY_CMUL_EL",POLY_CMUL_EL] ("@binding:100/e_is_transcendental.ml:2327:4:Pm_eqn4_lhs.CAPTAINS_CLOTHES:0", {miz|forall k q.
    ALL integer q
    ==> (exists r.
             ALL integer r /\ r = inv (&(FACT k)) ## poly_diff_iter q k)
proof
  let k be num;
  let q be (real)list;
  assume ALL integer q [hyp];
  take inv (&(FACT k)) ## poly_diff_iter q k;
  forall i.
      i < LENGTH (inv (&(FACT k)) ## poly_diff_iter q k)
      ==> integer (EL i (inv (&(FACT k)) ## poly_diff_iter q k)) [sufficient2]
  proof
    let i be num;
    assume i < LENGTH (inv (&(FACT k)) ## poly_diff_iter q k) [hyp2];
    integer (inv (&(FACT k)) * &(FACT (i + k)) / &(FACT i)) /\
    integer (EL (i + k) q) [sufficient6]
    proof
      thus integer (inv (&(FACT k)) * &(FACT (i + k)) / &(FACT i)) by MESON_TAC
        [Pm_eqn4_lhs.IS_INT_FACT_DIV_FACT_DIV_FACT;
        REAL_MUL_SYM;
        real_div;
        REAL_MUL_ASSOC], hyp, hyp2;
      thus integer (EL (i + k) q) by exec_tactic "let l3 =\n  PROVE\n    ((parse_term\n        \"i < LENGTH( inv (&(FACT k)) ## poly_diff_iter q k)\\n                     ==> (i + k) < LENGTH q\"),\n      (MESON_TAC\n         [Pm_eqn4_lhs.PDI_LENGTH_THM;\n         POLY_CMUL_LENGTH;\n         ARITH_RULE (parse_term \"(i:num) < f -k ==> (i+k) < f\")])) in\nASM_MESON_TAC [l3; Pm_eqn4_lhs.ALL_IMP_EL]", hyp, hyp2;
    end;
    integer
    ((inv (&(FACT k)) * &(FACT (i + k)) / &(FACT i)) * EL (i + k) q) [sufficient5] by MATCH_MP_TAC INTEGER_MUL, sufficient6;
    integer (inv (&(FACT k)) * &(FACT (i + k)) / &(FACT i) * EL (i + k) q) [sufficient4] by ONCE_REWRITE_TAC [REAL_MUL_ASSOC], sufficient5;
    integer (inv (&(FACT k)) * EL i (poly_diff_iter q k)) [sufficient3] by exec_tactic "let l1 =\n  ONCE_REWRITE_RULE\n    [GSYM (SPEC (parse_term \"inv (&(FACT k))\") POLY_CMUL_LENGTH)]\n    Pm_eqn4_lhs.PDI_COEFF_FACT in\nlet l2 = UNDISCH (SPEC_ALL l1) in ONCE_REWRITE_TAC [l2]", hyp, hyp2, sufficient4;
  qed by ASM_SIMP_TAC
    [ONCE_REWRITE_RULE [GSYM POLY_CMUL_LENGTH] Pm_eqn4_lhs.POLY_CMUL_EL], hyp, hyp2, sufficient3;
  ALL integer (inv (&(FACT k)) ## poly_diff_iter q k) [sufficient] by ONCE_REWRITE_TAC [GSYM ALL_EL], sufficient2;
qed by SIMP_TAC [], hyp, sufficient;
|miz}))
)
let MESSY_JESSE2 = PROVE(
  `n > 0 ==> p > n ==>
     (? (Bs:num->num->real). ! v .
         (1 <= v) ==> (v <= n) ==>
         (    (! i . (integer (Bs v i)))
           /\ (poly (SOD (g n p)) (&v)) =
                 ((real_of_num 1) / (&(FACT (p - 1)))) *
                   (psum (0,LENGTH (g n p))
                      (\i. (&(FACT i)) * (Bs v i)))
           /\ (! i. (i < p) ==> (Bs v i) = &0)  ))`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.ALL_IS_INT_POLY_EXP",ALL_IS_INT_POLY_EXP; "Pm_eqn4_lhs.ALL_IS_INT_POLY_MUL",ALL_IS_INT_POLY_MUL; "Pm_eqn4_lhs.ALL_IS_INT_POLY_MUL_ITER",ALL_IS_INT_POLY_MUL_ITER; "Pm_eqn4_lhs.CAPTAINS_CLOTHES",CAPTAINS_CLOTHES; "Pm_eqn4_lhs.INV_POLY_CMUL",INV_POLY_CMUL; "Pm_eqn4_lhs.INV_POLY_CMUL2",INV_POLY_CMUL2; "Pm_eqn4_lhs.IS_INT_POLY",IS_INT_POLY; "Pm_eqn4_lhs.N_IS_INT",N_IS_INT; "Pm_eqn4_lhs.POLY_CMUL_EQUALS",POLY_CMUL_EQUALS; "Pm_eqn4_lhs.POLY_CMUL_PDI",POLY_CMUL_PDI; "Pm_eqn4_lhs.REAL_FACT_NZ",REAL_FACT_NZ; "Pm_eqn4_lhs.REAL_MUL_DIV_ASSOC",REAL_MUL_DIV_ASSOC; "Pm_eqn4_lhs.TAIL_GUNNER",TAIL_GUNNER] ("@binding:100/e_is_transcendental.ml:2349:4:Pm_eqn4_lhs.MESSY_JESSE2:0", {miz|parameter n p be num;
n > 0
==> p > n
==> (exists Bs.
         forall v.
             1 <= v
             ==> v <= n
             ==> (forall i. integer (Bs v i)) /\
                 poly (SOD (g n p)) (&v) =
                 &1 / &(FACT (p - 1)) *
                 sum (0,LENGTH (g n p)) (\i. &(FACT i) * Bs v i) /\
                 (forall i. i < p ==> Bs v i = &0))
proof
  assume n > 0 [hyp];
  assume p > n [hyp2];
  take \v x.
      if x <= LENGTH (g n p)
      then poly
           (inv (&(FACT x)) ##
            poly_diff_iter
            (poly_exp [&0; &1] (p - 1) **
             poly_exp (poly_mul_iter (\i. [-- &i; &1]) n) p)
            x)
           (&v)
      else &0;
  now [branch]
    let v i be num;
    assume 1 <= v [hyp3];
    assume v <= n [hyp4];
    thus integer
    ((\v x.
          if x <= LENGTH (g n p)
          then poly
               (inv (&(FACT x)) ##
                poly_diff_iter
                (poly_exp [&0; &1] (p - 1) **
                 poly_exp (poly_mul_iter (\i. [-- &i; &1]) n) p)
                x)
               (&v)
          else &0)
     v
    i)
    proof
      integer
      (if i <= LENGTH (g n p)
       then poly
            (inv (&(FACT i)) ##
             poly_diff_iter
             (poly_exp [&0; &1] (p - 1) **
              poly_exp (poly_mul_iter (\i. [-- &i; &1]) n) p)
             i)
            (&v)
       else &0) [sufficient]
      proof
        cases;
        suppose i <= LENGTH (g n p) [case_hyp];
          integer
          (poly
           (inv (&(FACT i)) ##
            poly_diff_iter
            (poly_exp [&0; &1] (p - 1) **
             poly_exp (poly_mul_iter (\i. [-- &i; &1]) n) p)
            i)
          (&v)) [sufficient2]
          proof
            cases;
            suppose i < p [case_hyp2];
            qed by ASM_MESON_TAC
              [POLY_CMUL;
              Pm_eqn4_lhs.TAIL_GUNNER;
              Pm_eqn4_lhs.N_IS_INT;
              REAL_ARITH `(x:real) * (&0) = &0`], hyp, hyp2, hyp3, hyp4, case_hyp, case_hyp2;
            suppose ~(i < p) [case_hyp3];
              p <= i [fact] by MATCH_ACCEPT_TAC (UNDISCH (ARITH_RULE `~(i < (p:num)) ==> (p <= i)`)), case_hyp3;
              now [sufficient3]
                let r be (real)list;
                assume ALL integer r /\
                poly_diff_iter
                (poly_exp [&0; &1] (p - 1) **
                 poly_exp (poly_mul_iter (\i. [-- &i; &1]) n) p)
                i =
                &(FACT i) ## r [hyp5];
                thus integer
                (poly
                 (inv (&(FACT i)) ##
                  poly_diff_iter
                  (poly_exp [&0; &1] (p - 1) **
                   poly_exp (poly_mul_iter (\i. [-- &i; &1]) n) p)
                  i)
                (&v))
                proof
                  now [sufficient4]
                    assume ALL integer r [hyp6];
                    assume poly_diff_iter
                    (poly_exp [&0; &1] (p - 1) **
                     poly_exp (poly_mul_iter (\i. [-- &i; &1]) n) p)
                    i =
                    &(FACT i) ## r [hyp7];
                    thus integer
                    (poly
                     (inv (&(FACT i)) ##
                      poly_diff_iter
                      (poly_exp [&0; &1] (p - 1) **
                       poly_exp (poly_mul_iter (\i. [-- &i; &1]) n) p)
                      i)
                    (&v))
                    proof
                      integer (poly r (&v)) [sufficient5] by ASM_MESON_TAC [Pm_eqn4_lhs.N_IS_INT; Pm_eqn4_lhs.IS_INT_POLY], hyp, hyp2, hyp3, hyp4, case_hyp, case_hyp3, fact, hyp6, hyp7;
                    qed by exec_tactic "let l12_0 =\n  SPECL [parse_term \"y:(real)list\"; parse_term \"(real_of_num (FACT i))\"]\n    Pm_eqn4_lhs.INV_POLY_CMUL2 in\nlet l12 = SIMP_RULE [Pm_eqn4_lhs.REAL_FACT_NZ] l12_0 in ASM_REWRITE_TAC [l12]", hyp, hyp2, hyp3, hyp4, case_hyp, case_hyp3, fact, hyp6, hyp7, sufficient5;
                  end;
                qed by exec_tactic "let l0 =\n  PROVE\n    ((parse_term \"ALL integer [&0;&1]\"),\n      (MESON_TAC [ALL; Pm_eqn4_lhs.N_IS_INT])) in\nlet t0 =\n  parse_term\n    \"(poly_exp [&0; &1] (p - 1) **\\n              poly_exp (poly_mul_iter (\\\\i. [-- &i; &1]) n) p)\" in\nlet l2 = SPECL [parse_term \"i:num\"; t0] Pm_eqn4_lhs.CAPTAINS_CLOTHES in\nlet l3 =\n  PROVE\n    ((parse_term\n        \"ALL integer (poly_exp [&0; &1] (p - 1) ** poly_exp (poly_mul_iter (\\\\i. [-- &i; &1]) n) p)\"),\n      (MESON_TAC\n         [l0;\n         Pm_eqn4_lhs.ALL_IS_INT_POLY_MUL;\n         Pm_eqn4_lhs.ALL_IS_INT_POLY_EXP;\n         Pm_eqn4_lhs.ALL_IS_INT_POLY_MUL_ITER])) in\nlet l4 = MP l2 l3 in\nlet l7 = ONCE_REWRITE_RULE [GSYM REAL_OF_NUM_EQ] FACT_NZ in\nlet l8 =\n  SIMP_RULE [l7]\n    (SPEC (parse_term \"(&(FACT i)):real\") Pm_eqn4_lhs.POLY_CMUL_EQUALS) in\nlet l10_0 =\n  SPECL [parse_term \"y:(real)list\"; parse_term \"(real_of_num (FACT i))\"]\n    Pm_eqn4_lhs.INV_POLY_CMUL in\nlet l10 = SIMP_RULE [Pm_eqn4_lhs.REAL_FACT_NZ] l10_0 in\nlet l9 = ONCE_REWRITE_RULE [l8] l4 in\nlet l11 = GSYM (ONCE_REWRITE_RULE [l10] l9) in\nSPLIT_CONJOINED_ASSUMPT_TAC (Stdlib.snd (dest_exists (concl l11)))", hyp, hyp2, hyp3, hyp4, case_hyp, case_hyp3, fact, hyp5, sufficient4;
              end;
            qed by exec_tactic "let l0 =\n  PROVE\n    ((parse_term \"ALL integer [&0;&1]\"),\n      (MESON_TAC [ALL; Pm_eqn4_lhs.N_IS_INT])) in\nlet t0 =\n  parse_term\n    \"(poly_exp [&0; &1] (p - 1) **\\n              poly_exp (poly_mul_iter (\\\\i. [-- &i; &1]) n) p)\" in\nlet l2 = SPECL [parse_term \"i:num\"; t0] Pm_eqn4_lhs.CAPTAINS_CLOTHES in\nlet l3 =\n  PROVE\n    ((parse_term\n        \"ALL integer (poly_exp [&0; &1] (p - 1) ** poly_exp (poly_mul_iter (\\\\i. [-- &i; &1]) n) p)\"),\n      (MESON_TAC\n         [l0;\n         Pm_eqn4_lhs.ALL_IS_INT_POLY_MUL;\n         Pm_eqn4_lhs.ALL_IS_INT_POLY_EXP;\n         Pm_eqn4_lhs.ALL_IS_INT_POLY_MUL_ITER])) in\nlet l4 = MP l2 l3 in\nlet l7 = ONCE_REWRITE_RULE [GSYM REAL_OF_NUM_EQ] FACT_NZ in\nlet l8 =\n  SIMP_RULE [l7]\n    (SPEC (parse_term \"(&(FACT i)):real\") Pm_eqn4_lhs.POLY_CMUL_EQUALS) in\nlet l10_0 =\n  SPECL [parse_term \"y:(real)list\"; parse_term \"(real_of_num (FACT i))\"]\n    Pm_eqn4_lhs.INV_POLY_CMUL in\nlet l10 = SIMP_RULE [Pm_eqn4_lhs.REAL_FACT_NZ] l10_0 in\nlet l9 = ONCE_REWRITE_RULE [l8] l4 in\nlet l11 = GSYM (ONCE_REWRITE_RULE [l10] l9) in CHOOSE_TAC l11", hyp, hyp2, hyp3, hyp4, case_hyp, case_hyp3, fact, sufficient3;
          end;
        qed by ASM_SIMP_TAC [], hyp, hyp2, hyp3, hyp4, case_hyp, sufficient2;
        suppose ~(i <= LENGTH (g n p)) [case_hyp4];
        qed by ASM_MESON_TAC [Pm_eqn4_lhs.N_IS_INT], hyp, hyp2, hyp3, hyp4, case_hyp4;
      end;
    qed by BETA_TAC, hyp, hyp2, hyp3, hyp4, sufficient;
  end;
  now [branch2]
    let v be num;
    assume 1 <= v [hyp8];
    assume v <= n [hyp9];
    thus poly (SOD (g n p)) (&v) =
    &1 / &(FACT (p - 1)) *
    sum (0,LENGTH (g n p))
    (\i.
         &(FACT i) *
         (\v x.
              if x <= LENGTH (g n p)
              then poly
                   (inv (&(FACT x)) ##
                    poly_diff_iter
                    (poly_exp [&0; &1] (p - 1) **
                     poly_exp (poly_mul_iter (\i. [-- &i; &1]) n) p)
                    x)
                   (&v)
              else &0)
         v
         i)
    proof
      poly (SOD (g n p)) (&v) =
      &1 / &(FACT (p - 1)) *
      sum (0,LENGTH (g n p))
      (\i.
           poly
           (poly_diff_iter
            (poly_exp [&0; &1] (p - 1) **
             poly_exp (poly_mul_iter (\i. [-- &i; &1]) n) p)
           i)
           (&v)) [sufficient8] by exec_tactic "let lass2 =\n  SPECL [parse_term \"g n p\"; parse_term \"x:real\"; parse_term \"v:real\"]\n    Pm_lemma2.PLANETMATH_LEMMA_2_B in\nlet lass3 = BETA_RULE lass2 in\nlet lass4 =\n  CONV_RULE (RAND_CONV (RAND_CONV (REWRITE_CONV [Pm_eqn5.PLANETMATH_EQN_5])))\n    lass3 in\nlet lass5 = REWRITE_RULE [POLY_CMUL; Pm_eqn4_lhs.POLY_CMUL_PDI] lass4 in\nlet lass6 =\n  CONV_RULE\n    (RAND_CONV\n       (ONCE_REWRITE_CONV [GSYM (ISPEC (parse_term \"f:num->real\") ETA_AX)]))\n    (SPEC_ALL SUM_CMUL) in\nlet lass7 = ONCE_REWRITE_RULE [GSYM REAL_MUL_ASSOC] lass5 in\nlet lass8 = REWRITE_RULE [lass6] lass7 in\nlet lass10 = ONCE_REWRITE_RULE [Pm_eqn4_lhs.REAL_MUL_DIV_ASSOC] lass8 in\nlet lass11 = ONCE_REWRITE_RULE [real_div] lass10 in\nlet lass12 = REAL_ARITH (parse_term \"((w:real) * x * y) * z = w * x * y * z\") in\nlet lass13 = ONCE_REWRITE_RULE [lass12] lass11 in\nlet lass14 = REWRITE_RULE [lass6] lass13 in\nlet MUL_ONE = REAL_ARITH (parse_term \"! x.(&1) * x = x /\\\\ x * (&1) = x\") in\nlet lass15 =\n  SIMP_RULE [REAL_MUL_LINV; Pm_eqn4_lhs.REAL_FACT_NZ; MUL_ONE] lass14 in\nSIMP_TAC [lass15; REAL_INV_1OVER]", hyp, hyp2, hyp8, hyp9;
      poly (SOD (g n p)) (&v) =
      &1 / &(FACT (p - 1)) *
      sum (0,LENGTH (g n p))
      (\i.
           &(FACT i) *
           poly
           (inv (&(FACT i)) ##
            poly_diff_iter
            (poly_exp [&0; &1] (p - 1) **
             poly_exp (poly_mul_iter (\i. [-- &i; &1]) n) p)
            i)
           (&v)) [sufficient7] by exec_tactic "let l7 = ONCE_REWRITE_RULE [GSYM REAL_OF_NUM_EQ] FACT_NZ in\nlet l18 = MATCH_MP REAL_MUL_RINV (SPEC (parse_term \"i:num\") l7) in\nSIMP_TAC [POLY_CMUL; l18; REAL_MUL_ASSOC; REAL_MUL_LID]", hyp, hyp2, hyp8, hyp9, sufficient8;
      poly (SOD (g n p)) (&v) =
      &1 / &(FACT (p - 1)) *
      sum (0,LENGTH (g n p))
      (\i.
           &(FACT i) *
           (if i <= LENGTH (g n p)
            then poly
                 (inv (&(FACT i)) ##
                  poly_diff_iter
                  (poly_exp [&0; &1] (p - 1) **
                   poly_exp (poly_mul_iter (\i. [-- &i; &1]) n) p)
                  i)
                 (&v)
            else &0)) [sufficient6] by exec_tactic "let l133 =\n  PROVE\n    ((parse_term\n        \"\\n      (psum (0,m) (\\\\i.(x i) * (if i <= m then (y i) else c))) =\\n      (psum (0,m) (\\\\i.(x i) * (y i)))\"),\n      (MESON_TAC\n         [SUM_EQ;\n         ARITH_RULE (parse_term \"(0 <= i /\\\\ i < (m:num) + 0) ==> i <= m\")])) in\nSIMP_TAC [l133]", hyp, hyp2, hyp8, hyp9, sufficient7;
    qed by BETA_TAC, hyp, hyp2, hyp8, hyp9, sufficient6;
  end;
  now [branch3]
    let v i be num;
    assume 1 <= v [hyp10];
    assume v <= n [hyp11];
    assume i < p [hyp12];
    thus (\v x.
         if x <= LENGTH (g n p)
         then poly
              (inv (&(FACT x)) ##
               poly_diff_iter
               (poly_exp [&0; &1] (p - 1) **
                poly_exp (poly_mul_iter (\i. [-- &i; &1]) n) p)
               x)
              (&v)
         else &0)
    v
    i =
    &0
    proof
      (if i <= LENGTH (g n p)
       then poly
            (inv (&(FACT i)) ##
             poly_diff_iter
             (poly_exp [&0; &1] (p - 1) **
              poly_exp (poly_mul_iter (\i. [-- &i; &1]) n) p)
             i)
            (&v)
       else &0) =
      &0 [sufficient9] by exec_tactic "let root_canal = REAL_ARITH (parse_term \"(x:real) * (&0) = &0\") in\nASM_MESON_TAC [Pm_eqn4_lhs.TAIL_GUNNER; POLY_CMUL; root_canal]", hyp, hyp2, hyp10, hyp11, hyp12;
    qed by BETA_TAC, hyp, hyp2, hyp10, hyp11, hyp12, sufficient9;
  end;
qed by REPEAT STRIP_TAC, hyp, hyp2, branch, branch2, branch3;
|miz}))
)
let INTEGER_PSUM = PROVE(
    `!f m.(! i . i < m ==> integer (f i)) ==> (integer (psum (0,m) f))`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.N_IS_INT",N_IS_INT] ("@binding:100/e_is_transcendental.ml:2424:4:Pm_eqn4_lhs.INTEGER_PSUM:0", {miz|forall f m.
    (forall i. i < m ==> integer (f i)) ==> integer (sum (0,m) f)
proof
  let f be num->real;
  (forall i. i < 0 ==> integer (f i)) ==> integer (sum (0,0) f) [base] by MESON_TAC [sum; int_of_num; int_of_num_th; Pm_eqn4_lhs.N_IS_INT];
  now [step]
    let m be num;
    assume (forall i. i < m ==> integer (f i)) ==> integer (sum (0,m) f) [hyp];
    thus (forall i. i < SUC m ==> integer (f i)) ==> integer (sum (0,SUC m) f)
    proof
      (forall i. i < SUC m ==> integer (f i)) ==> integer (sum (0,m) f + f m) [sufficient]
      proof
        assume forall i. i < SUC m ==> integer (f i) [hyp2];
        integer (sum (0,m) f) /\ integer (f m) [sufficient2] by exec_tactic "let l0 = ASSUME (parse_term \"!i. i < SUC m ==> integer (f i)\") in\nlet l1 = SPEC (parse_term \"m:num\") l0 in\nlet l2 = SIMP_RULE [ARITH_RULE (parse_term \"m < SUC m\")] l1 in\nASM_MESON_TAC [l2; ARITH_RULE (parse_term \"(i:num) < m ==> i < SUC m\")]", hyp, hyp2;
      qed by MATCH_MP_TAC INTEGER_ADD, sufficient2;
    qed by SIMP_TAC [sum; ARITH_RULE `0 + (x:num) = x`], hyp, sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}))
)
let INT_DIVIDES_PSUM = PROVE(
    `!f m p.(! i . i < m ==>
             ((integer (f i)) /\ (int_divides p (int_of_real (f i)))))
                ==> (int_divides p (int_of_real (psum (0,m) f)))`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.INTEGER_PSUM",INTEGER_PSUM; "Pm_eqn4_lhs.INT_OF_REAL_ADD",INT_OF_REAL_ADD] ("@binding:100/e_is_transcendental.ml:2436:4:Pm_eqn4_lhs.INT_DIVIDES_PSUM:0", {miz|forall f m p.
    (forall i. i < m ==> integer (f i) /\ p divides int_of_real (f i))
    ==> p divides int_of_real (sum (0,m) f)
proof
  let f be num->real;
  forall p.
      (forall i. i < 0 ==> integer (f i) /\ p divides int_of_real (f i))
      ==> p divides int_of_real (sum (0,0) f) [base] by MESON_TAC [sum; int_of_num; int_of_num_th; INT_DIVIDES_0];
  now [step]
    let m be num;
    assume forall p.
        (forall i. i < m ==> integer (f i) /\ p divides int_of_real (f i))
        ==> p divides int_of_real (sum (0,m) f) [hyp];
    thus forall p.
        (forall i.
             i < SUC m ==> integer (f i) /\ p divides int_of_real (f i))
        ==> p divides int_of_real (sum (0,SUC m) f)
    proof
      forall p.
          (forall i.
               i < SUC m ==> integer (f i) /\ p divides int_of_real (f i))
          ==> p divides int_of_real (sum (0,m) f + f m) [sufficient]
      proof
        (forall i. i < m ==> integer (f i)) ==> integer (sum (0,m) f) [fact] by MATCH_ACCEPT_TAC (SPECL [`f:num->real`; `m:num`]
             Pm_eqn4_lhs.INTEGER_PSUM);
        let p be int;
        assume forall i. i < SUC m ==> integer (f i) /\ p divides int_of_real (f i) [hyp2];
        p divides int_of_real (sum (0,m) f) /\ p divides int_of_real (f m) [sufficient3]
        proof
          thus p divides int_of_real (sum (0,m) f) by ASM_MESON_TAC [ARITH_RULE `i < m ==> i < SUC m`], hyp, fact, hyp2;
          thus p divides int_of_real (f m) by ASM_MESON_TAC [ARITH_RULE `m < SUC m`], hyp, fact, hyp2;
        end;
        p divides int_of_real (sum (0,m) f) + int_of_real (f m) [sufficient2] by MATCH_MP_TAC INT_DIVIDES_ADD, sufficient3;
      qed by exec_tactic "let l0 =\n  ASSUME\n    (parse_term\n       \"!i. i < SUC m ==> integer (f i) /\\\\ p divides int_of_real (f i)\") in\nlet l1 = SPEC (parse_term \"m:num\") l0 in\nlet l2 = SIMP_RULE [ARITH_RULE (parse_term \"m < SUC m\")] l1 in\nlet l3 =\n  ASSUME\n    (parse_term \"(!i. i < m ==> integer (f i)) ==> integer (psum (0,m) f)\") in\nlet l4 = SPEC (parse_term \"i:num\") l0 in\nlet l5 = DISCH (parse_term \"i < SUC m\") (CONJUNCT1 (UNDISCH l4)) in\nlet l8 =\n  PROVE\n    ((parse_term\n        \"(!i.i < SUC m\\n                         ==> (integer (f i))) ==> (!i.i < m ==> (integer (f i)))\"),\n      (MESON_TAC [ARITH_RULE (parse_term \"i < m ==> i < SUC m\")])) in\nlet ll1 = MP l8 (GEN_ALL l5) in\nlet ll2 = MP l3 ll1 in\nlet ll3 = MATCH_MP Pm_eqn4_lhs.INT_OF_REAL_ADD (CONJ ll2 (CONJUNCT1 l2)) in\nONCE_REWRITE_TAC [ll3]", hyp, fact, hyp2, sufficient2;
    qed by SIMP_TAC [sum; ARITH_RULE `0 + (x:num) = x`], hyp, sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}))
)
let PLANET_MATH_beta = PROVE(
    `p > n ==>
     n > 0 ==>
     (! v.
       (1 <= v /\ v <= n) ==>
       (   (integer (poly (SOD (g n p )) (&v)))
        /\ ((&p) divides (int_of_real (poly (SOD (g n p )) (&v))))
       )
     )`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.INTEGER_PSUM",INTEGER_PSUM; "Pm_eqn4_lhs.INT_DIVIDES_PSUM",INT_DIVIDES_PSUM; "Pm_eqn4_lhs.INT_OF_REAL_MUL",INT_OF_REAL_MUL; "Pm_eqn4_lhs.IS_INT_FACT_DIV",IS_INT_FACT_DIV; "Pm_eqn4_lhs.MESSY_JESSE2",MESSY_JESSE2; "Pm_eqn4_lhs.N_IS_INT",N_IS_INT] ("@binding:100/e_is_transcendental.ml:2466:4:Pm_eqn4_lhs.PLANET_MATH_beta:0", {miz|parameter n p be num;
p > n
==> n > 0
==> (forall v.
         1 <= v /\ v <= n
         ==> integer (poly (SOD (g n p)) (&v)) /\
             &p divides int_of_real (poly (SOD (g n p)) (&v)))
proof
  now [first]
    let v be num;
    assume p > n [hyp];
    assume n > 0 [hyp2];
    assume 1 <= v [hyp3];
    assume v <= n [hyp4];
    thus integer (poly (SOD (g n p)) (&v))
    proof
      now [sufficient]
        let Bs be num->num->real;
        assume forall v.
            1 <= v
            ==> v <= n
            ==> (forall i. integer (Bs v i)) /\
                poly (SOD (g n p)) (&v) =
                &1 / &(FACT (p - 1)) *
                sum (0,LENGTH (g n p)) (\i. &(FACT i) * Bs v i) /\
                (forall i. i < p ==> Bs v i = &0) [hyp5];
        thus integer (poly (SOD (g n p)) (&v))
        proof
          forall i.
              i < LENGTH (g n p)
              ==> integer
                  ((\n. &1 / &(FACT (p - 1)) * (\i. &(FACT i) * Bs v i) n) i) [sufficient4]
          proof
            let i be num;
            assume i < LENGTH (g n p) [hyp6];
            integer (&1 / &(FACT (p - 1)) * &(FACT i) * Bs v i) [sufficient5]
            proof
              cases;
              suppose i < p [case_hyp];
              qed by ASM_SIMP_TAC
                [Pm_eqn4_lhs.N_IS_INT; REAL_ARITH `(x:real) * (&0) = &0`], hyp, hyp2, hyp3, hyp4, hyp5, hyp6, case_hyp;
              suppose ~(i < p) [case_hyp2];
                i >= p - 1 [fact] by MATCH_ACCEPT_TAC (UNDISCH (ARITH_RULE `(~((i:num) < p)) ==> i >= p-1`)), case_hyp2;
              qed by exec_tactic "let l2 = GSYM (ONCE_REWRITE_RULE [REAL_MUL_SYM] real_div) in\nASM_MESON_TAC\n  [REAL_INV_1OVER;\n  REAL_MUL_ASSOC;\n  Pm_eqn4_lhs.IS_INT_FACT_DIV;\n  l2;\n  INTEGER_MUL]", hyp, hyp2, hyp3, hyp4, hyp5, hyp6, case_hyp2, fact;
            end;
          qed by BETA_TAC, hyp, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient5;
          integer
          (sum (0,LENGTH (g n p))
          (\n. &1 / &(FACT (p - 1)) * (\i. &(FACT i) * Bs v i) n)) [sufficient3] by MATCH_MP_TAC Pm_eqn4_lhs.INTEGER_PSUM, sufficient4;
          integer
          (&1 / &(FACT (p - 1)) *
           sum (0,LENGTH (g n p)) (\i. &(FACT i) * Bs v i)) [sufficient2] by ONCE_REWRITE_TAC [GSYM SUM_CMUL], sufficient3;
        qed by ASM_SIMP_TAC [], hyp, hyp2, hyp3, hyp4, hyp5, sufficient2;
      end;
    qed by CHOOSE_TAC (UNDISCH (UNDISCH Pm_eqn4_lhs.MESSY_JESSE2)), hyp, hyp2, hyp3, hyp4, sufficient;
  end;
  now [second]
    let v be num;
    assume p > n [hyp7];
    assume n > 0 [hyp8];
    assume 1 <= v [hyp9];
    assume v <= n [hyp10];
    thus &p divides int_of_real (poly (SOD (g n p)) (&v))
    proof
      now [sufficient6]
        let Bs be num->num->real;
        assume forall v.
            1 <= v
            ==> v <= n
            ==> (forall i. integer (Bs v i)) /\
                poly (SOD (g n p)) (&v) =
                &1 / &(FACT (p - 1)) *
                sum (0,LENGTH (g n p)) (\i. &(FACT i) * Bs v i) /\
                (forall i. i < p ==> Bs v i = &0) [hyp11];
        thus &p divides int_of_real (poly (SOD (g n p)) (&v))
        proof
          now [first2]
            let i be num;
            assume i < LENGTH (g n p) [hyp12];
            thus integer ((\n. &1 / &(FACT (p - 1)) * (\i. &(FACT i) * Bs v i) n) i)
            proof
              integer (&1 / &(FACT (p - 1)) * &(FACT i) * Bs v i) [sufficient10]
              proof
                cases;
                suppose i < p [case_hyp3];
                qed by ASM_SIMP_TAC
                  [Pm_eqn4_lhs.N_IS_INT; REAL_ARITH `(x:real) * (&0) = &0`], hyp7, hyp8, hyp9, hyp10, hyp11, hyp12, case_hyp3;
                suppose ~(i < p) [case_hyp4];
                  i >= p - 1 [fact2] by MATCH_ACCEPT_TAC (UNDISCH (ARITH_RULE `(~((i:num) < p)) ==> i >= p-1`)), case_hyp4;
                qed by exec_tactic "let l2 = GSYM (ONCE_REWRITE_RULE [REAL_MUL_SYM] real_div) in\nASM_MESON_TAC\n  [REAL_INV_1OVER;\n  REAL_MUL_ASSOC;\n  Pm_eqn4_lhs.IS_INT_FACT_DIV;\n  l2;\n  INTEGER_MUL]", hyp7, hyp8, hyp9, hyp10, hyp11, hyp12, case_hyp4, fact2;
              end;
            qed by BETA_TAC, hyp7, hyp8, hyp9, hyp10, hyp11, hyp12, sufficient10;
          end;
          now [second2]
            let i be num;
            assume i < LENGTH (g n p) [hyp13];
            thus &p divides
            int_of_real ((\n. &1 / &(FACT (p - 1)) * (\i. &(FACT i) * Bs v i) n) i)
            proof
              exists x.
                  int_of_real (&1 / &(FACT (p - 1)) * &(FACT i) * Bs v i) = &p * x [sufficient12]
              proof
                cases;
                suppose i < p [case_hyp5];
                  exists x. int_of_real (&0) = &p * x [sufficient13]
                  proof
                    take (&0 :int);
                  qed by exec_tactic "let ll3 = ARITH_RULE (parse_term \"(int_of_num p) * &0 = &0\") in\nMESON_TAC [ll3; int_of_num_th; int_of_num]", hyp7, hyp8, hyp9, hyp10, hyp11, hyp13, case_hyp5;
                qed by ASM_SIMP_TAC
                  [Pm_eqn4_lhs.N_IS_INT; REAL_ARITH `(x:real) * (&0) = &0`], hyp7, hyp8, hyp9, hyp10, hyp11, hyp13, case_hyp5, sufficient13;
                suppose ~(i < p) [case_hyp6];
                  i >= p [fact3] by MATCH_ACCEPT_TAC (UNDISCH (ARITH_RULE `(~((i:num) < p)) ==> i >= p`)), case_hyp6;
                  take int_of_real (&(FACT i) / &(FACT p) * Bs v i);
                  now [sufficient21]
                    assume ~(&p = &0) [hyp14];
                    thus int_of_real (inv (&(FACT (p - 1))) * &(FACT i) * Bs v i) =
                    int_of_real
                    (&p * (&(FACT i) * inv (&p) * inv (&(FACT (p - 1)))) * Bs v i)
                    proof
                      int_of_real ((inv (&(FACT (p - 1))) * &(FACT i)) * Bs v i) =
                      int_of_real
                      ((&p * &(FACT i) * inv (&p) * inv (&(FACT (p - 1)))) * Bs v i) [sufficient22] by exec_tactic "let sc1 =\n  PROVE\n    ((parse_term \"(~((x:real) = &0)) ==> (x * y * inv x) = y\"),\n      (MESON_TAC\n         [REAL_MUL_RID;\n         REAL_MUL_ASSOC;\n         REAL_MUL_SYM;\n         REAL_MUL_LINV;\n         REAL_MUL_LID])) in\nlet sc2 =\n  PROVE\n    ((parse_term \"(~((x:real) = &0)) ==> (x * y * (inv x) * z) = y * z\"),\n      (MESON_TAC [sc1; REAL_MUL_ASSOC])) in\nASM_MESON_TAC [sc2; REAL_MUL_SYM]", hyp7, hyp8, hyp9, hyp10, hyp11, hyp13, case_hyp6, fact3, hyp14;
                    qed by ONCE_REWRITE_TAC [REAL_MUL_ASSOC], sufficient22;
                  end;
                  int_of_real (inv (&(FACT (p - 1))) * &(FACT i) * Bs v i) =
                  int_of_real
                  (&p * (&(FACT i) * inv (&p) * inv (&(FACT (p - 1)))) * Bs v i) [sufficient20] by exec_tactic "let lll8 = ARITH_RULE (parse_term \"p > n ==> n > 0 ==> ~(p = 0)\") in\nlet lll9 = ONCE_REWRITE_RULE [GSYM REAL_OF_NUM_EQ] lll8 in\nlet lll10 = UNDISCH (UNDISCH lll9) in ASSUME_TAC lll10", hyp7, hyp8, hyp9, hyp10, hyp11, hyp13, case_hyp6, fact3, sufficient21;
                  int_of_real (inv (&(FACT (p - 1))) * &(FACT i) * Bs v i) =
                  int_of_real (&p) *
                  int_of_real ((&(FACT i) * inv (&p) * inv (&(FACT (p - 1)))) * Bs v i) [sufficient19] by exec_tactic "let l7 =\n  UNDISCH\n    (SPECL [parse_term \"i:num\"; parse_term \"p:num\"]\n       Pm_eqn4_lhs.IS_INT_FACT_DIV) in\nlet l11 =\n  PROVE\n    ((parse_term \"p > 0 ==> FACT p = p * (FACT (p-1))\"),\n      (MESON_TAC [FACT; ARITH_RULE (parse_term \"p > 0 ==> SUC (p -1) = p \")])) in\nlet l12 =\n  UNDISCH\n    (UNDISCH (ARITH_RULE (parse_term \"(p:num) > n ==> n > 0 ==> p > 0\"))) in\nlet l13 = MP l11 l12 in\nlet t9 =\n  parse_term\n    \"1 <= (v:num) ==>\\n       v <= (n:num) ==>\\n       (!v. 1 <= v\\n              ==> v <= n\\n              ==> (!i. integer (Bs v i)) /\\\\\\n                  poly (SOD (g n p)) (&v) =\\n                  &1 / &(FACT (p - 1)) *\\n                  psum (0,LENGTH (g n p)) (\\\\i. &(FACT i) * Bs v i) /\\\\\\n                  (!i. i < p ==> Bs v i = &0)) ==>\\n        (integer (Bs v i))\" in\nlet lll0 = UNDISCH (UNDISCH (UNDISCH (PROVE (t9, (MESON_TAC []))))) in\nlet l8 = REWRITE_RULE [l13; real_div; REAL_INV_MUL] l7 in\nlet l9 = REWRITE_RULE [Pm_eqn4_lhs.N_IS_INT; GSYM REAL_OF_NUM_MUL] l8 in\nlet l10 = REWRITE_RULE [REAL_INV_MUL] l9 in\nlet l11 = MATCH_MP INTEGER_MUL (CONJ l10 lll0) in\nlet l12 =\n  MATCH_MP Pm_eqn4_lhs.INT_OF_REAL_MUL\n    (CONJ (SPEC (parse_term \"p:num\") Pm_eqn4_lhs.N_IS_INT) l11) in\nlet l15 = GSYM l12 in ONCE_REWRITE_TAC [l15]", hyp7, hyp8, hyp9, hyp10, hyp11, hyp13, case_hyp6, fact3, sufficient20;
                  int_of_real ((&1 * inv (&(FACT (p - 1)))) * &(FACT i) * Bs v i) =
                  int_of_real (&p) *
                  int_of_real ((&(FACT i) * inv (&p) * inv (&(FACT (p - 1)))) * Bs v i) [sufficient18] by ONCE_REWRITE_TAC [REAL_MUL_LID], sufficient19;
                  int_of_real ((&1 * inv (&(FACT (p - 1)))) * &(FACT i) * Bs v i) =
                  int_of_real (&p) *
                  int_of_real ((&(FACT i) * inv (&p * &(FACT (p - 1)))) * Bs v i) [sufficient17] by ONCE_REWRITE_TAC [REAL_INV_MUL], sufficient18;
                  int_of_real (&1 / &(FACT (p - 1)) * &(FACT i) * Bs v i) =
                  int_of_real (&p) *
                  int_of_real (&(FACT i) / (&p * &(FACT (p - 1))) * Bs v i) [sufficient16] by SIMP_TAC [real_div], hyp7, hyp8, hyp9, hyp10, hyp11, hyp13, case_hyp6, fact3, sufficient17;
                  int_of_real (&1 / &(FACT (p - 1)) * &(FACT i) * Bs v i) =
                  int_of_real (&p) *
                  int_of_real (&(FACT i) / &(p * FACT (p - 1)) * Bs v i) [sufficient15] by ONCE_REWRITE_TAC [Pm_eqn4_lhs.N_IS_INT; GSYM REAL_OF_NUM_MUL], sufficient16;
                  int_of_real (&1 / &(FACT (p - 1)) * &(FACT i) * Bs v i) =
                  int_of_real (&p) * int_of_real (&(FACT i) / &(FACT p) * Bs v i) [sufficient14] by exec_tactic "let l11 =\n  PROVE\n    ((parse_term \"p > 0 ==> FACT p = p * (FACT (p-1))\"),\n      (MESON_TAC [FACT; ARITH_RULE (parse_term \"p > 0 ==> SUC (p -1) = p \")])) in\nlet l12 =\n  UNDISCH\n    (UNDISCH (ARITH_RULE (parse_term \"(p:num) > n ==> n > 0 ==> p > 0\"))) in\nlet l13 = MP l11 l12 in ONCE_REWRITE_TAC [l13]", hyp7, hyp8, hyp9, hyp10, hyp11, hyp13, case_hyp6, fact3, sufficient15;
                qed by ONCE_REWRITE_TAC [int_of_num], sufficient14;
              end;
              exists x.
                  int_of_real
                  ((\n. &1 / &(FACT (p - 1)) * (\i. &(FACT i) * Bs v i) n) i) =
                  &p * x [sufficient11] by BETA_TAC, hyp7, hyp8, hyp9, hyp10, hyp11, hyp13, sufficient12;
            qed by ONCE_REWRITE_TAC [int_divides], sufficient11;
          end;
          forall i.
              i < LENGTH (g n p)
              ==> integer
                  ((\n. &1 / &(FACT (p - 1)) * (\i. &(FACT i) * Bs v i) n) i) /\
                  &p divides
                  int_of_real
                  ((\n. &1 / &(FACT (p - 1)) * (\i. &(FACT i) * Bs v i) n) i) [sufficient9] by REPEAT STRIP_TAC, hyp7, hyp8, hyp9, hyp10, hyp11, first2, second2;
          &p divides
          int_of_real
          (sum (0,LENGTH (g n p))
          (\n. &1 / &(FACT (p - 1)) * (\i. &(FACT i) * Bs v i) n)) [sufficient8] by MATCH_MP_TAC Pm_eqn4_lhs.INT_DIVIDES_PSUM, sufficient9;
          &p divides
          int_of_real
          (&1 / &(FACT (p - 1)) *
           sum (0,LENGTH (g n p)) (\i. &(FACT i) * Bs v i)) [sufficient7] by ONCE_REWRITE_TAC [GSYM SUM_CMUL], sufficient8;
        qed by ASM_SIMP_TAC [], hyp7, hyp8, hyp9, hyp10, hyp11, sufficient7;
      end;
    qed by CHOOSE_TAC (UNDISCH (UNDISCH Pm_eqn4_lhs.MESSY_JESSE2)), hyp7, hyp8, hyp9, hyp10, sufficient6;
  end;
qed by REPEAT STRIP_TAC, first, second;
|miz}))
)

let JUNE_LEMMA = (Miz3_inline.undisch_theorem ~facts:["Pm_eqn4_lhs.PLANET_MATH_alpha",PLANET_MATH_alpha; "Pm_eqn4_lhs.PLANET_MATH_beta",PLANET_MATH_beta] "@binding:100/e_is_transcendental.ml:2556:4:Pm_eqn4_lhs.JUNE_LEMMA:0" {miz|parameter n p v be num;
(prime:num->bool) (p:num)
==> (n:num) > 0
==> (p:num) > (n:num)
==> (v:num) <= (n:num)
==> (integer:real->bool)
    ((poly:(real)list->real->real)
     ((SOD:(real)list->(real)list)
     ((g:num->num->(real)list) (n:num) (p:num)))
    ((real_of_num:num->real)(v:num))) [1] by exec_tactic "ACCEPT_TAC (DISCH_ALL\n  (PROVE\n     ((parse_term\n         \"n > 0 ==> p > n ==> v <= n ==> integer (poly (SOD (g n p)) (&v))\"),\n       (let lem0 = CONJUNCT1 (UNDISCH_ALL Pm_eqn4_lhs.PLANET_MATH_alpha) in\n        let lem1 =\n          UNDISCH_ALL (SPEC_ALL (UNDISCH_ALL Pm_eqn4_lhs.PLANET_MATH_beta)) in\n        let lem2 = DISCH (parse_term \"1 <= v /\\\\ v <= n\") (CONJUNCT1 lem1) in\n        let lem3 = SPEC (parse_term \"SUC v\") (GEN (parse_term \"v:num\") lem2) in\n        let lem4 = SIMP_RULE [ARITH_RULE (parse_term \"1 <= SUC v\")] lem3 in\n        then_\n          (then_ (then_ STRIP_TAC STRIP_TAC)\n             (SPEC_TAC ((parse_term \"v:num\"), (parse_term \"v:num\"))))\n          (thenl_ INDUCT_TAC [SIMP_TAC [lem0]; ACCEPT_TAC lem4])))))";
|miz})
let DIVIDES_SUM_NOT_ZERO = PROVE(
    `!(x:int) (y:int) (z:int).
         (~(z divides x)) /\  (z divides y) ==> ~(x + y = &0)`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:2567:4:Pm_eqn4_lhs.DIVIDES_SUM_NOT_ZERO:0", {miz|forall x y z. ~(z divides x) /\ z divides y ==> ~(x + y = &0)
proof
  now [sufficient]
    let y z x be int;
    assume ~(z divides x) [hyp];
    assume z divides y [hyp2];
    assume x + y = &0 [hyp3];
    thus false
    proof
      z divides y ==> z divides --y [sufficient4] by INTEGER_TAC, hyp3;
      z divides --y [sufficient3] by MATCH_MP_TAC, sufficient4, hyp2;
      ~(z divides x) ==> false [sufficient2] by exec_tactic "let l0 = ASSUME (parse_term \"(x:int) + y = &0\") in\nlet l1 =\n  ONCE_REWRITE_RULE\n    [ARITH_RULE (parse_term \"((x:int) + y = &0) <=> (x = --y)\")] l0 in\nREWRITE_TAC [l1]", hyp2, hyp3, sufficient3;
    qed by MATCH_MP_TAC, sufficient2, hyp;
  end;
qed by REPEAT STRIP_TAC, sufficient;
|miz}))
)
let NUM_OF_INT_ABS = PROVE(
    `!(x:num) (y:int).num_of_int (abs y)  = x <=> abs y = &x`,
(* stupid... *)
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:2576:4:Pm_eqn4_lhs.NUM_OF_INT_ABS:0", {miz|forall x y. num_of_int (abs y) = x <=> abs y = &x
proof
  let x be num;
  let y be int;
  now [forward]
    assume num_of_int (abs y) = x [hyp];
    thus abs y = &x by exec_tactic "let j0 =\n  UNDISCH\n    (PROVE\n       ((parse_term \"(num_of_int (abs y) = x) ==> x = num_of_int (abs y)\"),\n         (MESON_TAC []))) in\nlet j1 = ARITH_RULE (parse_term \"&0 <= ((abs y):int)\") in\nlet j2 = MATCH_MP INT_OF_NUM_OF_INT j1 in SIMP_TAC [j0; j2]", hyp;
  end;
  abs y = &x ==> num_of_int (abs y) = x [backward] by ASM_SIMP_TAC [NUM_OF_INT_OF_NUM];
qed by EQ_TAC, forward, backward;
|miz}))
)
let INT_DIVIDES_IMP_ABS_NUM_DIVIDES = PROVE(
    `! (x:int) (y:num).
       (x divides (&y)) ==> ((num_of_int (abs x)) divides y)`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:2586:4:Pm_eqn4_lhs.INT_DIVIDES_IMP_ABS_NUM_DIVIDES:0", {miz|forall x y. x divides &y ==> num_of_int (abs x) divides y
proof
  now [sufficient2]
    let x' x be int;
    let y be num;
    assume &y = x * x' [hyp];
    thus (((?) :(int->bool)->bool)
     (\(x' :int).
      ((((=) :int->int->bool) ((int_of_num :num->int) (y :num)))
       (((int_mul :int->int->int)
         ((int_of_num :num->int)
          ((num_of_int :int->num) ((int_abs :int->int) (x :int)))))
        (x' :int)))))
    proof
      exists x''. x * x' = abs x * x'' [sufficient3]
      proof
        cases;
        suppose &0 <= x [case_hyp];
          exists x''. x * x' = x * x'' [sufficient4]
          proof
            take x';
          qed by REFL_TAC, hyp, case_hyp;
        qed by exec_tactic "let w3 = ARITH_RULE (parse_term \"((&0):int) <= x ==> abs x = x\") in\nONCE_REWRITE_TAC [UNDISCH w3]", hyp, case_hyp, sufficient4;
        suppose ~(&0 <= x) [case_hyp2];
          exists x''. x * x' = --x * x'' [sufficient5]
          proof
            take --x';
          qed by ARITH_TAC, hyp, case_hyp2;
        qed by exec_tactic "let w4 = ARITH_RULE (parse_term \"(~(((&0):int) <= x)) ==> abs x = -- x\") in\nONCE_REWRITE_TAC [UNDISCH w4]", hyp, case_hyp2, sufficient5;
      end;
    qed by exec_tactic "let w0 = ARITH_RULE (parse_term \"((&0):int) <= abs x\") in\nlet w1 =\n  Stdlib.fst (EQ_IMP_RULE (SPEC (parse_term \"abs (x:int)\") NUM_OF_INT)) in\nlet w2 = MP w1 w0 in ASM_REWRITE_TAC [w2]", hyp, sufficient3;
  end;
  (((!) :(int->bool)->bool)
   (\(x :int).
    (((!) :(num->bool)->bool)
     (\(y :num).
      ((((==>) :bool->bool->bool)
        (((?) :(int->bool)->bool)
         (\(x' :int).
          ((((=) :int->int->bool) ((int_of_num :num->int) (y :num)))
           (((int_mul :int->int->int) (x :int)) (x' :int))))))
       (((?) :(int->bool)->bool)
        (\(x' :int).
         ((((=) :int->int->bool) ((int_of_num :num->int) (y :num)))
          (((int_mul :int->int->int)
            ((int_of_num :num->int)
             ((num_of_int :int->num) ((int_abs :int->int) (x :int)))))
           (x' :int)))))))))) [sufficient] by REPEAT STRIP_TAC, sufficient2;
qed by REWRITE_TAC [int_divides; num_divides], sufficient;
|miz}))
)
let INT_PRIME_NUM_PRIME = PROVE(
    `!p. int_prime (&p) <=> prime p`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.INT_DIVIDES_IMP_ABS_NUM_DIVIDES",INT_DIVIDES_IMP_ABS_NUM_DIVIDES; "Pm_eqn4_lhs.NUM_OF_INT_ABS",NUM_OF_INT_ABS] ("@binding:100/e_is_transcendental.ml:2603:4:Pm_eqn4_lhs.INT_PRIME_NUM_PRIME:0", {miz|!(p:num).
    (int_prime:int->bool) ((int_of_num:num->int)(p:num)) =
    (prime:num->bool) (p:num) [1]
proof
  !(p:num).
      ((int_gt:int->int->bool)
       ((int_abs:int->int) ((int_of_num:num->int)(p:num)))
       ((int_of_num:num->int)1) /\
       (!(x:int).
            (int_divides:int->int->bool) (x:int)
            ((int_of_num:num->int)(p:num))
            ==> (int_abs:int->int) (x:int) = (int_of_num:num->int)1 \/
                (int_abs:int->int) (x:int) =
                (int_abs:int->int) ((int_of_num:num->int)(p:num)))) =
      (~((p:num) = 1) /\
       (!(x:num).
            (num_divides:num->num->bool) (x:num) (p:num)
            ==> (x:num) = 1 \/ (x:num) = (p:num))) [2] by MESON_TAC
  [divides;
  num_divides;
  INT_ABS;
  INT_POS;
  INT_OF_NUM_EQ;
  INT_LT_IMP_NE;
  INT_GT;
  ARITH_RULE (parse_term "2 <= p ==> abs((&p):int) > &1");
  Pm_eqn4_lhs.INT_DIVIDES_IMP_ABS_NUM_DIVIDES;
  Pm_eqn4_lhs.NUM_OF_INT_ABS;
  PRIME_GE_2;
  prime;
  int_prime];
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [int_prime; prime]),2;
|miz}))
)

let DIVIDES_INT_OF_REAL_ADD = PROVE(
         `!x y p.integer x /\
                 integer y /\
                 p divides (int_of_real x) /\
                 p divides (int_of_real y)
                 ==> p divides (int_of_real (x + y))`,
         (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.INT_OF_REAL_ADD",INT_OF_REAL_ADD] ("@binding:100/e_is_transcendental.ml:2613:4:Pm_eqn4_lhs.DIVIDES_INT_OF_REAL_ADD:0", {miz|!x y p. (integer x /\
integer y /\
p divides int_of_real x /\
p divides int_of_real y
==> p divides int_of_real (x + y)) by SIMP_TAC [Pm_eqn4_lhs.INT_OF_REAL_ADD; INT_DIVIDES_ADD];
|miz}))
)
let ITCHY_LEMMA = PROVE(
    `! f p n.
       (!v.1<= v /\ v <=  n ==>
        integer (f v) /\
        &p divides int_of_real (f v)) ==>
        (&p divides int_of_real (sum (1..n) f))`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.DIVIDES_INT_OF_REAL_ADD",DIVIDES_INT_OF_REAL_ADD; "Pm_eqn4_lhs.IS_INT_SUM",IS_INT_SUM; "Pm_eqn4_lhs.SHRIVER",SHRIVER] ("@binding:100/e_is_transcendental.ml:2621:4:Pm_eqn4_lhs.ITCHY_LEMMA:0", {miz|!f p n. ((forall v.
     1 <= v /\ v <= n ==> integer (f v) /\ &p divides int_of_real (f v))
==> &p divides int_of_real (sum (1..n) f))
proof
  let f be num->real;
  let p be num;
  (forall v.
       1 <= v /\ v <= 0 ==> integer (f v) /\ &p divides int_of_real (f v))
  ==> &p divides int_of_real (sum (1..0) f) [base] by exec_tactic "let l0 =\n  Stdlib.fst\n    (EQ_IMP_RULE (SPECL [parse_term \"1\"; parse_term \"0\"] (GSYM NUMSEG_EMPTY))) in\nlet l1 = INTEGER_RULE (parse_term \"&p divides ((&0))\") in\nlet l2 = SPEC (parse_term \"0\") (GEN_ALL int_of_num) in\nlet l3 = ONCE_REWRITE_RULE [l2] l1 in\nSIMP_TAC [ARITH_RULE (parse_term \"0 < 1\"); l0; SUM_CLAUSES; l3]";
  now [step]
    let n be num;
    assume (forall v.
         1 <= v /\ v <= n ==> integer (f v) /\ &p divides int_of_real (f v))
    ==> &p divides int_of_real (sum (1..n) f) [hyp];
    thus (forall v.
         1 <= v /\ v <= SUC n
         ==> integer (f v) /\ &p divides int_of_real (f v))
    ==> &p divides int_of_real (sum (1..SUC n) f)
    proof
      assume forall v.
          1 <= v /\ v <= SUC n
          ==> integer (f v) /\ &p divides int_of_real (f v) [hyp2];
      integer (sum (1..n) f) /\
      integer (f (SUC n)) /\
      &p divides int_of_real (sum (1..n) f) /\
      &p divides int_of_real (f (SUC n)) [sufficient2]
      proof
        thus integer (sum (1..n) f) by exec_tactic "let l4 =\n  SPECL [parse_term \"f:num->real\"; parse_term \"n:num\"; parse_term \"1\"]\n    Pm_eqn4_lhs.IS_INT_SUM in\nlet l5 =\n  PROVE\n    ((parse_term\n        \"(!v. 1 <= v /\\\\ v <= SUC n ==> integer (f v)) ==> (!i. 1 <= i /\\\\ i <= n ==> integer (f i))\"),\n      (MESON_TAC [ARITH_RULE (parse_term \"v <= n ==> v <= SUC n\")])) in\nlet l6 = IMP_TRANS l5 l4 in ASM_SIMP_TAC [l6]", hyp, hyp2;
        thus integer (f (SUC n)) /\
        &p divides int_of_real (sum (1..n) f) /\
        &p divides int_of_real (f (SUC n))
        proof
          thus integer (f (SUC n)) by exec_tactic "let l9 =\n  PROVE\n    ((parse_term\n        \"(!v. 1 <= v /\\\\ v <= SUC n ==> integer (f v)) ==> integer (f (SUC n))\"),\n      (MESON_TAC [ARITH_RULE (parse_term \"1 <= SUC n /\\\\ SUC n <= SUC n\")])) in\nASM_SIMP_TAC [l9]", hyp, hyp2;
          thus &p divides int_of_real (sum (1..n) f) /\
          &p divides int_of_real (f (SUC n))
          proof
            thus &p divides int_of_real (sum (1..n) f) by exec_tactic "let tm =\n  parse_term \"\\\\(v:num).integer (f v) /\\\\ (&p) divides int_of_real (f v)\" in\nlet l10 = BETA_RULE (SPEC tm Pm_eqn4_lhs.SHRIVER) in\nlet l11 = UNDISCH (SPEC (parse_term \"1\") (GEN (parse_term \"m:num\") l10)) in\nASM_SIMP_TAC [l11]", hyp, hyp2;
            thus &p divides int_of_real (f (SUC n)) by exec_tactic "let l7 =\n  PROVE\n    ((parse_term\n        \"(!v. 1 <= v /\\\\ v <= SUC n ==> (integer (f v)) /\\\\  (&p) divides int_of_real (f v)) ==> (&p) divides int_of_real (f (SUC n))\"),\n      (MESON_TAC [ARITH_RULE (parse_term \"1 <= (SUC n) /\\\\ SUC n <= SUC n\")])) in\nASM_SIMP_TAC [l7]", hyp, hyp2;
          end;
        end;
      end;
      &p divides int_of_real (sum (1..n) f + f (SUC n)) [sufficient] by MATCH_MP_TAC Pm_eqn4_lhs.DIVIDES_INT_OF_REAL_ADD, sufficient2;
    qed by SIMP_TAC [SUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC n`], hyp, hyp2, sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}))
)
let GOTTA_DO_DISHES_LEMMA = PROVE(
    `!(x:real) (y:real).
       (integer x) /\ (integer y) ==>
       (?(z:int).(~(z divides (int_of_real x)))
           /\ (z divides (int_of_real y)))
       ==> ~(x + y = &0)`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.DIVIDES_SUM_NOT_ZERO",DIVIDES_SUM_NOT_ZERO; "Pm_eqn4_lhs.INT_OF_REAL_NEG_INT_OF_NUM",INT_OF_REAL_NEG_INT_OF_NUM] ("@binding:100/e_is_transcendental.ml:2651:4:Pm_eqn4_lhs.GOTTA_DO_DISHES_LEMMA:0", {miz|!x y. (integer x /\ integer y
==> (exists z. ~(z divides int_of_real x) /\ z divides int_of_real y)
==> ~(x + y = &0))
proof
  now [branch]
    let n' n be num;
    let x y be real;
    assume x = &n [hyp];
    assume y = &n' [hyp2];
    thus (exists z. ~(z divides int_of_real x) /\ z divides int_of_real y)
    ==> ~(x + y = &0) by exec_tactic "let mk_lemma x y =\n  let lem0 =\n    SPECL [x; y; parse_term \"z:int\"] Pm_eqn4_lhs.DIVIDES_SUM_NOT_ZERO in\n  let lem1 = TAUT (parse_term \"(X /\\\\ Y ==> Z) <=> (X ==> Y ==> Z)\") in\n  UNDISCH (UNDISCH (ONCE_REWRITE_RULE [lem1] lem0)) in\nlet mk_tac x y =\n  then_\n    (then_\n       (then_\n          (ASM_REWRITE_TAC\n             [GSYM int_of_num; Pm_eqn4_lhs.INT_OF_REAL_NEG_INT_OF_NUM])\n          STRIP_TAC)\n       (REWRITE_TAC\n          [GSYM int_neg_th; GSYM int_eq; GSYM int_add_th; GSYM int_of_num_th]))\n    (ACCEPT_TAC (mk_lemma x y)) in\nmk_tac (parse_term \"(&n):int\") (parse_term \"(&n'):int\")", hyp, hyp2;
  end;
  now [branch2]
    let n' n be num;
    let x y be real;
    assume x = &n [hyp3];
    assume y = -- &n' [hyp4];
    thus (exists z. ~(z divides int_of_real x) /\ z divides int_of_real y)
    ==> ~(x + y = &0) by exec_tactic "let mk_lemma x y =\n  let lem0 =\n    SPECL [x; y; parse_term \"z:int\"] Pm_eqn4_lhs.DIVIDES_SUM_NOT_ZERO in\n  let lem1 = TAUT (parse_term \"(X /\\\\ Y ==> Z) <=> (X ==> Y ==> Z)\") in\n  UNDISCH (UNDISCH (ONCE_REWRITE_RULE [lem1] lem0)) in\nlet mk_tac x y =\n  then_\n    (then_\n       (then_\n          (ASM_REWRITE_TAC\n             [GSYM int_of_num; Pm_eqn4_lhs.INT_OF_REAL_NEG_INT_OF_NUM])\n          STRIP_TAC)\n       (REWRITE_TAC\n          [GSYM int_neg_th; GSYM int_eq; GSYM int_add_th; GSYM int_of_num_th]))\n    (ACCEPT_TAC (mk_lemma x y)) in\nmk_tac (parse_term \"(&n):int\") (parse_term \"--(&n'):int\")", hyp3, hyp4;
  end;
  now [branch3]
    let n' n be num;
    let x y be real;
    assume x = -- &n [hyp5];
    assume y = &n' [hyp6];
    thus (exists z. ~(z divides int_of_real x) /\ z divides int_of_real y)
    ==> ~(x + y = &0) by exec_tactic "let mk_lemma x y =\n  let lem0 =\n    SPECL [x; y; parse_term \"z:int\"] Pm_eqn4_lhs.DIVIDES_SUM_NOT_ZERO in\n  let lem1 = TAUT (parse_term \"(X /\\\\ Y ==> Z) <=> (X ==> Y ==> Z)\") in\n  UNDISCH (UNDISCH (ONCE_REWRITE_RULE [lem1] lem0)) in\nlet mk_tac x y =\n  then_\n    (then_\n       (then_\n          (ASM_REWRITE_TAC\n             [GSYM int_of_num; Pm_eqn4_lhs.INT_OF_REAL_NEG_INT_OF_NUM])\n          STRIP_TAC)\n       (REWRITE_TAC\n          [GSYM int_neg_th; GSYM int_eq; GSYM int_add_th; GSYM int_of_num_th]))\n    (ACCEPT_TAC (mk_lemma x y)) in\nmk_tac (parse_term \"--(&n):int\") (parse_term \"(&n'):int\")", hyp5, hyp6;
  end;
  now [branch4]
    let n' n be num;
    let x y be real;
    assume x = -- &n [hyp7];
    assume y = -- &n' [hyp8];
    thus (exists z. ~(z divides int_of_real x) /\ z divides int_of_real y)
    ==> ~(x + y = &0) by exec_tactic "let mk_lemma x y =\n  let lem0 =\n    SPECL [x; y; parse_term \"z:int\"] Pm_eqn4_lhs.DIVIDES_SUM_NOT_ZERO in\n  let lem1 = TAUT (parse_term \"(X /\\\\ Y ==> Z) <=> (X ==> Y ==> Z)\") in\n  UNDISCH (UNDISCH (ONCE_REWRITE_RULE [lem1] lem0)) in\nlet mk_tac x y =\n  then_\n    (then_\n       (then_\n          (ASM_REWRITE_TAC\n             [GSYM int_of_num; Pm_eqn4_lhs.INT_OF_REAL_NEG_INT_OF_NUM])\n          STRIP_TAC)\n       (REWRITE_TAC\n          [GSYM int_neg_th; GSYM int_eq; GSYM int_add_th; GSYM int_of_num_th]))\n    (ACCEPT_TAC (mk_lemma x y)) in\nmk_tac (parse_term \"--(&n):int\") (parse_term \"--(&n'):int\")", hyp7, hyp8;
  end;
  forall x y.
      (exists n. x = &n \/ x = -- &n) /\ (exists n. y = &n \/ y = -- &n)
      ==> (exists z.
               ~(z divides int_of_real x) /\ z divides int_of_real y)
      ==> ~(x + y = &0) [sufficient] by then_ (then_ STRIP_TAC STRIP_TAC) STRIP_TAC, branch, branch2, branch3, branch4;
qed by ONCE_REWRITE_TAC [is_int], sufficient;
|miz}))
)

let RAINY_DAY = PROVE(
    `! p x y.
       prime p ==>
       (&p) > x ==>
       integer x ==>
       x > (&0) ==>
       integer y ==>
       (((&p) divides (int_of_real (x * y)))
        <=> ((&p) divides int_of_real y))`,
    (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.INT_OF_REAL_MUL",INT_OF_REAL_MUL; "Pm_eqn4_lhs.INT_PRIME_NUM_PRIME",INT_PRIME_NUM_PRIME] ("@binding:100/e_is_transcendental.ml:2677:4:Pm_eqn4_lhs.RAINY_DAY:0", {miz|!p x y. (prime p
==> &p > x
==> integer x
==> x > &0
==> integer y
==> (&p divides int_of_real (x * y) <=> &p divides int_of_real y))
proof
  let p be num;
  let x y be real;
  assume prime p [hyp];
  assume &p > x [hyp2];
  assume integer x [hyp3];
  assume x > &0 [hyp4];
  assume integer y [hyp5];
  &p divides int_of_real x * int_of_real y ==> &p divides int_of_real y [forward]
  proof
    now [first]
      let n be num;
      assume x = &n [hyp6];
      thus &p divides int_of_real x * int_of_real y ==> &p divides int_of_real y
      proof
        &0 < &n
        ==> &n < &p
        ==> &p divides &n * int_of_real y
        ==> &p divides int_of_real y [sufficient9] by exec_tactic "let ss3 =\n  SPECL [parse_term \"int_of_num n\"; parse_term \"(&p):int\"]\n    INT_PRIME_COPRIME_LT in\nlet ss4 =\n  ONCE_REWRITE_RULE [ARITH_RULE (parse_term \"abs ((&x):int) = &x\")] ss3 in\nlet ss40 =\n  PROVE\n    ((parse_term\n        \"!(x:num) (y:num).  (int_of_num x) < (int_of_num y) <=> (real_of_num x) < (real_of_num y)\"),\n      (SIMP_TAC [INT_OF_NUM_LT; REAL_OF_NUM_LT])) in\nlet ss5 =\n  ONCE_REWRITE_RULE [ss40; INT_COPRIME_SYM; Pm_eqn4_lhs.INT_PRIME_NUM_PRIME]\n    ss4 in\nlet ss6 =\n  SPECL\n    [parse_term \"(&p):int\";\n    parse_term \"(&n):int\";\n    parse_term \"int_of_real y\"] INT_COPRIME_DIVPROD in\nlet ss7 =\n  ONCE_REWRITE_RULE [TAUT (parse_term \"(X /\\\\ Y ==> Z) <=> (Y ==> X ==> Z)\")]\n    ss6 in\nlet ss8 = IMP_TRANS ss5 ss7 in\nlet ss9 =\n  ONCE_REWRITE_RULE\n    [TAUT\n       (parse_term\n          \"(A /\\\\ B /\\\\ C ==> D ==> E) <=> (A ==> B ==> C ==> D ==> E)\")] ss8 in\nlet ss10 = UNDISCH ss9 in ACCEPT_TAC ss10", hyp, hyp5, hyp6;
        &n > &0
        ==> &p > &n
        ==> &p divides &n * int_of_real y
        ==> &p divides int_of_real y [sufficient8] by ONCE_REWRITE_TAC [REAL_ARITH `(y:real) > z <=> z < y`], sufficient9;
        x > &0
        ==> &p > x
        ==> &p divides &n * int_of_real y
        ==> &p divides int_of_real y [sufficient7] by ASM_REWRITE_TAC [], hyp, hyp5, hyp6, sufficient8;
        &p > x ==> &p divides &n * int_of_real y ==> &p divides int_of_real y [sufficient6] by MATCH_MP_TAC, sufficient7, hyp4;
        &p divides &n * int_of_real y ==> &p divides int_of_real y [sufficient5] by MATCH_MP_TAC, sufficient6, hyp2;
        &p divides int_of_real (&n) * int_of_real y
        ==> &p divides int_of_real y [sufficient4] by ONCE_REWRITE_TAC [GSYM int_of_num], sufficient5;
      qed by ASM_REWRITE_TAC [], hyp, hyp2, hyp4, hyp5, hyp6, sufficient4;
    end;
    now [second]
      let n be num;
      assume x = -- &n [hyp7];
      thus &p divides int_of_real x * int_of_real y ==> &p divides int_of_real y by ASM_ARITH_TAC, hyp4, hyp7;
    end;
    (exists n. x = &n \/ x = -- &n)
    ==> &p divides int_of_real x * int_of_real y
    ==> &p divides int_of_real y [sufficient3] by STRIP_TAC, hyp, hyp2, hyp4, hyp5, first, second;
    integer x
    ==> &p divides int_of_real x * int_of_real y
    ==> &p divides int_of_real y [sufficient2] by ONCE_REWRITE_TAC [is_int], sufficient3;
  qed by MATCH_MP_TAC, sufficient2, hyp3;
  &p divides int_of_real y ==> &p divides int_of_real x * int_of_real y [backward] by SIMP_TAC [INT_DIVIDES_LMUL];
  &p divides int_of_real x * int_of_real y <=> &p divides int_of_real y [sufficient] by EQ_TAC, forward, backward;
qed by ASM_SIMP_TAC [Pm_eqn4_lhs.INT_OF_REAL_MUL], hyp, hyp2, hyp3, hyp4, hyp5, sufficient;
|miz}))
)
let PLANET_MATH_gamma = PROVE(
    `n > 0 ==>
     p > n ==>
     prime p ==>
     &p > (EL 0 c) ==>
     (EL 0 c) > (&0) ==>
     n = PRE (LENGTH (c)) ==>
     (ALL integer c) ==>
     ( (integer (LHS c (g n p))) /\ ~((LHS c (g n p)) = &0))`,
     (Miz3_inline.tactic ~facts:["Pm_eqn4_lhs.ALL_IMP_EL",ALL_IMP_EL; "Pm_eqn4_lhs.GOTTA_DO_DISHES_LEMMA",GOTTA_DO_DISHES_LEMMA; "Pm_eqn4_lhs.INT_OF_REAL_MUL",INT_OF_REAL_MUL; "Pm_eqn4_lhs.IS_INT_SUM",IS_INT_SUM; "Pm_eqn4_lhs.ITCHY_LEMMA",ITCHY_LEMMA; "Pm_eqn4_lhs.JUNE_LEMMA",JUNE_LEMMA; "Pm_eqn4_lhs.PLANET_MATH_alpha",PLANET_MATH_alpha; "Pm_eqn4_lhs.PLANET_MATH_beta",PLANET_MATH_beta; "Pm_eqn4_lhs.RAINY_DAY",RAINY_DAY] ("@binding:100/e_is_transcendental.ml:2713:4:Pm_eqn4_lhs.PLANET_MATH_gamma:0", {miz|parameter c be (real)list;
parameter n p be num;
n > 0
==> p > n
==> prime p
==> &p > EL 0 c
==> EL 0 c > &0
==> n = PRE (LENGTH c)
==> ALL integer c
==> integer (LHS c (g n p)) /\ ~(LHS c (g n p) = &0)
proof
  now [first]
    assume n > 0 [hyp];
    assume p > n [hyp2];
    assume prime p [hyp3];
    assume &p > EL 0 c [hyp4];
    assume EL 0 c > &0 [hyp5];
    assume n = PRE (LENGTH c) [hyp6];
    assume ALL integer c [hyp7];
    thus integer (LHS c (g n p))
    proof
      integer
      (sum (0..PRE (LENGTH c)) (\i. EL i c * poly (SOD (g n p)) (&i))) [sufficient] by exec_tactic "let lemma01 =\n  SPECL\n    [parse_term \"\\\\i. EL i c * poly (SOD (g n p)) (&i)\";\n    parse_term \"n:num\";\n    parse_term \"k:num\"] Pm_eqn4_lhs.IS_INT_SUM in\nlet lemma02 = BETA_RULE lemma01 in\nlet lemma021 = UNDISCH Pm_eqn4_lhs.JUNE_LEMMA in\nlet lemma022 =\n  UNDISCH_ALL (ARITH_RULE (parse_term \"n > 0 ==> p > n ==> p > 1\")) in\nlet lemma023 = DISCH_ALL (SIMP_RULE [lemma022] lemma021) in\nlet lemma04 = UNDISCH (UNDISCH lemma023) in\nlet lemma08 =\n  ISPECL\n    [parse_term \"c:(real)list\"; parse_term \"v:num\"; parse_term \"integer\"]\n    Pm_eqn4_lhs.ALL_IMP_EL in\nlet lemma09 = ADD_ASSUM (parse_term \"n > 0\") (UNDISCH lemma08) in\nlet lemma10 =\n  ADD_ASSUM (parse_term \"n = PRE (LENGTH (c:(real)list))\") lemma09 in\nlet lemma11 =\n  ARITH_RULE\n    (parse_term\n       \"n > 0 ==> (n = PRE (LENGTH (c:(real)list))) ==> ((v < LENGTH c) <=> (v <= n))\") in\nlet lemma12 = UNDISCH (UNDISCH lemma11) in\nlet lemma13 = ONCE_REWRITE_RULE [lemma12] lemma10 in\nlet lemma15 = CONJ (UNDISCH (UNDISCH lemma04)) (UNDISCH lemma13) in\nlet lemma16 = MATCH_MP INTEGER_MUL (ONCE_REWRITE_RULE [CONJ_SYM] lemma15) in\nlet lemma17 = DISCH (parse_term \"v <= (n:num)\") lemma16 in\nlet lemma18 = ADD_ASSUM_DISCH (parse_term \"k <= (v:num)\") lemma17 in\nlet lemma19 =\n  ONCE_REWRITE_RULE\n    [TAUT (parse_term \"(X ==> Y ==> Z) <=> ((X /\\\\ Y) ==> Z)\")] lemma18 in\nlet lemma20 = GEN (parse_term \"v:num\") lemma19 in\nlet lemma21 = GEN (parse_term \"k:num\") (MATCH_MP lemma02 lemma20) in\nlet lemma29 = SPEC (parse_term \"0\") lemma21 in\nlet lemma30 = GSYM (ASSUME (parse_term \"n = PRE (LENGTH (c:(real)list))\")) in\nSIMP_TAC [lemma30; lemma29]", hyp, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7;
    qed by ONCE_REWRITE_TAC [Pm_eqn4.LHS], sufficient;
  end;
  now [second]
    assume n > 0 [hyp8];
    assume p > n [hyp9];
    assume prime p [hyp10];
    assume &p > EL 0 c [hyp11];
    assume EL 0 c > &0 [hyp12];
    assume n = PRE (LENGTH c) [hyp13];
    assume ALL integer c [hyp14];
    assume LHS c (g n p) = &0 [hyp15];
    thus false
    proof
      (integer (EL 0 c * poly (SOD (g n p)) (&0)) /\
       integer (sum (1..n) (\i. EL i c * poly (SOD (g n p)) (&i)))) /\
      (exists z.
           ~(z divides int_of_real (EL 0 c * poly (SOD (g n p)) (&0))) /\
           z divides
           int_of_real (sum (1..n) (\i. EL i c * poly (SOD (g n p)) (&i)))) [sufficient6]
      proof
        thus integer (EL 0 c * poly (SOD (g n p)) (&0)) /\
        integer (sum (1..n) (\i. EL i c * poly (SOD (g n p)) (&i)))
        proof
          thus integer (EL 0 c * poly (SOD (g n p)) (&0))
          proof
            integer (EL 0 c) /\ integer (poly (SOD (g n p)) (&0)) [sufficient8] by exec_tactic "let lemmaa00 = UNDISCH Pm_eqn4_lhs.PLANET_MATH_alpha in\nlet lemmaa03 =\n  ARITH_RULE\n    (parse_term\n       \"n >0 ==> ((n = PRE (LENGTH (c:(real)list))) ==> 0 < (LENGTH c))\") in\nlet lemmaa04 =\n  ISPECL [parse_term \"c:(real)list\"; parse_term \"0\"; parse_term \"integer\"]\n    Pm_eqn4_lhs.ALL_IMP_EL in\nlet lemmaa05 = MP (UNDISCH lemmaa04) (UNDISCH (UNDISCH lemmaa03)) in\nASM_SIMP_TAC [lemmaa00; lemmaa05]", hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14;
          qed by MATCH_MP_TAC INTEGER_MUL, sufficient8;
          thus integer (sum (1..n) (\i. EL i c * poly (SOD (g n p)) (&i))) by exec_tactic "let lemma01 =\n  SPECL\n    [parse_term \"\\\\i. EL i c * poly (SOD (g n p)) (&i)\";\n    parse_term \"n:num\";\n    parse_term \"k:num\"] Pm_eqn4_lhs.IS_INT_SUM in\nlet lemma02 = BETA_RULE lemma01 in\nlet lemma021 = UNDISCH Pm_eqn4_lhs.JUNE_LEMMA in\nlet lemma022 =\n  UNDISCH_ALL (ARITH_RULE (parse_term \"n > 0 ==> p > n ==> p > 1\")) in\nlet lemma023 = DISCH_ALL (SIMP_RULE [lemma022] lemma021) in\nlet lemma04 = UNDISCH (UNDISCH lemma023) in\nlet lemma08 =\n  ISPECL\n    [parse_term \"c:(real)list\"; parse_term \"v:num\"; parse_term \"integer\"]\n    Pm_eqn4_lhs.ALL_IMP_EL in\nlet lemma09 = ADD_ASSUM (parse_term \"n > 0\") (UNDISCH lemma08) in\nlet lemma10 =\n  ADD_ASSUM (parse_term \"n = PRE (LENGTH (c:(real)list))\") lemma09 in\nlet lemma11 =\n  ARITH_RULE\n    (parse_term\n       \"n > 0 ==> (n = PRE (LENGTH (c:(real)list))) ==> ((v < LENGTH c) <=> (v <= n))\") in\nlet lemma12 = UNDISCH (UNDISCH lemma11) in\nlet lemma13 = ONCE_REWRITE_RULE [lemma12] lemma10 in\nlet lemma15 = CONJ (UNDISCH (UNDISCH lemma04)) (UNDISCH lemma13) in\nlet lemma16 = MATCH_MP INTEGER_MUL (ONCE_REWRITE_RULE [CONJ_SYM] lemma15) in\nlet lemma17 = DISCH (parse_term \"v <= (n:num)\") lemma16 in\nlet lemma18 = ADD_ASSUM_DISCH (parse_term \"k <= (v:num)\") lemma17 in\nlet lemma19 =\n  ONCE_REWRITE_RULE\n    [TAUT (parse_term \"(X ==> Y ==> Z) <=> ((X /\\\\ Y) ==> Z)\")] lemma18 in\nlet lemma20 = GEN (parse_term \"v:num\") lemma19 in\nlet lemma21 = GEN (parse_term \"k:num\") (MATCH_MP lemma02 lemma20) in\nACCEPT_TAC (SPEC (parse_term \"1\") lemma21)", hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14;
        end;
        thus exists z.
            ~(z divides int_of_real (EL 0 c * poly (SOD (g n p)) (&0))) /\
            z divides
            int_of_real (sum (1..n) (\i. EL i c * poly (SOD (g n p)) (&i)))
        proof
          take (&p :int);
          thus ~(&p divides int_of_real (EL 0 c * poly (SOD (g n p)) (&0)))
          proof
            ~(&p divides int_of_real (poly (SOD (g n p)) (&0))) [sufficient7] by exec_tactic "let c40 =\n  CONJUNCT2 (UNDISCH (UNDISCH (UNDISCH Pm_eqn4_lhs.PLANET_MATH_alpha))) in\nASM_SIMP_TAC [c40]", hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14;
          qed by exec_tactic "let lemmaa04 =\n  ISPECL [parse_term \"c:(real)list\"; parse_term \"0\"; parse_term \"integer\"]\n    Pm_eqn4_lhs.ALL_IMP_EL in\nlet c1 =\n  ARITH_RULE\n    (parse_term\n       \"n > 0 ==> n = PRE (LENGTH (c:(real)list)) ==> 0 < (LENGTH (c:(real)list))\") in\nlet c2 = UNDISCH (UNDISCH c1) in\nlet c3 = MP (UNDISCH lemmaa04) c2 in\nlet c4 =\n  CONJUNCT1 (UNDISCH (UNDISCH (UNDISCH Pm_eqn4_lhs.PLANET_MATH_alpha))) in\nlet c5 =\n  SPECL\n    [parse_term \"p:num\";\n    parse_term \"(EL 0 c):real\";\n    parse_term \"poly (SOD (g n p)) (&0)\"] Pm_eqn4_lhs.RAINY_DAY in\nlet c7 = UNDISCH (UNDISCH c5) in\nlet c8 = SIMP_RULE [c3] c7 in\nlet c9 = UNDISCH c8 in let c10 = SIMP_RULE [c4] c9 in ONCE_REWRITE_TAC [c10]", hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, sufficient7;
          thus &p divides
          int_of_real (sum (1..n) (\i. EL i c * poly (SOD (g n p)) (&i))) by exec_tactic "let lemma021 = UNDISCH Pm_eqn4_lhs.JUNE_LEMMA in\nlet lemma022 =\n  UNDISCH_ALL (ARITH_RULE (parse_term \"n > 0 ==> p > n ==> p > 1\")) in\nlet lemma023 = DISCH_ALL (SIMP_RULE [lemma022] lemma021) in\nlet lemma04 = UNDISCH (UNDISCH lemma023) in\nlet lemma08 =\n  ISPECL\n    [parse_term \"c:(real)list\"; parse_term \"v:num\"; parse_term \"integer\"]\n    Pm_eqn4_lhs.ALL_IMP_EL in\nlet lemma09 = ADD_ASSUM (parse_term \"n > 0\") (UNDISCH lemma08) in\nlet lemma10 =\n  ADD_ASSUM (parse_term \"n = PRE (LENGTH (c:(real)list))\") lemma09 in\nlet lemma11 =\n  ARITH_RULE\n    (parse_term\n       \"n > 0 ==> (n = PRE (LENGTH (c:(real)list))) ==> ((v < LENGTH c) <=> (v <= n))\") in\nlet lemma12 = UNDISCH (UNDISCH lemma11) in\nlet lemma13 = ONCE_REWRITE_RULE [lemma12] lemma10 in\nlet lemma15 = CONJ (UNDISCH (UNDISCH lemma04)) (UNDISCH lemma13) in\nlet lemma16 = MATCH_MP INTEGER_MUL (ONCE_REWRITE_RULE [CONJ_SYM] lemma15) in\nlet lemma17 = DISCH (parse_term \"v <= (n:num)\") lemma16 in\nlet lemma18 = ADD_ASSUM_DISCH (parse_term \"k <= (v:num)\") lemma17 in\nlet lemma19 =\n  ONCE_REWRITE_RULE\n    [TAUT (parse_term \"(X ==> Y ==> Z) <=> ((X /\\\\ Y) ==> Z)\")] lemma18 in\nlet lemma20 = GEN (parse_term \"v:num\") lemma19 in\nlet d0 = UNDISCH Pm_eqn4_lhs.PLANET_MATH_beta in\nlet d1 = BRW (parse_term \"(X ==> Y ==> Z) <=> (Y ==> X ==> Z)\") d0 in\nlet d2 =\n  SIMP_RULE\n    [UNDISCH (ARITH_RULE (parse_term \"p > (n:num) ==> n > 0 ==> p > 1\"))] d1 in\nlet d3 = UNDISCH d2 in\nlet d8 = CONJUNCT2 (UNDISCH (SPEC_ALL d3)) in\nlet d9 =\n  SPECL\n    [parse_term \"(&p):int\";\n    parse_term \"int_of_real (EL v c)\";\n    parse_term \"int_of_real (poly (SOD (g n p)) (&v))\"] INT_DIVIDES_LMUL in\nlet d10 = ADD_ASSUM (parse_term \"ALL integer c\") d9 in\nlet d11 = ADD_ASSUM (parse_term \"n = PRE (LENGTH (c:(real)list))\") d10 in\nlet d12 = ADD_ASSUM (parse_term \"1 <= v /\\\\ v <= n\") d11 in\nlet d13 = CONJUNCT1 (UNDISCH (SPEC_ALL d3)) in\nlet d14 =\n  DISCH (parse_term \"1 <= v\") (ADD_ASSUM (parse_term \"1 <= v\") lemma13) in\nlet d15 = BRW (parse_term \"(X ==> Y ==> Z) <=> (X /\\\\ Y ==> Z)\") d14 in\nlet d16 = UNDISCH d15 in\nlet d17 = CONJ d16 d13 in\nlet d18 = GSYM (MATCH_MP Pm_eqn4_lhs.INT_OF_REAL_MUL d17) in\nlet d19 = ONCE_REWRITE_RULE [d18] d12 in\nlet d20 = MP d19 d8 in\nlet d21 =\n  UNDISCH\n    (SPECL [parse_term \"1\"; parse_term \"v:num\"]\n       (GEN (parse_term \"k:num\") lemma20)) in\nlet d22 = CONJ d21 d20 in\nlet d23 = DISCH (parse_term \"1 <=v /\\\\ v <= n\") d22 in\nlet d24 = GEN (parse_term \"v:num\") d23 in\nlet d25 = MATCH_MP Pm_eqn4_lhs.ITCHY_LEMMA d24 in ACCEPT_TAC d25", hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14;
        end;
      end;
      ~(EL 0 c * poly (SOD (g n p)) (&0) +
        sum (1..n) (\i. EL i c * poly (SOD (g n p)) (&i)) =
        &0) [sufficient5] by exec_tactic "let lemma0000 =\n  BRW (parse_term \"(X ==> Y ==> Z) <=> ((X /\\\\ Y) ==> Z)\")\n    Pm_eqn4_lhs.GOTTA_DO_DISHES_LEMMA in\nMATCH_MP_TAC lemma0000", hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, sufficient6;
      ~(EL 0 c * poly (SOD (g n p)) (&0) +
        sum (1..PRE (LENGTH c)) (\i. EL i c * poly (SOD (g n p)) (&i)) =
        &0) [sufficient4] by exec_tactic "let lemma30 = GSYM (ASSUME (parse_term \"n = PRE (LENGTH (c:(real)list))\")) in\nONCE_REWRITE_TAC [lemma30]", hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, sufficient5;
      ~(sum (0..PRE (LENGTH c)) (\i. EL i c * poly (SOD (g n p)) (&i)) = &0) [sufficient3] by exec_tactic "let lemma300 =\n  SPECL\n    [parse_term \"f:(num -> real)\";\n    parse_term \"0\";\n    parse_term \"PRE (LENGTH (c:(real)list))\"] SUM_CLAUSES_LEFT in\nlet lemma31 =\n  ADD_ASSUM (parse_term \"n > 0\")\n    (ADD_ASSUM (parse_term \"n = PRE (LENGTH (c:(real)list))\") lemma300) in\nlet lemma32 =\n  MP lemma31 (ARITH_RULE (parse_term \"0 <= PRE (LENGTH (c:(real)list))\")) in\nSIMP_TAC [lemma32; ARITH_RULE (parse_term \"0 + 1 = 1\")]", hyp8, hyp9, hyp10, hyp11, hyp12, hyp13, hyp14, sufficient4;
      LHS c (g n p) = &0 ==> false [sufficient2] by REWRITE_TAC [Pm_eqn4.LHS], sufficient3;
    qed by MATCH_MP_TAC, sufficient2, hyp15;
  end;
qed by REPEAT STRIP_TAC, first, second;
|miz}))
)
end;;



module Finale = struct

let IS_INT_NZ_ABS_GE_1 = PROVE (
    `!x. ((integer x) /\ ~(x = &0)) ==> ~(abs x < &1)`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:2808:4:Finale.IS_INT_NZ_ABS_GE_1:0", {miz|forall x. integer x /\ ~(x = &0) ==> ~(abs x < &1)
proof
  forall x.
      (exists n. x = &n \/ x = -- &n) ==> ~(x = &0) ==> ~(abs x < &1) [sufficient2]
  proof
    let x be real;
    now [first]
      let n be num;
      assume x = &n [hyp];
      thus ~(x = &0) ==> ~(abs x < &1)
      proof
        ~(&n = &0) ==> ~(&n < &1) [sufficient4] by (ONCE_REWRITE_TAC [REAL_OF_NUM_LT; REAL_OF_NUM_EQ] THEN ARITH_TAC), hyp;
        ~(&n = &0) ==> ~(abs (&n) < &1) [sufficient3] by SIMP_TAC [REAL_ABS_NUM], hyp, sufficient4;
      qed by ASM_REWRITE_TAC [], hyp, sufficient3;
    end;
    now [second]
      let n be num;
      assume x = -- &n [hyp2];
      thus ~(x = &0) ==> ~(abs x < &1)
      proof
        ~(n = 0) ==> ~(&n < &1) [sufficient9] by (ONCE_REWRITE_TAC [REAL_OF_NUM_LT] THEN ARITH_TAC), hyp2;
        ~(n = 0) ==> ~((if &n <= &0 then -- &n else -- -- &n) < &1) [sufficient8] by exec_tactic "let lemmy0 = REAL_ARITH (parse_term \"(x:real) < y <=> ~(y <= x)\") in\nlet lemmy1 = ONCE_REWRITE_RULE [lemmy0] REAL_NZ_IMP_LT in\nSIMP_TAC [lemmy1; REAL_NEG_NEG]", hyp2, sufficient9;
        ~(&n = &0) ==> ~((if &n <= &0 then -- &n else -- -- &n) < &1) [sufficient7] by ONCE_REWRITE_TAC [REAL_OF_NUM_EQ], sufficient8;
        ~(-- &n = &0) ==> ~((if &0 <= -- &n then -- &n else -- -- &n) < &1) [sufficient6] by exec_tactic "let lemmy2 = REAL_ARITH (parse_term \"(real_neg x) = &0 <=> x = &0\") in\nlet lemmy3 = REAL_ARITH (parse_term \"&0 <= (real_neg x) <=> x <= &0\") in\nONCE_REWRITE_TAC [lemmy2; lemmy3]", hyp2, sufficient7;
        ~(-- &n = &0) ==> ~(abs (-- &n) < &1) [sufficient5] by ONCE_REWRITE_TAC [real_abs], sufficient6;
      qed by ASM_REWRITE_TAC [], hyp2, sufficient5;
    end;
  qed by STRIP_TAC, first, second;
  forall x.
      (exists n. x = &n \/ x = -- &n) /\ ~(x = &0) ==> ~(abs x < &1) [sufficient] by ONCE_REWRITE_TAC [TAUT `(X /\ Y ==> Z) <=> (X ==> Y ==> Z)`], sufficient2;
qed by ONCE_REWRITE_TAC [is_int], sufficient;
|miz}))
)
let PBR_LEMMA = PROVE(
    `!n1 n2 n3 p. p > MAX n1 (MAX n2 n3) ==> (p > n1 /\ p > n2 /\ p > n3)`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:2827:4:Finale.PBR_LEMMA:0", {miz|forall n1 n2 n3 p.
    p > MAX n1 (MAX n2 n3) ==> p > n1 /\ p > n2 /\ p > n3 by (REWRITE_TAC [MAX] THEN ARITH_TAC);
|miz}))

)
let BIGGER_PRIME_EXISTS = PROVE(
  `!(n:num). ?p. prime p /\ p > n`,
   (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:2832:4:Finale.BIGGER_PRIME_EXISTS:0", {miz|forall n. exists p. prime p /\ p > n by exec_tactic "let lem0 = PROVE ((parse_term \"{x | prime x} = prime\"), (SET_TAC [])) in\nlet lem1 = ARITH_RULE (parse_term \"p > n <=> ~(p <= (n:num))\") in\nMESON_TAC [PRIMES_INFINITE; lem0; lem1; IN_ELIM_THM; num_FINITE; INFINITE]";
|miz}))
)
let BUD_LEMMA = PROVE(
    `!(f:num->bool) (n1:num) (n2:num).((?(N:num) . !(p:num).p > N ==> f p)
      ==> (? (p0:num).prime p0 /\ p0 > n1 /\ p0 > n2 /\ f p0))`,
    (Miz3_inline.tactic ~facts:["Finale.BIGGER_PRIME_EXISTS",BIGGER_PRIME_EXISTS; "Finale.PBR_LEMMA",PBR_LEMMA] ("@binding:100/e_is_transcendental.ml:2838:4:Finale.BUD_LEMMA:0", {miz|forall f n1 n2.
    (exists N. forall p. p > N ==> f p)
    ==> (exists p0. prime p0 /\ p0 > n1 /\ p0 > n2 /\ f p0)
proof
  now [sufficient]
    let N n1 n2 be num;
    let f be num->bool;
    assume forall p. p > N ==> f p [hyp];
    thus exists p0. prime p0 /\ p0 > n1 /\ p0 > n2 /\ f p0
    proof
      now [sufficient2]
        let p be num;
        assume prime p /\ p > MAX N (MAX n1 n2) [hyp2];
        thus exists p0. prime p0 /\ p0 > n1 /\ p0 > n2 /\ f p0
        proof
          take p;
          prime p
          ==> p > MAX N (MAX n1 n2)
          ==> prime p /\ p > n1 /\ p > n2 /\ f p [sufficient4]
          proof
            assume prime p [hyp3];
            assume p > MAX N (MAX n1 n2) [hyp4];
          qed by exec_tactic "let amigo3 =\n  SPECL\n    [parse_term \"N:num\";\n    parse_term \"n1:num\";\n    parse_term \"n2:num\";\n    parse_term \"p:num\"] Finale.PBR_LEMMA in\nlet amigo4 = UNDISCH amigo3 in ASM_SIMP_TAC [amigo4]", hyp, hyp3, hyp4;
          prime p /\ p > MAX N (MAX n1 n2) ==> prime p /\ p > n1 /\ p > n2 /\ f p [sufficient3] by ONCE_REWRITE_TAC [TAUT `(X /\ Y ==> Z) <=> (X ==> Y ==> Z)`], sufficient4;
        qed by MATCH_MP_TAC, sufficient3, hyp2;
      end;
    qed by CHOOSE_TAC (SPEC `MAX N (MAX n1 n2)` Finale.BIGGER_PRIME_EXISTS), hyp, sufficient2;
  end;
qed by REPEAT STRIP_TAC, sufficient;
|miz}))
)

let ALL_IMP_EL = PROVE(
    `! (l:(a)list) i P. (ALL P l) ==> (i < LENGTH l) ==> P (EL i l)`,
    (Miz3_inline.tactic ("@binding:100/e_is_transcendental.ml:2852:4:Finale.ALL_IMP_EL:0", {miz|!(l:(a)list) i P. (ALL P l ==> i < LENGTH l ==> P (EL i l)) by SIMP_TAC [GSYM ALL_EL];
|miz}))
)

let HAMMS_LEMMA = PROVE(
     `~(?c. ALL integer c /\
            LENGTH c > 1 /\
            EL 0 c > &0 /\
            (!f. LHS c f = RHS c f))`,
     (Miz3_inline.tactic ~facts:["Finale.ALL_IMP_EL",ALL_IMP_EL; "Finale.BUD_LEMMA",BUD_LEMMA; "Finale.IS_INT_NZ_ABS_GE_1",IS_INT_NZ_ABS_GE_1] ("@binding:100/e_is_transcendental.ml:2857:4:Finale.HAMMS_LEMMA:0", {miz|~(exists c.
      ALL integer c /\
      LENGTH c > 1 /\
      EL 0 c > &0 /\
      (forall f. LHS c f = RHS c f))
proof
  forall c.
      ~ALL integer c \/
      ~(LENGTH c > 1) \/
      ~(EL 0 c > &0) \/
      (exists f. ~(LHS c f = RHS c f)) [sufficient]
  proof
    let c be (real)list;
  qed by exec_tactic "let erica0 = UNDISCH_ALL Pm_eqn4_lhs.PLANET_MATH_gamma in\nlet erica1 = MATCH_MP Finale.IS_INT_NZ_ABS_GE_1 erica0 in\nlet erica2 = ASM_REWRITE_RULE [] erica1 in\nlet erica3 = SPEC_ALL Pm_eqn4_rhs.LT_ONE in\nlet erica4 = MATCH_MP Finale.BUD_LEMMA erica3 in\nlet erica5 = ADD_ASSUM (parse_term \"ALL integer c\") erica4 in\nlet erica8 =\n  ARITH_RULE\n    (parse_term\n       \"(n = PRE (LENGTH (c:(real)list))) ==> n > 0 ==>\\n     0 < (LENGTH c) \") in\nlet erica9 = UNDISCH (UNDISCH erica8) in\nlet erica10 =\n  UNDISCH\n    (ISPECL [parse_term \"c:(real)list\"; parse_term \"0\"; parse_term \"integer\"]\n       Finale.ALL_IMP_EL) in\nlet erica11 = MP erica10 erica9 in\nlet erica12 = ONCE_REWRITE_RULE [is_int] erica11 in\nlet erica13 = ARITH_RULE (parse_term \"!n. ~(( -- (real_of_num n)) > &0)\") in\nlet erica14 =\n  PROVE\n    ((parse_term\n        \"n = PRE (LENGTH c) ==>\\n          n > 0 ==>\\n          ALL integer c ==>\\n          (EL 0 c) > &0 ==>\\n          ?n. EL 0 c = &n\"),\n      (MESON_TAC [DISCH_ALL erica12; erica13])) in\nlet erica15 = UNDISCH_ALL erica14 in\nlet sim0 = SELECT_RULE (ASSUME (concl erica15)) in\nlet sim1 = DISCH (concl erica15) sim0 in\nlet sim2 = MP sim1 erica15 in\nlet erica18 =\n  SPECL [parse_term \"n:num\"; parse_term \"@n. EL 0 c = (real_of_num n)\"]\n    erica5 in\nlet erica19 = ONCE_REWRITE_RULE [GSYM REAL_OF_NUM_GT] erica18 in\nlet erica20 = ONCE_REWRITE_RULE [GSYM sim2] erica19 in\nlet erica21 = ONCE_REWRITE_RULE [REAL_OF_NUM_GT] erica20 in\nlet erica22 = DISCH (parse_term \"(real_of_num p) > EL 0 c\") erica2 in\nlet erica23 = DISCH (parse_term \"(p:num) > n\") erica22 in\nlet erica24 = DISCH (parse_term \"prime (p:num)\") erica23 in\nlet erica25 = GEN (parse_term \"p:num\") erica24 in\nlet erica28 =\n  UNDISCH\n    (ARITH_RULE\n       (parse_term\n          \"n = PRE (LENGTH (c:(real)list)) ==> ((n > 0) <=> (LENGTH c) > 1)\")) in\nlet erica29 =\n  UNDISCH (ONCE_REWRITE_RULE [erica28] (DISCH (parse_term \"n > 0\") erica25)) in\nlet erica30 =\n  UNDISCH (ONCE_REWRITE_RULE [erica28] (DISCH (parse_term \"n > 0\") erica21)) in\nASM_MESON_TAC [DISCH_ALL erica29; DISCH_ALL erica30]";
qed by CONV_TAC NNF_CONV, sufficient;
|miz}))
)

let TRANSCENDENTAL_E = PROVE(
    `transcendental (exp (&1))`,
    (Miz3_inline.tactic ~facts:["Finale.HAMMS_LEMMA",HAMMS_LEMMA] ("@binding:100/e_is_transcendental.ml:2903:4:Finale.TRANSCENDENTAL_E:0", {miz|transcendental (exp (&1)) by MESON_TAC [Finale.HAMMS_LEMMA; Pm_eqn4.PLANETMATH_EQN_4];
|miz}))
)

end;;

Finale.TRANSCENDENTAL_E;;

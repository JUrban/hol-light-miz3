let SURJECTIVE_IFF_RIGHT_INVERSE = Miz3_inline.prove
 (`(!y. ?x. g x = y) <=> (?f. g o f = I)`,
  ("@binding:Tutorial/Sets_and_functions.ml:1:4:SURJECTIVE_IFF_RIGHT_INVERSE:0", {miz|parameter g be ?142946->?142959;
(forall y. exists x. g x = y) <=> (exists f. g o f = I) by (REWRITE_TAC [FUN_EQ_THM; o_DEF; I_DEF] THEN MESON_TAC []);
|miz}));;

let INJECTIVE_IFF_LEFT_INVERSE = Miz3_inline.prove
 (`(!x y. f x = f y ==> x = y) <=> (?g. g o f = I)`,
  ("@binding:Tutorial/Sets_and_functions.ml:5:4:INJECTIVE_IFF_LEFT_INVERSE:0", {miz|parameter f be ?143035->?143015;
(!(x:?143035) (y:?143035).
     (f:?143035->?143015) (x:?143035) =
     (f:?143035->?143015) (y:?143035)
     ==> (x:?143035) = (y:?143035)) =
(?(g:?143015->?143035).
     (g:?143015->?143035) o (f:?143035->?143015) = (I:?143035->?143035)) [1]
proof
  (!(y:?143015).
       ?(u:?143035).
           !(x:?143035).
               (f:?143035->?143015) (x:?143035) = (y:?143015)
               ==> (u:?143035) = (x:?143035)) =
  (?(g:?143015->?143035).
       !(x:?143035).
           (g:?143015->?143035) ((f:?143035->?143015) (x:?143035)) =
           (x:?143035)) [2] by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let lemma =\n  MESON []\n    (parse_term\n       \"(!x x'. f x = f x' ==> x = x') <=> (!y:B. ?u:A. !x. f x = y ==> u = x)\") in\nREWRITE_TAC [lemma; FUN_EQ_THM; o_DEF; I_DEF]"),2;
|miz}));;

let cantor = new_definition
 `cantor(x,y) = ((x + y) EXP 2 + 3 * x + y) DIV 2`;;

(**** Needs external SDP solver

needs "Examples/sos.ml";;

let CANTOR_LEMMA = prove
 (`cantor(x,y) = cantor(x',y') ==> x + y = x' + y'`,
  REWRITE_TAC[cantor] THEN CONV_TAC SOS_RULE);;

****)

let CANTOR_LEMMA_LEMMA = Miz3_inline.prove
 (`x + y < x' + y' ==> cantor(x,y) < cantor(x',y')`,
  ("@binding:Tutorial/Sets_and_functions.ml:24:4:CANTOR_LEMMA_LEMMA:0", {miz|parameter x y x' y' be num;
x + y < x' + y' ==> cantor (x,y) < cantor (x',y')
proof
  x + y + 1 <= x' + y' ==> cantor (x,y) < cantor (x',y') [sufficient]
  proof
    assume x + y + 1 <= x' + y' [hyp];
    exists n.
        ((x + y) EXP 2 + (x + y) + 2 * x) + 2 <= n /\
        n <= (x' + y') EXP 2 + (x' + y') + 2 * x' [sufficient4]
    proof
      take (x + y + 1) EXP 2 + x + y + 1;
      thus ((x + y) EXP 2 + (x + y) + 2 * x) + 2 <= (x + y + 1) EXP 2 + x + y + 1 by ARITH_TAC, hyp;
      thus (x + y + 1) EXP 2 + x + y + 1 <= (x' + y') EXP 2 + (x' + y') + 2 * x'
      proof
        (x + y + 1) EXP 2 <= (x' + y') EXP 2 /\ x + y + 1 <= x' + y' [sufficient5] by ASM_SIMP_TAC [EXP_2; LE_MULT2], hyp;
      qed by MATCH_MP_TAC
        (ARITH_RULE `a:num <= b /\ c <= d ==> a + c <= b + d + e`), sufficient5;
    end;
    ((x + y) EXP 2 + (x + y) + 2 * x) + 2 <=
    (x' + y') EXP 2 + (x' + y') + 2 * x' [sufficient3] by MATCH_MP_TAC LE_TRANS, sufficient4;
    ((x + y) EXP 2 + (x + y) + 2 * x) DIV 2 <
    ((x' + y') EXP 2 + (x' + y') + 2 * x') DIV 2 [sufficient2] by MATCH_MP_TAC (ARITH_RULE `x + 2 <= y ==> x DIV 2 < y DIV 2`), sufficient3;
  qed by REWRITE_TAC [cantor; ARITH_RULE `3 * x + y = (x + y) + 2 * x`], sufficient2;
qed by REWRITE_TAC [ARITH_RULE `x + y < z <=> x + y + 1 <= z`], sufficient;
|miz}));;

let CANTOR_LEMMA = Miz3_inline.prove
 (`cantor(x,y) = cantor(x',y') ==> x + y = x' + y'`,
  ("@binding:Tutorial/Sets_and_functions.ml:34:4:CANTOR_LEMMA:0", {miz|parameter x y x' y' be num;
cantor (x,y) = cantor (x',y') ==> x + y = x' + y' by MESON_TAC [LT_CASES; LT_REFL; CANTOR_LEMMA_LEMMA];
|miz}));;

let CANTOR_INJ = Miz3_inline.prove
 (`!w z. cantor w = cantor z ==> w = z`,
  ("@binding:Tutorial/Sets_and_functions.ml:38:4:CANTOR_INJ:0", {miz|forall w z. cantor w = cantor z ==> w = z
proof
  forall p1 p2 p1' p2'.
      cantor (p1,p2) = cantor (p1',p2') ==> p1 = p1' /\ p2 = p2' [sufficient]
  proof
    let p1 p2 p1' p2' be num;
    now [sufficient2]
      assume p1 + p2 = p1' + p2' [hyp];
      thus cantor (p1,p2) = cantor (p1',p2') ==> p1 = p1' /\ p2 = p2'
      proof
        p1 + p2 = p1' + p2'
        ==> ((p1' + p2') EXP 2 + p1' + p2') DIV 2 + p1 =
            ((p1' + p2') EXP 2 + p1' + p2') DIV 2 + p1'
        ==> p1 = p1' /\ p2 = p2' [sufficient5] by ARITH_TAC;
        ((p1' + p2') EXP 2 + p1' + p2') DIV 2 + p1 =
        ((p1' + p2') EXP 2 + p1' + p2') DIV 2 + p1'
        ==> p1 = p1' /\ p2 = p2' [sufficient4] by MATCH_MP_TAC, sufficient5, hyp;
        ((p1' + p2') EXP 2 + (p1' + p2') + 2 * p1) DIV 2 =
        ((p1' + p2') EXP 2 + (p1' + p2') + 2 * p1') DIV 2
        ==> p1 = p1' /\ p2 = p2' [sufficient3] by REWRITE_TAC
          [ARITH_RULE `(a + b + 2 * x) DIV 2 = (a + b) DIV 2 + x`], sufficient4;
      qed by ASM_REWRITE_TAC
        [cantor; ARITH_RULE `3 * x + y = (x + y) + 2 * x`], hyp, sufficient3;
    end;
  qed by DISCH_THEN
    (fun th -> then_ (MP_TAC th) (ASSUME_TAC (MATCH_MP CANTOR_LEMMA th))), sufficient2;
qed by REWRITE_TAC [FORALL_PAIR_THM; PAIR_EQ], sufficient;
|miz}));;

let CANTOR_THM = Miz3_inline.prove
 (`~(?f:(A->bool)->A. (!x y. f(x) = f(y) ==> x = y))`,
  ("@binding:Tutorial/Sets_and_functions.ml:46:4:CANTOR_THM:0", {miz|~(exists (f :(A->bool)->A).
      forall x y. (f :(A->bool)->A) x = (f :(A->bool)->A) y ==> x = y)
proof
  now [sufficient2]
    let g be A->A->bool;
    let f be (A->bool)->A;
    assume forall x x'. g (f x) x' <=> x x' [hyp];
    thus false
    proof
      forall x. g (f (\x. ~g x x)) x <=> ~g x x [fact] by SPEC `\x:A. ~(g x x)`, hyp;
    qed by MESON_TAC, fact;
  end;
  ~(exists f (g :A->A->bool).
        forall x x'. (g :A->A->bool) (f x) x' <=> x x') [sufficient] by STRIP_TAC, sufficient2;
qed by REWRITE_TAC [INJECTIVE_IFF_LEFT_INVERSE; FUN_EQ_THM; I_DEF; o_DEF], sufficient;
|miz}));;

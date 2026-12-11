(* ========================================================================= *)
(*                (c) Copyright, Bill Richter 2013                           *)
(*          Distributed under the same license as HOL Light                  *)
(*                                                                           *)
(* Proof of the Bug Puzzle conjecture of the HOL Light tutorial: Any two     *)
(* triples of points in the plane with the same oriented area can be         *)
(* connected in 5 moves or less (FivemovesOrLess).  Much of the code is      *)
(* due to John Harrison: a proof (NOTENOUGH_4) showing this is the best      *)
(* possible result; an early version of Noncollinear_2Span; the              *)
(* definition of move, which defines a closed subset                         *)
(*       {(A,B,C,A',B',C') | move (A,B,C) (A',B',C')} of R^6 x R^6,          *)
(* i.e. the zero set of a continuous function; FivemovesOrLess_STRONG,       *)
(* which handles the degenerate case (collinear or non-distinct triples),    *)
(* giving a satisfying answer using this "closed" definition of move.        *)
(*                                                                           *)
(* The mathematical proofs are essentially due to Tom Hales.                 *)
(* ========================================================================= *)

needs "Multivariate/determinants.ml";;
needs "RichterHilbertAxiomGeometry/readable.ml";;

new_type_abbrev("triple",`:real^2#real^2#real^2`);;

let VEC2_TAC =
  SIMP_TAC[CART_EQ; LAMBDA_BETA; FORALL_2; SUM_2; DIMINDEX_2; VECTOR_2;
           vector_add; vec; dot; orthogonal; basis;
           vector_neg; vector_sub; vector_mul; ARITH] THEN
  CONV_TAC REAL_RING;;

let oriented_area = new_definition
  `oriented_area (a:real^2,b:real^2,c:real^2) =
  ((b$1 - a$1) * (c$2 - a$2) - (c$1 - a$1) * (b$2 - a$2)) / &2`;;

let move = NewDefinition `;
  ∀A B C A' B' C':real^2. move (A,B,C) (A',B',C') ⇔
  (B = B' ∧ C = C' ∧ collinear {vec 0,C - B,A' - A} ∨
  A = A' ∧ C = C' ∧ collinear {vec 0,C - A,B' - B} ∨
  A = A' ∧ B = B' ∧ collinear {vec 0,B - A,C' - C})`;;

let reachable = NewDefinition `;
  ∀p p'.
  reachable p p'  ⇔  ∃n. ∃s. s 0 = p ∧ s n = p' ∧
  (∀m. 0 <= m ∧ m < n ⇒ move (s m) (s (SUC m)))`;;

let reachableN = NewDefinition `;
  ∀p p'. ∀n.
  reachableN p p' n  ⇔  ∃s. s 0 = p ∧ s n = p' ∧
  (∀m. 0 <= m ∧ m < n ⇒ move (s m) (s (SUC m)))`;;

let move2Cond = NewDefinition `;
  ∀ A B A' B':real^2. move2Cond A B A' B'  ⇔
  ¬collinear {B,A,A'} ∧ ¬collinear {A',B,B'}   ∨
  ¬collinear {A,B,B'} ∧ ¬collinear {B',A,A'}`;;


let oriented_areaSymmetry = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/inverse_bug_puzzle_read.ml:56:4:oriented_areaSymmetry:0" {miz|parameter C B A C' B' A' be real^2;
(oriented_area:real^2#real^2#real^2->real)
((A:real^2),(B:real^2),(C:real^2)) =
(oriented_area:real^2#real^2#real^2->real)
((A':real^2),(B':real^2),(C':real^2))
==> (oriented_area:real^2#real^2#real^2->real)
    ((B:real^2),(C:real^2),(A:real^2)) =
    (oriented_area:real^2#real^2#real^2->real)
    ((B':real^2),(C':real^2),(A':real^2)) /\
    (oriented_area:real^2#real^2#real^2->real)
    ((C:real^2),(A:real^2),(B:real^2)) =
    (oriented_area:real^2#real^2#real^2->real)
    ((C':real^2),(A':real^2),(B':real^2)) /\
    (oriented_area:real^2#real^2#real^2->real)
    ((A:real^2),(C:real^2),(B:real^2)) =
    (oriented_area:real^2#real^2#real^2->real)
    ((A':real^2),(C':real^2),(B':real^2)) /\
    (oriented_area:real^2#real^2#real^2->real)
    ((B:real^2),(A:real^2),(C:real^2)) =
    (oriented_area:real^2#real^2#real^2->real)
    ((B':real^2),(A':real^2),(C':real^2)) /\
    (oriented_area:real^2#real^2#real^2->real)
    ((C:real^2),(B:real^2),(A:real^2)) =
    (oriented_area:real^2#real^2#real^2->real)
    ((C':real^2),(B':real^2),(A':real^2)) [1] by StringToTactic "\n    rewrite oriented_area; VEC2_TAC;\n ";
|miz});;

let COLLINEAR_3_2Dzero = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/inverse_bug_puzzle_read.ml:68:4:COLLINEAR_3_2Dzero:0" {miz|!(y:real^2) (z:real^2).
    (collinear:(real^2->bool)->bool)
    {(vec:num->real^2) 0, (y:real^2), (z:real^2)} =
    (real_mul:real->real->real) ((z:real^2)$1) ((y:real^2)$2) =
    (real_mul:real->real->real) ((y:real^2)$1) ((z:real^2)$2) [1] by StringToTactic "\n    rewrite COLLINEAR_3_2D;     VEC2_TAC;    ";
|miz});;

let Noncollinear_3ImpliesDistinct = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/inverse_bug_puzzle_read.ml:75:4:Noncollinear_3ImpliesDistinct:0" {miz|parameter a b c be real^?354657;
~(collinear:(real^?354657->bool)->bool)
 {(a:real^?354657), (b:real^?354657), (c:real^?354657)}
==> ~((a:real^?354657) = (b:real^?354657)) /\
    ~((a:real^?354657) = (c:real^?354657)) /\
    ~((b:real^?354657) = (c:real^?354657)) [1] by StepToTactic " fol COLLINEAR_BETWEEN_CASES BETWEEN_REFL";
|miz});;

let collinearSymmetry = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/inverse_bug_puzzle_read.ml:79:4:collinearSymmetry:0" {miz|parameter C B A be real^?354688;
(collinear:(real^?354688->bool)->bool)
{(A:real^?354688), (B:real^?354688), (C:real^?354688)}
==> (collinear:(real^?354688->bool)->bool)
    {(A:real^?354688), (C:real^?354688), (B:real^?354688)} /\
    (collinear:(real^?354688->bool)->bool)
    {(B:real^?354688), (A:real^?354688), (C:real^?354688)} /\
    (collinear:(real^?354688->bool)->bool)
    {(B:real^?354688), (C:real^?354688), (A:real^?354688)} /\
    (collinear:(real^?354688->bool)->bool)
    {(C:real^?354688), (A:real^?354688), (B:real^?354688)} /\
    (collinear:(real^?354688->bool)->bool)
    {(C:real^?354688), (B:real^?354688), (A:real^?354688)} [1] by StringToTactic "\n    {A,C,B} SUBSET {A,B,C} /\\   {B,A,C} SUBSET {A,B,C} /\\ \n    {B,C,A} SUBSET {A,B,C} /\\   {C,A,B} SUBSET {A,B,C} /\\   {C,B,A} SUBSET {A,B,C}     [] by set;\n    fol - COLLINEAR_SUBSET;\n ";
|miz});;

let Noncollinear_2Span = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/inverse_bug_puzzle_read.ml:90:4:Noncollinear_2Span:0" {miz|!(u:real^2) (v:real^2) (w:real^2).
    ~(collinear:(real^2->bool)->bool)
     {(vec:num->real^2) 0, (v:real^2), (w:real^2)}
    ==> (?(s:real) (t:real).
             (vector_add:real^2->real^2->real^2)
             ((s:real) % (v:real^2))
             ((t:real) % (w:real^2)) =
             (u:real^2)) [1] by StringToTactic "\n    intro_TAC !u v w, H1;\n    ~(v$1 * w$2 - w$1 * v$2 = &0)     [H1'] by fol H1 COLLINEAR_3_2Dzero REAL_SUB_0;\n    consider M such that\n    M = transp(vector[v;w]):real^2^2     [Mexists] by fol -;\n    ~(det M = &0) /\\ \n    (! x. (M ** x)$1 = v$1 * x$1 + w$1 * x$2  /\\ \n    (M ** x)$2 = v$2 * x$1 + w$2 * x$2)     [MatMult] by simplify H1' Mexists matrix_vector_mul DIMINDEX_2 SUM_2\n    TRANSP_COMPONENT VECTOR_2 LAMBDA_BETA ARITH CART_EQ FORALL_2 DET_2;\n    ! r n. ~(r < n)  /\\   r <= MIN n n  ==>  r = n     [] by arithmetic;\n    consider x such that M ** x = u     [xDef] by fol MatMult - DET_EQ_0_RANK RANK_BOUND MATRIX_FULL_LINEAR_EQUATIONS;\n    exists_TAC x$1;\n    exists_TAC x$2;\n    x$1 * v$1 + x$2 * w$1 = u$1  /\\ \n    x$1 * v$2 + x$2 * w$2 = u$2     [xDef] by fol MatMult xDef REAL_MUL_SYM;\n    simplify - CART_EQ LAMBDA_BETA FORALL_2 SUM_2 DIMINDEX_2 VECTOR_2 vector_add vector_mul ARITH;\n ";
|miz});;

let moveInvariant = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/inverse_bug_puzzle_read.ml:112:4:moveInvariant:0" {miz|!(p:real^2#real^2#real^2) (p':real^2#real^2#real^2).
    (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
    (p:real^2#real^2#real^2)
    (p':real^2#real^2#real^2)
    ==> (oriented_area:real^2#real^2#real^2->real)
        (p:real^2#real^2#real^2) =
        (oriented_area:real^2#real^2#real^2->real)
        (p':real^2#real^2#real^2) [1] by StringToTactic "\n    rewrite FORALL_PAIR_THM move oriented_area COLLINEAR_LEMMA  vector_mul; VEC2_TAC;\n ";
|miz});;

let ReachLemma = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/inverse_bug_puzzle_read.ml:119:4:ReachLemma:0" {miz|!(p:real^2#real^2#real^2) (p':real^2#real^2#real^2).
    (reachable:real^2#real^2#real^2->real^2#real^2#real^2->bool)
    (p:real^2#real^2#real^2)
    (p':real^2#real^2#real^2) =
    (?(n:num).
         (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
         (p:real^2#real^2#real^2)
         (p':real^2#real^2#real^2)
         (n:num)) [1] by StringToTactic "\n    rewrite reachable reachableN;\n ";
|miz});;

let reachableN_CLAUSES = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/inverse_bug_puzzle_read.ml:126:4:reachableN_CLAUSES:0" {miz|!(p:real^2#real^2#real^2) (p':real^2#real^2#real^2).
    (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
    (p:real^2#real^2#real^2)
    (p':real^2#real^2#real^2)
    0 =
    (p:real^2#real^2#real^2) =
    (p':real^2#real^2#real^2) /\
    (!(n:num).
         (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
         (p:real^2#real^2#real^2)
         (p':real^2#real^2#real^2)
         ((SUC:num->num) (n:num)) =
         (?(q:real^2#real^2#real^2).
              (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
              (p:real^2#real^2#real^2)
              (q:real^2#real^2#real^2)
              (n:num) /\
              (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
              (q:real^2#real^2#real^2)
              (p':real^2#real^2#real^2))) [1] by StringToTactic "\n    intro_TAC !p p';\n    consider s0 such that s0 =  \\ m:num. p:triple     [s0exists] by fol;\n    reachableN p p' 0  <=>  p = p'     [0CLAUSE] by fol s0exists LE_0 reachableN LT;\n    ! n. reachableN p p' (SUC n)  ==>  ? q. reachableN p q n  /\\  move q p'     [Imp1]\n    proof\n      intro_TAC !n, H1;\n      consider s such that\n      s 0 = p /\\  s (SUC n) = p' /\\  !m. m < SUC n ==> move (s m) (s (SUC m))     [sDef] by fol H1 LE_0 reachableN;\n      consider q such that q = s n     [qDef] by fol;\n      fol sDef qDef LE_0 reachableN LT;\n    qed;\n    !n. (? q. reachableN p q n  /\\  move q p')  ==>  reachableN p p' (SUC n)     [Imp2]\n    proof\n      intro_TAC !n;\n      rewrite IMP_CONJ LEFT_IMP_EXISTS_THM;\n      intro_TAC !q, nReach, move_qp';\n      consider s such that\n      s 0 = p /\\  s n = q /\\  !m. m < n ==> move (s m) (s (SUC m))     [sDef] by fol nReach reachableN LT LE_0;\n      rewrite reachableN LT LE_0;\n      exists_TAC \\ m. if m < SUC n then s m else p';\n      fol sDef move_qp' LT_0 LT_REFL LT LT_SUC;\n    qed;\n    fol 0CLAUSE Imp1 Imp2;\n ";
|miz});;

let reachableInvariant = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/inverse_bug_puzzle_read.ml:157:4:reachableInvariant:0" {miz|!(p:real^2#real^2#real^2) (p':real^2#real^2#real^2).
    (reachable:real^2#real^2#real^2->real^2#real^2#real^2->bool)
    (p:real^2#real^2#real^2)
    (p':real^2#real^2#real^2)
    ==> (oriented_area:real^2#real^2#real^2->real)
        (p:real^2#real^2#real^2) =
        (oriented_area:real^2#real^2#real^2->real)
        (p':real^2#real^2#real^2) [1] by StringToTactic "\n    simplify ReachLemma LEFT_IMP_EXISTS_THM SWAP_FORALL_THM;\n    MATCH_MP_TAC num_INDUCTION;\n    simplify reachableN_CLAUSES;\n    intro_TAC !n, nStep;\n    fol nStep moveInvariant;\n ";
|miz});;

let reachableN_One = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/inverse_bug_puzzle_read.ml:169:4:reachableN_One:0" {miz|parameter P0 P1 be real^2#real^2#real^2;
(reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
(P0:real^2#real^2#real^2)
(P1:real^2#real^2#real^2)
1 =
(move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
(P0:real^2#real^2#real^2)
(P1:real^2#real^2#real^2) [1] by StepToTactic " fol ONE reachableN reachableN_CLAUSES";
|miz});;

let reachableN_Two = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/inverse_bug_puzzle_read.ml:173:4:reachableN_Two:0" {miz|parameter P0 P2 be real^2#real^2#real^2;
(reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
(P0:real^2#real^2#real^2)
(P2:real^2#real^2#real^2)
2 =
(?(P1:real^2#real^2#real^2).
     (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
     (P0:real^2#real^2#real^2)
     (P1:real^2#real^2#real^2) /\
     (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
     (P1:real^2#real^2#real^2)
     (P2:real^2#real^2#real^2)) [1] by StepToTactic " fol TWO reachableN_One reachableN_CLAUSES";
|miz});;

let reachableN_Three = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/inverse_bug_puzzle_read.ml:177:4:reachableN_Three:0" {miz|parameter P0 P3 be real^2#real^2#real^2;
(reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
(P0:real^2#real^2#real^2)
(P3:real^2#real^2#real^2)
3 =
(?(P1:real^2#real^2#real^2) (P2:real^2#real^2#real^2).
     (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
     (P0:real^2#real^2#real^2)
     (P1:real^2#real^2#real^2) /\
     (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
     (P1:real^2#real^2#real^2)
     (P2:real^2#real^2#real^2) /\
     (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
     (P2:real^2#real^2#real^2)
     (P3:real^2#real^2#real^2)) [1] by StepToTactic " fol ARITH_RULE [3 = SUC 2] reachableN_Two reachableN_CLAUSES";
|miz});;

let reachableN_Four = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/inverse_bug_puzzle_read.ml:181:4:reachableN_Four:0" {miz|parameter P0 P4 be real^2#real^2#real^2;
(reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
(P0:real^2#real^2#real^2)
(P4:real^2#real^2#real^2)
4 =
(?(P1:real^2#real^2#real^2) (P2:real^2#real^2#real^2) (P3:real^2#real^2#real^2).
     (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
     (P0:real^2#real^2#real^2)
     (P1:real^2#real^2#real^2) /\
     (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
     (P1:real^2#real^2#real^2)
     (P2:real^2#real^2#real^2) /\
     (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
     (P2:real^2#real^2#real^2)
     (P3:real^2#real^2#real^2) /\
     (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
     (P3:real^2#real^2#real^2)
     (P4:real^2#real^2#real^2)) [1] by StepToTactic " fol ARITH_RULE [4 = SUC 3] reachableN_Three reachableN_CLAUSES";
|miz});;

let reachableN_Five = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/inverse_bug_puzzle_read.ml:186:4:reachableN_Five:0" {miz|parameter P0 P5 be real^2#real^2#real^2;
(reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
(P0:real^2#real^2#real^2)
(P5:real^2#real^2#real^2)
5 =
(?(P1:real^2#real^2#real^2) (P2:real^2#real^2#real^2) (P3:real^2#real^2#real^2) 
     (P4:real^2#real^2#real^2).
     (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
     (P0:real^2#real^2#real^2)
     (P1:real^2#real^2#real^2) /\
     (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
     (P1:real^2#real^2#real^2)
     (P2:real^2#real^2#real^2) /\
     (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
     (P2:real^2#real^2#real^2)
     (P3:real^2#real^2#real^2) /\
     (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
     (P3:real^2#real^2#real^2)
     (P4:real^2#real^2#real^2) /\
     (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
     (P4:real^2#real^2#real^2)
     (P5:real^2#real^2#real^2)) [1] by StringToTactic "\n    rewrite ARITH_RULE [5 = SUC 4] reachableN_CLAUSES;\n    fol reachableN_Four;\n ";
|miz});;

let moveSymmetry = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/inverse_bug_puzzle_read.ml:195:4:moveSymmetry:0" {miz|parameter C B A C' B' A' be real^2;
(move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
((A:real^2),(B:real^2),(C:real^2))
((A':real^2),(B':real^2),(C':real^2))
==> (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
    ((B:real^2),(C:real^2),(A:real^2))
    ((B':real^2),(C':real^2),(A':real^2)) /\
    (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
    ((C:real^2),(A:real^2),(B:real^2))
    ((C':real^2),(A':real^2),(B':real^2)) /\
    (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
    ((A:real^2),(C:real^2),(B:real^2))
    ((A':real^2),(C':real^2),(B':real^2)) /\
    (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
    ((B:real^2),(A:real^2),(C:real^2))
    ((B':real^2),(A':real^2),(C':real^2)) /\
    (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
    ((C:real^2),(B:real^2),(A:real^2))
    ((C':real^2),(B':real^2),(A':real^2)) [1] by StringToTactic "\n    !X Y Z X':real^2. collinear {vec 0, Z - Y, X' - X}\n    ==> collinear {vec 0, Y - Z, X' - X}     []\n    proof     rewrite COLLINEAR_3_2Dzero;     VEC2_TAC;     qed;\n    MP_TAC -;\n    rewrite move;\n    !X Y Z X':real^2. collinear {vec 0, Z - Y, X' - X}\n      ==> collinear {vec 0, Y - Z, X' - X}     []\n    proof     rewrite COLLINEAR_3_2Dzero;     VEC2_TAC;     qed;\n    MP_TAC -;\n    rewrite move;\n    fol;\n ";
|miz});;

let reachableNSymmetry = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/inverse_bug_puzzle_read.ml:215:4:reachableNSymmetry:0" {miz|!(n:num) (A:real^2) (B:real^2) (C:real^2) (A':real^2) (B':real^2) (C':real^2).
    (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
    ((A:real^2),(B:real^2),(C:real^2))
    ((A':real^2),(B':real^2),(C':real^2))
    (n:num)
    ==> (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
        ((B:real^2),(C:real^2),(A:real^2))
        ((B':real^2),(C':real^2),(A':real^2))
        (n:num) /\
        (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
        ((C:real^2),(A:real^2),(B:real^2))
        ((C':real^2),(A':real^2),(B':real^2))
        (n:num) /\
        (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
        ((A:real^2),(C:real^2),(B:real^2))
        ((A':real^2),(C':real^2),(B':real^2))
        (n:num) /\
        (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
        ((B:real^2),(A:real^2),(C:real^2))
        ((B':real^2),(A':real^2),(C':real^2))
        (n:num) /\
        (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
        ((C:real^2),(B:real^2),(A:real^2))
        ((C':real^2),(B':real^2),(A':real^2))
        (n:num) [1] by StringToTactic "\n    MATCH_MP_TAC num_INDUCTION;\n    rewrite reachableN_CLAUSES; simplify PAIR_EQ;\n    intro_TAC !n, nStep, !A B C A' B' C';\n    rewrite LEFT_IMP_EXISTS_THM FORALL_PAIR_THM;\n    intro_TAC ![X] [Y] [Z], XYZexists;\n    rewrite RIGHT_AND_EXISTS_THM LEFT_AND_EXISTS_THM;\n    exists_TAC (Y,Z,X);\n    exists_TAC (Z,X,Y);\n    exists_TAC (X,Z,Y);\n    exists_TAC (Y,X,Z);\n    exists_TAC (Z,Y,X);\n    simplify nStep XYZexists moveSymmetry;\n ";
|miz});;

let ORIENTED_AREA_COLLINEAR_CONG = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/inverse_bug_puzzle_read.ml:237:4:ORIENTED_AREA_COLLINEAR_CONG:0" {miz|parameter C' be real^2;
!(A:real^2) (B:real^2) (C:?356092) (A':real^2) (B':real^2) (C:real^2).
    (oriented_area:real^2#real^2#real^2->real)
    ((A:real^2),(B:real^2),(C:real^2)) =
    (oriented_area:real^2#real^2#real^2->real)
    ((A':real^2),(B':real^2),(C':real^2))
    ==> (collinear:(real^2->bool)->bool)
        {(A:real^2), (B:real^2), (C:real^2)} =
        (collinear:(real^2->bool)->bool)
        {(A':real^2), (B':real^2), (C':real^2)} [1] by StringToTactic "\n    rewrite COLLINEAR_3_2D oriented_area; real_ring;\n ";
|miz});;

let Basic2move_THM = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/inverse_bug_puzzle_read.ml:246:4:Basic2move_THM:0" {miz|!(A:real^2) (B:real^2) (C:real^2) (A':real^2).
    ~(collinear:(real^2->bool)->bool)
     {(A:real^2), (B:real^2), (C:real^2)} /\
    ~(collinear:(real^2->bool)->bool)
     {(B:real^2), (A:real^2), (A':real^2)}
    ==> (?(X:real^2).
             (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
             ((A:real^2),(B:real^2),(C:real^2))
             ((A:real^2),(B:real^2),(X:real^2)) /\
             (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
             ((A:real^2),(B:real^2),(X:real^2))
             ((A':real^2),(B:real^2),(X:real^2))) [1] by StringToTactic "\n    intro_TAC !A B C A', H1 H2;\n    !r. r % (A - B) = (--r) % (B - A)  /\\ \n      r % (A - B) = r % (A - B) + &0 % (C - B)     [add0vector_mul] by VEC2_TAC;\n    ~ ? r. A' - A = r % (A - B)     [H2'] by fol - H2 COLLINEAR_3 COLLINEAR_LEMMA;\n    consider r t such that A' - A = r % (A - B) + t % (C - B)     [rExists] by fol - H1 COLLINEAR_3 Noncollinear_2Span;\n    ~(t = &0)     [tNonzero] by fol - add0vector_mul H2';\n    consider s X such that s = r / t  /\\   X = C + s % (A - B)     [Xexists] by fol rExists;\n    A' - A = (t * s) % (A - B) + t % (C - B)     [] by fol - rExists tNonzero REAL_DIV_LMUL;\n    A' - A = t % (X - B) /\\  X - C = (-- s) % (B - A)     []\n    proof     rewrite - Xexists;     VEC2_TAC;     qed;\n    collinear {vec 0,B - A,X - C}  /\\   collinear {vec 0,X - B,A' - A}     [] by fol - COLLINEAR_LEMMA;\n    fol - move;\n ";
|miz});;

let FourStepMoveAB = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/inverse_bug_puzzle_read.ml:266:4:FourStepMoveAB:0" {miz|!(A:real^2) (B:real^2) (C:real^2) (A':real^2) (B':real^2).
    ~(collinear:(real^2->bool)->bool)
     {(A:real^2), (B:real^2), (C:real^2)}
    ==> ~(collinear:(real^2->bool)->bool)
         {(B:real^2), (A:real^2), (A':real^2)} /\
        ~(collinear:(real^2->bool)->bool)
         {(A':real^2), (B:real^2), (B':real^2)}
    ==> (?(X:real^2) (Y:real^2).
             (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
             ((A:real^2),(B:real^2),(C:real^2))
             ((A:real^2),(B:real^2),(X:real^2)) /\
             (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
             ((A:real^2),(B:real^2),(X:real^2))
             ((A':real^2),(B:real^2),(X:real^2)) /\
             (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
             ((A':real^2),(B:real^2),(X:real^2))
             ((A':real^2),(B:real^2),(Y:real^2)) /\
             (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
             ((A':real^2),(B:real^2),(Y:real^2))
             ((A':real^2),(B':real^2),(Y:real^2))) [1] by StringToTactic "\n    intro_TAC !A B C A' B', H1, H2;\n    consider X such that\n    move (A,B,C) (A,B,X)  /\\   move (A,B,X) (A',B,X)     [ABX] by fol H1 H2 Basic2move_THM;\n   ~collinear {A,B,X} /\\  ~collinear {A',B,X}     [] by fol - H1 moveInvariant ORIENTED_AREA_COLLINEAR_CONG;\n   ~collinear {B,A',X}     [] by fol -  collinearSymmetry;\n    consider Y such that\n    move (B,A',X) (B,A',Y)  /\\   move (B,A',Y) (B',A',Y)     [BA'Y] by fol - H2 Basic2move_THM;\n    move (A',B,X) (A',B,Y)  /\\   move (A',B,Y) (A',B',Y)     [] by fol - BA'Y moveSymmetry;\n    fol - ABX;\n ";
|miz});;

let FourStepMoveABBAreach = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/inverse_bug_puzzle_read.ml:285:4:FourStepMoveABBAreach:0" {miz|!(A:real^2) (B:real^2) (C:real^2) (A':real^2) (B':real^2).
    ~(collinear:(real^2->bool)->bool)
     {(A:real^2), (B:real^2), (C:real^2)} /\
    (move2Cond:real^2->real^2->real^2->real^2->bool) (A:real^2)
    (B:real^2)
    (A':real^2)
    (B':real^2)
    ==> (?(Y:real^2).
             (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
             ((A:real^2),(B:real^2),(C:real^2))
             ((A':real^2),(B':real^2),(Y:real^2))
             4) [1] by StringToTactic "\n    intro_TAC !A B C A' B', H1 H2;\n    case_split Case1 | Case2     by fol - H2 move2Cond;\n    suppose ~collinear {B,A,A'} /\\  ~collinear {A',B,B'};\n      fol - H1 FourStepMoveAB reachableN_Four;\n    end;\n    suppose ~collinear {A,B,B'} /\\  ~collinear {B',A,A'};\n      ~collinear {B,A,C}     [] by fol H1 collinearSymmetry;\n      consider X Y such that\n      move (B,A,C) (B,A,X)  /\\   move (B,A,X) (B',A,X) /\\ \n      move (B',A,X) (B',A,Y)  /\\   move (B',A,Y) (B',A',Y)     [BAX] by fol Case2 - FourStepMoveAB;\n      fol - moveSymmetry reachableN_Four;\n    end;\n ";
|miz});;

let NotMove2ImpliesCollinear = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/inverse_bug_puzzle_read.ml:305:4:NotMove2ImpliesCollinear:0" {miz|!(A:real^2) (B:real^2) (C:real^2) (A':real^2) (B':real^2) (C':real^2).
    ~(collinear:(real^2->bool)->bool)
     {(A:real^2), (B:real^2), (C:real^2)} /\
    ~(collinear:(real^2->bool)->bool)
     {(A':real^2), (B':real^2), (C':real^2)} /\
    ~((A:real^2) = (A':real^2)) /\
    ~((B:real^2) = (B':real^2)) /\
    ~(move2Cond:real^2->real^2->real^2->real^2->bool) (A:real^2)
     (B:real^2)
     (A':real^2)
     (B':real^2)
    ==> (collinear:(real^2->bool)->bool)
        {(A:real^2), (B:real^2), (A':real^2), (B':real^2)} [1] by StringToTactic "\n    intro_TAC !A B C A' B' C', H1 H1' H2 H2' H3;\n    ~(A = B) /\\  ~(A' = B')     [Distinct] by fol H1 H1' Noncollinear_3ImpliesDistinct;\n    {A,B,A',B'} SUBSET {A,A',B,B'}  /\\ \n    {A,B,A',B'} SUBSET {B,B',A',A}  /\\   {A,B,A',B'} SUBSET {A',B',B,A}     [set4symmetry] by  SET_TAC;\n    case_split Case1 | Case2 | Case3 | Case4     by fol H3 move2Cond;\n    suppose collinear {B,A,A'} /\\  collinear {A,B,B'};\n      fol - Distinct H2 H2' set4symmetry collinearSymmetry COLLINEAR_4_3 COLLINEAR_SUBSET;\n    end;\n    suppose collinear {B,A,A'} /\\  collinear {B',A,A'};\n      fol - Distinct H2 H2' set4symmetry collinearSymmetry COLLINEAR_4_3 COLLINEAR_SUBSET;\n    end;\n    suppose collinear {A',B,B'} /\\  collinear {A,B,B'};\n      fol - Distinct H2 H2' set4symmetry collinearSymmetry COLLINEAR_4_3 COLLINEAR_SUBSET;\n    end;\n    suppose collinear {A',B,B'} /\\  collinear {B',A,A'};\n      fol - Distinct H2 H2' set4symmetry collinearSymmetry COLLINEAR_4_3 COLLINEAR_SUBSET;\n    end;\n ";
|miz});;

let NotMove2ImpliesCollinear = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/inverse_bug_puzzle_read.ml:331:4:NotMove2ImpliesCollinear:0" {miz|!(A:real^2) (B:real^2) (C:real^2) (A':real^2) (B':real^2) (C':real^2).
    ~(collinear:(real^2->bool)->bool)
     {(A:real^2), (B:real^2), (C:real^2)} /\
    ~(collinear:(real^2->bool)->bool)
     {(A':real^2), (B':real^2), (C':real^2)} /\
    ~((A:real^2) = (A':real^2)) /\
    ~((B:real^2) = (B':real^2)) /\
    ~(move2Cond:real^2->real^2->real^2->real^2->bool) (A:real^2)
     (B:real^2)
     (A':real^2)
     (B':real^2)
    ==> (collinear:(real^2->bool)->bool)
        {(A:real^2), (B:real^2), (A':real^2), (B':real^2)} [1] by StringToTactic "\n    intro_TAC !A B C A' B' C', H1 H1' H2 H2' H3;\n    ~(A = B) /\\  ~(A' = B')     [Distinct] by fol H1 H1' Noncollinear_3ImpliesDistinct;\n    {A,B,A',B'} SUBSET {A,A',B,B'}  /\\ \n    {A,B,A',B'} SUBSET {B,B',A',A}  /\\   {A,B,A',B'} SUBSET {A',B',B,A}     [set4symmetry] by  SET_TAC;\n    collinear {B,A,A'} /\\  collinear {A,B,B'}  \\/\n    collinear {B,A,A'} /\\  collinear {B',A,A'}  \\/\n    collinear {A',B,B'} /\\  collinear {A,B,B'}  \\/\n    collinear {A',B,B'} /\\  collinear {B',A,A'} [] by fol H3 move2Cond;\n    fol - Distinct H2 H2' set4symmetry collinearSymmetry COLLINEAR_4_3 COLLINEAR_SUBSET;\n ";
|miz});;

let DistinctImplies2moveable = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/inverse_bug_puzzle_read.ml:349:4:DistinctImplies2moveable:0" {miz|!(A:real^2) (B:real^2) (C:real^2) (A':real^2) (B':real^2) (C':real^2).
    ~(collinear:(real^2->bool)->bool)
     {(A:real^2), (B:real^2), (C:real^2)} /\
    ~(collinear:(real^2->bool)->bool)
     {(A':real^2), (B':real^2), (C':real^2)} /\
    ~((A:real^2) = (A':real^2)) /\
    ~((B:real^2) = (B':real^2)) /\
    ~((C:real^2) = (C':real^2))
    ==> (move2Cond:real^2->real^2->real^2->real^2->bool) (A:real^2)
        (B:real^2)
        (A':real^2)
        (B':real^2) \/
        (move2Cond:real^2->real^2->real^2->real^2->bool) (B:real^2)
        (C:real^2)
        (B':real^2)
        (C':real^2) [1] by StringToTactic "\n    intro_TAC !A B C A' B' C', H1 H1' H2a H2b H2c;\n    {A,B,B'} SUBSET {A,B,A',B'} /\\  {B,B',C} SUBSET {B,C,B',C'}     [3subset4] by SET_TAC;\n    assume ~move2Cond A B A' B'  /\\  ~move2Cond B C B' C'     [Con] by fol;\n    collinear {A,B,A',B'} /\\  collinear {B,C,B',C'}     [] by fol - H1 H1' H2a H2b H2c collinearSymmetry NotMove2ImpliesCollinear;\n    collinear {A,B,C}     [] by fol - 3subset4 H2a H2b H2c COLLINEAR_SUBSET COLLINEAR_3_TRANS;\n    fol - H1 H1';\n ";
|miz});;

let SameCdiffAB = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/inverse_bug_puzzle_read.ml:364:4:SameCdiffAB:0" {miz|!(A:real^2) (B:real^2) (C:real^2) (A':real^2) (B':real^2) (C':real^2).
    ~(collinear:(real^2->bool)->bool)
     {(A:real^2), (B:real^2), (C:real^2)} /\
    ~(collinear:(real^2->bool)->bool)
     {(A':real^2), (B':real^2), (C':real^2)}
    ==> (C:real^2) = (C':real^2) /\
        ~((A:real^2) = (A':real^2)) /\
        ~((B:real^2) = (B':real^2))
    ==> (?(Y:real^2).
             (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
             ((A:real^2),(B:real^2),(C:real^2))
             ((Y:real^2),(B':real^2),(C':real^2))
             2 \/
             (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
             ((A:real^2),(B:real^2),(C:real^2))
             ((A':real^2),(B':real^2),(Y:real^2))
             4) [1] by StringToTactic "\n    intro_TAC !A B C A' B' C', H1, H2;\n    {B,B',A} SUBSET {A,B,A',B'}  /\\   {A,B,C} SUBSET {B,B',A,C}     [easy_set] by SET_TAC;\n    case_split Ncol | move | col_Nmove     by fol;\n    suppose ~collinear {C,B,B'};\n      consider X such that move (B,C,A) (B,C,X) /\\  move (B,C,X) (B',C',X)     [BCX] by fol - easy_set H1 H2 collinearSymmetry Basic2move_THM;\n      fol BCX reachableN_Two reachableNSymmetry;\n    end;\n    suppose move2Cond A B A' B';\n      fol - H1 FourStepMoveABBAreach;\n    end;\n    suppose collinear {C,B,B'}  /\\   ~move2Cond A B A' B';\n      collinear {B,B',A} /\\  collinear {B,B',C}     [] by fol - H1 H2 easy_set NotMove2ImpliesCollinear COLLINEAR_SUBSET collinearSymmetry;\n      fol - H2 easy_set H1 COLLINEAR_4_3 COLLINEAR_SUBSET;\n    end;\n ";
|miz});;

let FourMovesToCorrectTwo = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/inverse_bug_puzzle_read.ml:387:4:FourMovesToCorrectTwo:0" {miz|!(A:real^2) (B:real^2) (C:real^2) (A':real^2) (B':real^2) (C':real^2).
    ~(collinear:(real^2->bool)->bool)
     {(A:real^2), (B:real^2), (C:real^2)} /\
    ~(collinear:(real^2->bool)->bool)
     {(A':real^2), (B':real^2), (C':real^2)}
    ==> (?(n:num).
             (n:num) < 5 /\
             (?(Y:real^2).
                  (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                  ((A:real^2),(B:real^2),(C:real^2))
                  ((A':real^2),(B':real^2),(Y:real^2))
                  (n:num) \/
                  (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                  ((A:real^2),(B:real^2),(C:real^2))
                  ((A':real^2),(Y:real^2),(C':real^2))
                  (n:num) \/
                  (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
                  ((A:real^2),(B:real^2),(C:real^2))
                  ((Y:real^2),(B':real^2),(C':real^2))
                  (n:num))) [1] by StringToTactic "\n    intro_TAC !A B C A' B' C', H1;\n    ~collinear {B,C,A} /\\ \n    ~collinear{B',C',A'} /\\  ~collinear {C,A,B} /\\  ~collinear {C',A',B'}     [H1'] by fol H1 collinearSymmetry;\n    0 < 5 /\\  2 < 5 /\\  3 < 5 /\\  4 < 5     [easy_arith] by ARITH_TAC;\n    case_split case01 | case2 | case3     by fol;\n    suppose A = A' /\\  B = B' /\\  C = C'  \\/\n    A = A' /\\  B = B' /\\  ~(C = C')  \\/  A = A' /\\  ~(B = B') /\\  C = C' \\/\n    ~(A = A') /\\  B = B' /\\  C = C';\n      fol - easy_arith reachableN_CLAUSES;\n    end;\n    suppose A = A' /\\  ~(B = B') /\\  ~(C = C')  \\/\n    ~(A = A') /\\  B = B' /\\  ~(C = C')  \\/  ~(A = A') /\\  ~(B = B') /\\  C = C';\n      fol - H1 H1' easy_arith SameCdiffAB reachableNSymmetry;\n    end;\n    suppose ~(A = A') /\\  ~(B = B') /\\  ~(C = C');\n      exists_TAC 4;\n      simplify easy_arith reachableN_CLAUSES;\n      fol - H1  H1' DistinctImplies2moveable FourStepMoveABBAreach\n    reachableNSymmetry reachableN_Four;\n    end;\n ";
|miz});;

let CorrectFinalPoint = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/inverse_bug_puzzle_read.ml:416:4:CorrectFinalPoint:0" {miz|parameter C A B C' be real^2;
(oriented_area:real^2#real^2#real^2->real)
((A:real^2),(B:real^2),(C:real^2)) =
(oriented_area:real^2#real^2#real^2->real)
((A:real^2),(B:real^2),(C':real^2))
==> (move:real^2#real^2#real^2->real^2#real^2#real^2->bool)
    ((A:real^2),(B:real^2),(C:real^2))
    ((A:real^2),(B:real^2),(C':real^2)) [1] by StringToTactic "\n    rewrite move oriented_area COLLINEAR_3_2Dzero; VEC2_TAC;\n ";
|miz});;

let FiveMovesOrLess = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/inverse_bug_puzzle_read.ml:424:4:FiveMovesOrLess:0" {miz|!(A:real^2) (B:real^2) (C:real^2) (A':real^2) (B':real^2) (C':real^2).
    ~(collinear:(real^2->bool)->bool)
     {(A:real^2), (B:real^2), (C:real^2)} /\
    (oriented_area:real^2#real^2#real^2->real)
    ((A:real^2),(B:real^2),(C:real^2)) =
    (oriented_area:real^2#real^2#real^2->real)
    ((A':real^2),(B':real^2),(C':real^2))
    ==> (?(n:num).
             (n:num) <= 5 /\
             (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
             ((A:real^2),(B:real^2),(C:real^2))
             ((A':real^2),(B':real^2),(C':real^2))
             (n:num)) [1] by StringToTactic "\n    intro_TAC !A B C A' B' C', H1 H2;\n    ~collinear {A',B',C'}     [H1'] by fol H1 H2 ORIENTED_AREA_COLLINEAR_CONG;\n    ~(A = B) /\\  ~(A = C) /\\  ~(B = C) /\\ \n    ~(A' = B') /\\  ~(A' = C') /\\  ~(B' = C')     [Distinct] by fol - H1 Noncollinear_3ImpliesDistinct;\n    consider n Y such that\n    n < 5 /\\  (reachableN (A,B,C) (A',B',Y) n \\/\n    reachableN (A,B,C) (A',Y,C') n \\/ reachableN (A,B,C) (Y,B',C') n)     [2Correct] by fol H1 H1' FourMovesToCorrectTwo;\n    case_split A'B'Y | A'YC' | YB'C'     by fol 2Correct;\n    suppose reachableN (A,B,C) (A',B',Y) n;\n      oriented_area (A',B',Y) = oriented_area (A',B',C')     [] by fol - H2 ReachLemma reachableInvariant;\n      move (A',B',Y) (A',B',C')     [] by fol - Distinct CorrectFinalPoint;\n      fol A'B'Y - 2Correct reachableN_CLAUSES LE_SUC_LT;\n    end;\n    suppose reachableN (A,B,C) (A',Y,C') n;\n      oriented_area (A',C',Y) = oriented_area (A',C',B')     [] by fol H2 - ReachLemma reachableInvariant oriented_areaSymmetry;\n      move (A',Y,C') (A',B',C')     [] by fol - Distinct CorrectFinalPoint moveSymmetry;\n      fol A'YC' - 2Correct reachableN_CLAUSES LE_SUC_LT;\n    end;\n    suppose reachableN (A,B,C) (Y,B',C') n;\n      oriented_area (B',C',Y) = oriented_area (B',C',A')     [] by fol H2 - ReachLemma reachableInvariant oriented_areaSymmetry;\n      move (Y,B',C') (A',B',C')     [] by fol - Distinct CorrectFinalPoint moveSymmetry;\n      fol YB'C' - 2Correct reachableN_CLAUSES LE_SUC_LT;\n    end;\n ";
|miz});;

let NOTENOUGH_4 = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/inverse_bug_puzzle_read.ml:456:4:NOTENOUGH_4:0" {miz|?(p0:real^2#real^2#real^2) (p4:real^2#real^2#real^2).
    (oriented_area:real^2#real^2#real^2->real)
    (p0:real^2#real^2#real^2) =
    (oriented_area:real^2#real^2#real^2->real)
    (p4:real^2#real^2#real^2) /\
    ~(reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
     (p0:real^2#real^2#real^2)
     (p4:real^2#real^2#real^2)
     4 [1] by StringToTactic "\n    consider p0 p4 such that\n    p0:triple = vector [&0;&0],vector [&0;&1],vector [&1;&0]  /\\ \n    p4:triple = vector [&1;&1],vector [&1;&2],vector [&2;&1]     [p04Def] by\n    fol;\n    oriented_area p0 = oriented_area p4     [equal_areas]\n    proof     rewrite - oriented_area;     VEC2_TAC;     qed;\n    ~reachableN p0 p4 4     []\n    proof\n      rewrite p04Def reachableN_Four NOT_EXISTS_THM FORALL_PAIR_THM move COLLINEAR_3_2Dzero FORALL_VECTOR_2;\n      VEC2_TAC;\n    qed;\n    fol - equal_areas;\n ";
|miz});;

let FiveMovesOrLess_STRONG = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/inverse_bug_puzzle_read.ml:475:4:FiveMovesOrLess_STRONG:0" {miz|!(A:real^2) (B:real^2) (C:real^2) (A':real^2) (B':real^2) (C':real^2).
    (oriented_area:real^2#real^2#real^2->real)
    ((A:real^2),(B:real^2),(C:real^2)) =
    (oriented_area:real^2#real^2#real^2->real)
    ((A':real^2),(B':real^2),(C':real^2))
    ==> (?(n:num).
             (n:num) <= 5 /\
             (reachableN:real^2#real^2#real^2->real^2#real^2#real^2->num->bool)
             ((A:real^2),(B:real^2),(C:real^2))
             ((A':real^2),(B':real^2),(C':real^2))
             (n:num)) [1] by StringToTactic "\n    intro_TAC !A B C A' B' C', H1;\n    (!X Y:real^2. collinear {X,Y,Y}) /\\ \n    (!A B A'. move (A,B,B) (A',B,B))  /\\ \n    !A B C B'. (collinear {A,B,C} /\\  collinear {A,B',C}  ==>\n    move (A,B,C) (A,B',C))     [EZcollinear]\n    proof     rewrite move COLLINEAR_3_2D;     VEC2_TAC;     qed;\n    case_split ABCncol | ABCcol     by fol ;\n    suppose ~collinear {A,B,C};\n      fol - H1 FiveMovesOrLess;\n    end;\n    suppose collinear {A,B,C};\n      collinear {A',B',C'}     [A'B'C'col] by fol - H1 ORIENTED_AREA_COLLINEAR_CONG;\n      consider P1 P2 P3 P4 such that\n      P1 = A,C,C  /\\   P2 = B',C,C  /\\   P3 = B',B',C  /\\   P4 = B',B',C'     [P1234exist] by fol;\n      move (A,B,C) P1  /\\   move P1 P2  /\\   move P2 P3  /\\   move P3 P4  /\\ \n      move P4 (A',B',C')     [] by fol ABCcol A'B'C'col EZcollinear P1234exist\n      collinearSymmetry moveSymmetry;\n      fol -  reachableN_Five LE_REFL;\n    end;\n ";
|miz});;


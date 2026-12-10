(* ========================================================================= *)
(*            HOL Light Hilbert geometry axiomatic proofs                    *)
(*                                                                           *)
(*                (c) Copyright, Bill Richter 2013                           *)
(*          Distributed under the same license as HOL Light                  *)
(*                                                                           *)
(* High school students can learn rigorous axiomatic geometry proofs, as in  *)
(* http://www.math.northwestern.edu/~richter/hilbert.pdf, using Hilbert's    *)
(* axioms, and code up readable formal proofs like these here. Thanks to the *)
(* Mizar folks for their influential language, Freek Wiedijk for his dialect *)
(* miz3 of HOL Light, John Harrison for explaining how to port Mizar code to *)
(* miz3 and writing the first 100+ lines of code here, the hol-info list for *)
(* explaining features of HOL, and Benjamin Kordesh for carefully reading    *)
(* much of the paper and the code.  Formal proofs are given for the first 7  *)
(* sections of the paper, the results cited there from Greenberg's book, and *)
(* most of Euclid's book I propositions up to Proposition I.29, following    *)
(* Hartshorne, whose book seems the most exciting axiomatic geometry text.   *)
(* A proof assistant is an invaluable tool to help read it, as Hartshorne's  *)
(* proofs are often sketchy and even have gaps.                              *)
(*                                                                           *)
(* M. Greenberg, Euclidean and non-Euclidean geometries, Freeman, 1974.      *)
(* R. Hartshorne, Geometry, Euclid and Beyond, UTM series, Springer, 2000.   *)
(* ========================================================================= *)

needs "RichterHilbertAxiomGeometry/readable.ml";;

new_type("point", 0);;
NewConstant("Between", `:point->point->point->bool`);;
NewConstant("Line", `:(point->bool)->bool`);;
NewConstant("≡", `:(point->bool)->(point->bool)->bool`);;

ParseAsInfix("≅", (12, "right"));;
ParseAsInfix("same_side", (12, "right"));;
ParseAsInfix("≡", (12, "right"));;
ParseAsInfix("<__", (12, "right"));;
ParseAsInfix("<_ang", (12, "right"));;
ParseAsInfix("suppl", (12, "right"));;
ParseAsInfix("∉", (11, "right"));;
ParseAsInfix("∥", (12, "right"));;

let NOTIN = NewDefinition `;
  ∀a l. a ∉ l ⇔ ¬(a ∈ l)`;;

let INTER_TENSOR = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:44:4:INTER_TENSOR:0" {miz|!(s:?143483->bool) (s':?143483->bool) (t:?143483->bool) (t':?143483->bool).
    (s:?143483->bool) SUBSET (s':?143483->bool) /\
    (t:?143483->bool) SUBSET (t':?143483->bool)
    ==> (s:?143483->bool) INTER (t:?143483->bool) SUBSET
        (s':?143483->bool) INTER (t':?143483->bool) [1] by StepToTactic " set";
|miz});;

let Interval_DEF = NewDefinition `;
  ∀A B. Open (A, B) = {X | Between A X B}`;;

let Collinear_DEF = NewDefinition `;
  Collinear A B C  ⇔
  ∃l. Line l ∧ A ∈ l ∧ B ∈ l ∧ C ∈ l`;;

let SameSide_DEF = NewDefinition `;
  A,B same_side l  ⇔
  Line l ∧ ¬ ∃X.  X ∈ l  ∧  X ∈ Open (A, B)`;;

let Ray_DEF = NewDefinition `;
  ∀A B. ray A B = {X | ¬(A = B) ∧ Collinear A B X ∧ A ∉ Open (X, B)}`;;

let Ordered_DEF = NewDefinition `;
  ordered A B C D  ⇔
  B ∈ Open (A, C) ∧ B ∈ Open (A, D) ∧ C ∈ Open (A, D) ∧ C ∈ Open (B, D)`;;

let InteriorAngle_DEF = NewDefinition `;
  ∀A O B.  int_angle A O B =
    {P | ¬Collinear A O B ∧ ∃a b.
               Line a ∧ O ∈ a ∧ A ∈ a ∧ Line b ∧ O ∈ b ∧ B ∈ b ∧
               P ∉ a ∧ P ∉ b ∧ P,B same_side a ∧ P,A same_side b}`;;

let InteriorTriangle_DEF = NewDefinition `;
  ∀A B C.  int_triangle A B C =
    {P | P ∈ int_angle A B C  ∧
         P ∈ int_angle B C A  ∧
         P ∈ int_angle C A B}`;;

let Tetralateral_DEF = NewDefinition `;
  Tetralateral A B C D  ⇔
  ¬(A = B) ∧ ¬(A = C) ∧ ¬(A = D) ∧ ¬(B = C) ∧ ¬(B = D) ∧ ¬(C = D) ∧
  ¬Collinear A B C ∧ ¬Collinear B C D ∧ ¬Collinear C D A ∧ ¬Collinear D A B`;;

let Quadrilateral_DEF = NewDefinition `;
  Quadrilateral A B C D  ⇔
  Tetralateral A B C D ∧
  Open (A, B) ∩ Open (C, D) = ∅ ∧
  Open (B, C) ∩ Open (D, A) = ∅`;;

let ConvexQuad_DEF = NewDefinition `;
  ConvexQuadrilateral A B C D  ⇔
  Quadrilateral A B C D ∧
  A ∈ int_angle B C D ∧ B ∈ int_angle C D A ∧ C ∈ int_angle D A B ∧ D ∈ int_angle A B C`;;

let Segment_DEF = NewDefinition `;
  seg A B = {A, B} ∪ Open (A, B)`;;

let SEGMENT = NewDefinition `;
  Segment s  ⇔  ∃A B. s = seg A B ∧ ¬(A = B)`;;

let SegmentOrdering_DEF = NewDefinition `;
  s <__ t   ⇔
  Segment s ∧
  ∃C D X. t = seg C D ∧ X ∈ Open (C, D) ∧ s ≡ seg C X`;;

let Angle_DEF = NewDefinition `;
  ∡ A O B = ray O A ∪ ray O B`;;

let ANGLE = NewDefinition `;
  Angle α  ⇔  ∃A O B. α = ∡ A O B ∧ ¬Collinear A O B`;;

let AngleOrdering_DEF = NewDefinition `;
  α <_ang β  ⇔
  Angle α ∧
  ∃A O B G. ¬Collinear A O B  ∧  β = ∡ A O B ∧
             G ∈ int_angle A O B  ∧  α ≡ ∡ A O G`;;

let RAY = NewDefinition `;
  Ray r  ⇔  ∃O A. ¬(O = A) ∧ r = ray O A`;;

let TriangleCong_DEF = NewDefinition `;
  ∀A B C A' B' C'. (A, B, C) ≅ (A', B', C')  ⇔
  ¬Collinear A B C ∧ ¬Collinear A' B' C' ∧
  seg A B ≡ seg A' B' ∧ seg A C ≡ seg A' C' ∧ seg B C ≡ seg B' C' ∧
  ∡ A B C ≡ ∡ A' B' C' ∧
  ∡ B C A ≡ ∡ B' C' A' ∧
  ∡ C A B ≡ ∡ C' A' B'`;;

let SupplementaryAngles_DEF = NewDefinition `;
  ∀α β. α suppl β   ⇔
  ∃A O B A'. ¬Collinear A O B  ∧  O ∈ Open (A, A')  ∧  α = ∡ A O B  ∧  β = ∡ B O A'`;;

let RightAngle_DEF = NewDefinition `;
  ∀α. Right α  ⇔  ∃β. α suppl β ∧ α ≡ β`;;

let PlaneComplement_DEF = NewDefinition `;
  ∀α. complement α = {P | P ∉ α}`;;

let CONVEX = NewDefinition `;
  Convex α  ⇔  ∀A B. A ∈ α ∧ B ∈ α  ⇒ Open (A, B) ⊂ α`;;

let PARALLEL = NewDefinition `;
  ∀l k. l ∥ k   ⇔
  Line l ∧ Line k ∧ l ∩ k = ∅`;;

let Parallelogram_DEF = NewDefinition `;
  ∀A B C D. Parallelogram A B C D  ⇔
  Quadrilateral A B C D ∧ ∃a b c d.
  Line a ∧ A ∈ a ∧ B ∈ a ∧
  Line b ∧ B ∈ b ∧ C ∈ b ∧
  Line c  ∧ C ∈ c ∧ D ∈ d ∧
  Line d ∧ D ∈ d ∧ A ∈ d ∧
  a ∥ c  ∧  b ∥ d`;;

let InteriorCircle_DEF = NewDefinition `;
  ∀O R.  int_circle O R = {P | ¬(O = R) ∧ (P = O  ∨  seg O P <__ seg O R)}
`;;


(* ------------------------------------------------------------------------- *)
(* Hilbert's geometry axioms, except the parallel axiom P, defined later.    *)
(* ------------------------------------------------------------------------- *)

let I1 = NewAxiom
  `;∀A B.  ¬(A = B) ⇒ ∃! l. Line l ∧  A ∈ l ∧ B ∈ l`;;

let I2 = NewAxiom
  `;∀l. Line l  ⇒  ∃A B. A ∈ l ∧ B ∈ l ∧ ¬(A = B)`;;

let I3 = NewAxiom
  `;∃A B C. ¬(A = B) ∧ ¬(A = C) ∧ ¬(B = C) ∧
                             ¬Collinear A B C`;;

let B1 = NewAxiom
  `;∀A B C. Between A B C ⇒ ¬(A = B) ∧ ¬(A = C) ∧ ¬(B = C) ∧
            Between C B A ∧ Collinear A B C`;;

let B2 = NewAxiom
  `;∀A B. ¬(A = B) ⇒ ∃C. Between A B C`;;

let B3 = NewAxiom
  `;∀A B C. ¬(A = B) ∧ ¬(A = C) ∧ ¬(B = C) ∧ Collinear A B C
    ⇒ (Between A B C ∨ Between B C A ∨ Between C A B) ∧
        ¬(Between A B C ∧ Between B C A) ∧
        ¬(Between A B C ∧ Between C A B) ∧
        ¬(Between B C A ∧ Between C A B)`;;

let B4 = NewAxiom
  `;∀l A B C. Line l ∧ ¬Collinear A B C ∧
   A ∉ l ∧ B ∉ l ∧ C ∉ l ∧
   (∃X. X ∈ l ∧ Between A X C) ⇒
   (∃Y. Y ∈ l ∧ Between A Y B) ∨ (∃Y. Y ∈ l ∧ Between B Y C)`;;

let C1 = NewAxiom
  `;∀s O Z. Segment s ∧ ¬(O = Z)  ⇒
   ∃! P. P ∈ ray O Z ━ {O}  ∧  seg O P ≡ s`;;

let C2Reflexive = NewAxiom
  `;Segment s  ⇒  s ≡ s`;;

let C2Symmetric = NewAxiom
  `;Segment s ∧ Segment t ∧ s ≡ t  ⇒  t ≡ s`;;

let C2Transitive = NewAxiom
  `;Segment s ∧ Segment t ∧ Segment u ∧
   s ≡ t ∧ t ≡ u ⇒  s ≡ u`;;

let C3 = NewAxiom
  `;∀A B C A' B' C'.  B ∈ Open (A, C) ∧ B' ∈ Open (A', C') ∧
  seg A B ≡ seg A' B' ∧ seg B C ≡ seg B' C'  ⇒
  seg A C ≡ seg A' C'`;;

let C4 = NewAxiom
 `;∀α O A l Y. Angle α ∧ ¬(O = A) ∧ Line l ∧ O ∈ l ∧ A ∈ l ∧ Y ∉ l
    ⇒ ∃! r. Ray r  ∧  ∃B. ¬(O = B)  ∧  r = ray O B  ∧
          B ∉ l  ∧  B,Y same_side l  ∧  ∡ A O B ≡ α`;;

let C5Reflexive = NewAxiom
  `;Angle α  ⇒  α ≡ α`;;

let C5Symmetric = NewAxiom
  `;Angle α ∧ Angle β ∧ α ≡ β  ⇒  β ≡ α`;;

let C5Transitive = NewAxiom
  `;Angle α ∧ Angle β ∧ Angle γ ∧
   α ≡ β ∧ β ≡ γ ⇒  α ≡ γ`;;

let C6 = NewAxiom
  `;∀A B C A' B' C'. ¬Collinear A B C ∧ ¬Collinear A' B' C' ∧
   seg B A ≡ seg B' A' ∧ seg B C ≡ seg B' C' ∧ ∡ A B C ≡ ∡ A' B' C'
   ⇒ ∡ B C A ≡ ∡ B' C' A'`;;


(* ----------------------------------------------------------------- *)
(* Theorems.                                                         *)
(* ----------------------------------------------------------------- *)

let IN_Interval = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:237:4:IN_Interval:0" {miz|!(A:point) (B:point) (X:point).
    ((X:point) IN
     (Open:point#point->point->bool) ((A:point),(B:point))) =
    (Between:point->point->point->bool) (A:point) (X:point) (B:point) [1] by StepToTactic " rewrite Interval_DEF IN_ELIM_THM";
|miz});;

let IN_Ray = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:241:4:IN_Ray:0" {miz|!(A:point) (B:point) (X:point).
    ((X:point) IN (ray:point->point->point->bool) (A:point) (B:point)) =
    (~((A:point) = (B:point)) /\
     (Collinear:point->point->point->bool) (A:point) (B:point)
     (X:point) /\
     (A:point) NOTIN
     (Open:point#point->point->bool) ((X:point),(B:point))) [1] by StepToTactic " rewrite Ray_DEF IN_ELIM_THM";
|miz});;

let IN_InteriorAngle = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:245:4:IN_InteriorAngle:0" {miz|!(A:point) (O:point) (B:point) (P:point).
    ((P:point) IN
     (int_angle:point->point->point->point->bool) (A:point) (O:point)
     (B:point)) =
    (~(Collinear:point->point->point->bool) (A:point) (O:point)
      (B:point) /\
     (?(a:point->bool) (b:point->bool).
          (Line:(point->bool)->bool) (a:point->bool) /\
          (O:point) IN (a:point->bool) /\
          (A:point) IN (a:point->bool) /\
          (Line:(point->bool)->bool) (b:point->bool) /\
          (O:point) IN (b:point->bool) /\
          (B:point) IN (b:point->bool) /\
          (P:point) NOTIN (a:point->bool) /\
          (P:point) NOTIN (b:point->bool) /\
          (P:point),(B:point) same_side (a:point->bool) /\
          (P:point),(A:point) same_side (b:point->bool))) [1] by StepToTactic " rewrite InteriorAngle_DEF IN_ELIM_THM";
|miz});;

let IN_InteriorTriangle = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:252:4:IN_InteriorTriangle:0" {miz|!(A:point) (B:point) (C:point) (P:point).
    ((P:point) IN
     (int_triangle:point->point->point->point->bool) (A:point)
     (B:point)
     (C:point)) =
    ((P:point) IN
     (int_angle:point->point->point->point->bool) (A:point) (B:point)
     (C:point) /\
     (P:point) IN
     (int_angle:point->point->point->point->bool) (B:point) (C:point)
     (A:point) /\
     (P:point) IN
     (int_angle:point->point->point->point->bool) (C:point) (A:point)
     (B:point)) [1] by StepToTactic " rewrite InteriorTriangle_DEF IN_ELIM_THM";
|miz});;

let IN_PlaneComplement = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:257:4:IN_PlaneComplement:0" {miz|!(alpha:?145472->bool) (P:?145472).
    ((P:?145472) IN
     (complement:(?145472->bool)->?145472->bool) (alpha:?145472->bool)) =
    ((P:?145472) NOTIN (alpha:?145472->bool)) [1] by StepToTactic " rewrite PlaneComplement_DEF IN_ELIM_THM";
|miz});;

let IN_InteriorCircle = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:261:4:IN_InteriorCircle:0" {miz|!(O:point) (R:point) (P:point).
    ((P:point) IN
     (int_circle:point->point->point->bool) (O:point) (R:point)) =
    (~((O:point) = (R:point)) /\
     ((P:point) = (O:point) \/
      (seg:point->point->point->bool) (O:point) (P:point) <__
      (seg:point->point->point->bool) (O:point) (R:point))) [1] by StepToTactic " rewrite InteriorCircle_DEF IN_ELIM_THM";
|miz});;

let B1' = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:266:4:B1':0" {miz|!(A:point) (B:point) (C:point).
    (B:point) IN (Open:point#point->point->bool) ((A:point),(C:point))
    ==> ~((A:point) = (B:point)) /\
        ~((A:point) = (C:point)) /\
        ~((B:point) = (C:point)) /\
        (B:point) IN
        (Open:point#point->point->bool) ((C:point),(A:point)) /\
        (Collinear:point->point->point->bool) (A:point) (B:point)
        (C:point) [1] by StepToTactic " fol IN_Interval B1";
|miz});;

let B2' = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:271:4:B2':0" {miz|!(A:point) (B:point).
    ~((A:point) = (B:point))
    ==> (?(C:point).
             (B:point) IN
             (Open:point#point->point->bool) ((A:point),(C:point))) [1] by StepToTactic " fol IN_Interval B2";
|miz});;

let B3' = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:275:4:B3':0" {miz|!(A:point) (B:point) (C:point).
    ~((A:point) = (B:point)) /\
    ~((A:point) = (C:point)) /\
    ~((B:point) = (C:point)) /\
    (Collinear:point->point->point->bool) (A:point) (B:point) (C:point)
    ==> ((B:point) IN
         (Open:point#point->point->bool) ((A:point),(C:point)) \/
         (C:point) IN
         (Open:point#point->point->bool) ((B:point),(A:point)) \/
         (A:point) IN
         (Open:point#point->point->bool) ((C:point),(B:point))) /\
        ~((B:point) IN
          (Open:point#point->point->bool) ((A:point),(C:point)) /\
          (C:point) IN
          (Open:point#point->point->bool) ((B:point),(A:point))) /\
        ~((B:point) IN
          (Open:point#point->point->bool) ((A:point),(C:point)) /\
          (A:point) IN
          (Open:point#point->point->bool) ((C:point),(B:point))) /\
        ~((C:point) IN
          (Open:point#point->point->bool) ((B:point),(A:point)) /\
          (A:point) IN
          (Open:point#point->point->bool) ((C:point),(B:point))) [1] by StepToTactic " fol IN_Interval B3";
|miz});;

let B4' = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:283:4:B4':0" {miz|!(l:point->bool) (A:point) (B:point) (C:point).
    (Line:(point->bool)->bool) (l:point->bool) /\
    ~(Collinear:point->point->point->bool) (A:point) (B:point)
     (C:point) /\
    (A:point) NOTIN (l:point->bool) /\
    (B:point) NOTIN (l:point->bool) /\
    (C:point) NOTIN (l:point->bool) /\
    (?(X:point).
         (X:point) IN (l:point->bool) /\
         (X:point) IN
         (Open:point#point->point->bool) ((A:point),(C:point)))
    ==> (?(Y:point).
             (Y:point) IN (l:point->bool) /\
             (Y:point) IN
             (Open:point#point->point->bool) ((A:point),(B:point))) \/
        (?(Y:point).
             (Y:point) IN (l:point->bool) /\
             (Y:point) IN
             (Open:point#point->point->bool) ((B:point),(C:point))) [1] by StepToTactic " rewrite IN_Interval B4";
|miz});;

let B4'' = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:290:4:B4'':0" {miz|!(l:point->bool) (A:point) (B:point) (C:point).
    (Line:(point->bool)->bool) (l:point->bool) /\
    ~(Collinear:point->point->point->bool) (A:point) (B:point)
     (C:point) /\
    (A:point) NOTIN (l:point->bool) /\
    (B:point) NOTIN (l:point->bool) /\
    (C:point) NOTIN (l:point->bool) /\
    (A:point),(B:point) same_side (l:point->bool) /\
    (B:point),(C:point) same_side (l:point->bool)
    ==> (A:point),(C:point) same_side (l:point->bool) [1] by StringToTactic "\n    rewrite SameSide_DEF;\n    fol B4';\n ";
|miz});;

let DisjointOneNotOther = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:300:4:DisjointOneNotOther:0" {miz|!(l:A->bool) (m:A->bool).
    (!(x:A). (x:A) IN (m:A->bool) ==> (x:A) NOTIN (l:A->bool)) =
    (l:A->bool) INTER (m:A->bool) =
    {} [1] by StepToTactic " fol NOTIN IN_INTER MEMBER_NOT_EMPTY";
|miz});;

let EquivIntersectionHelp = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:304:4:EquivIntersectionHelp:0" {miz|!(e:A) (x:A) (l:A->bool) (m:A->bool).
    ((l:A->bool) INTER (m:A->bool) = {(x:A)} \/
     (m:A->bool) INTER (l:A->bool) = {(x:A)}) /\
    (e:A) IN (m:A->bool) DIFF {(x:A)}
    ==> (e:A) NOTIN (l:A->bool) [1] by StepToTactic " fol NOTIN IN_INTER IN_SING IN_DIFF";
|miz});;

let CollinearSymmetry = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:309:4:CollinearSymmetry:0" {miz|!(A:point) (B:point) (C:point).
    (Collinear:point->point->point->bool) (A:point) (B:point) (C:point)
    ==> (Collinear:point->point->point->bool) (A:point) (C:point)
        (B:point) /\
        (Collinear:point->point->point->bool) (B:point) (A:point)
        (C:point) /\
        (Collinear:point->point->point->bool) (B:point) (C:point)
        (A:point) /\
        (Collinear:point->point->point->bool) (C:point) (A:point)
        (B:point) /\
        (Collinear:point->point->point->bool) (C:point) (B:point)
        (A:point) [1] by StringToTactic "\n    intro_TAC !A B C, H1;\n    consider l such that\n    Line l /\\  A IN l /\\  B IN l /\\  C IN l     [l_line] by fol H1 Collinear_DEF;\n    fol - Collinear_DEF;\n ";
|miz});;

let ExistsNewPointOnLine = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:322:4:ExistsNewPointOnLine:0" {miz|parameter l be point->bool;
!(P:point).
    (Line:(point->bool)->bool) (l:point->bool) /\
    (P:point) IN (l:point->bool)
    ==> (?(Q:point).
             (Q:point) IN (l:point->bool) /\ ~((P:point) = (Q:point))) [1] by StringToTactic "\n    intro_TAC !P, H1;\n    consider A B such that\n    A IN l /\\  B IN l /\\  ~(A = B)     [l_line] by fol H1 I2;\n    fol - l_line;\n ";
|miz});;

let ExistsPointOffLine = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:333:4:ExistsPointOffLine:0" {miz|!(l:point->bool).
    (Line:(point->bool)->bool) (l:point->bool)
    ==> (?(Q:point). (Q:point) NOTIN (l:point->bool)) [1] by StringToTactic "\n    intro_TAC !l, H1;\n    consider A B C such that\n    ~(A = B) /\\  ~(A = C) /\\  ~(B = C) /\\  ~Collinear A B C     [Distinct] by fol I3;\n    assume (A IN l) /\\  (B IN l) /\\  (C IN l)     [all_on] by fol NOTIN;\n    Collinear A B C     [] by fol H1 - Collinear_DEF;\n    fol - Distinct;\n ";
|miz});;

let BetweenLinear = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:346:4:BetweenLinear:0" {miz|!(A:point) (B:point) (C:point) (m:point->bool).
    (Line:(point->bool)->bool) (m:point->bool) /\
    (A:point) IN (m:point->bool) /\
    (C:point) IN (m:point->bool) /\
    ((B:point) IN (Open:point#point->point->bool) ((A:point),(C:point)) \/
     (C:point) IN (Open:point#point->point->bool) ((B:point),(A:point)) \/
     (A:point) IN (Open:point#point->point->bool) ((C:point),(B:point)))
    ==> (B:point) IN (m:point->bool) [1] by StringToTactic "\n    intro_TAC !A B C m, H1m H1A H1C H2;\n    ~(A = C) /\\ \n    (Collinear A B C \\/ Collinear B C A \\/ Collinear C A B)     [X1] by fol H2 B1';\n    consider l such that\n    Line l /\\  A IN l /\\  B IN l /\\  C IN l     [X2] by fol - Collinear_DEF;\n    l = m     [] by fol X1 - H2 H1m H1A H1C I1;\n    fol - X2;\n ";
|miz});;

let CollinearLinear = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:361:4:CollinearLinear:0" {miz|!(A:point) (B:point) (C:point) (m:point->bool).
    (Line:(point->bool)->bool) (m:point->bool) /\
    (A:point) IN (m:point->bool) /\
    (C:point) IN (m:point->bool) /\
    ((Collinear:point->point->point->bool) (A:point) (B:point)
     (C:point) \/
     (Collinear:point->point->point->bool) (B:point) (C:point)
     (A:point) \/
     (Collinear:point->point->point->bool) (C:point) (A:point)
     (B:point)) /\
    ~((A:point) = (C:point))
    ==> (B:point) IN (m:point->bool) [1] by StringToTactic "\n    intro_TAC !A B C m, H1m H1A H1C H2 H3;\n    consider l such that\n    Line l /\\  A IN l /\\  B IN l /\\  C IN l     [X1] by fol H2 Collinear_DEF;\n    l = m     [] by fol H3 - H1m H1A H1C I1;\n    fol - X1;\n ";
|miz});;

let NonCollinearImpliesDistinct = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:375:4:NonCollinearImpliesDistinct:0" {miz|!(A:point) (B:point) (C:point).
    ~(Collinear:point->point->point->bool) (A:point) (B:point)
     (C:point)
    ==> ~((A:point) = (B:point)) /\
        ~((A:point) = (C:point)) /\
        ~((B:point) = (C:point)) [1] by StringToTactic "\n    intro_TAC !A B C, H1;\n    assume A = B /\\  B = C     [equal] by fol H1 I1 Collinear_DEF;\n    consider Q such that\n    ~(Q = A)     [notQA] by fol I3;\n    fol - equal H1 I1 Collinear_DEF;\n ";
|miz});;

let NonCollinearRaa = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:387:4:NonCollinearRaa:0" {miz|!(A:point) (B:point) (C:point) (l:point->bool).
    ~((A:point) = (C:point))
    ==> (Line:(point->bool)->bool) (l:point->bool) /\
        (A:point) IN (l:point->bool) /\
        (C:point) IN (l:point->bool)
    ==> (B:point) NOTIN (l:point->bool)
    ==> ~(Collinear:point->point->point->bool) (A:point) (B:point)
         (C:point) [1] by StringToTactic "\n    intro_TAC !A B C l, Distinct, l_line, notBl;\n    assume Collinear A B C     [ANCcol] by fol;\n    consider m such that Line m /\\  A IN m /\\  B IN m /\\  C IN m     [m_line] by fol - Collinear_DEF;\n    m = l     [] by fol - l_line Distinct I1;\n    B IN l     [] by fol m_line -;\n    fol - notBl NOTIN;\n ";
|miz});;

let TwoSidesTriangle1Intersection = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:401:4:TwoSidesTriangle1Intersection:0" {miz|!(A:point) (B:point) (C:point) (Y:point).
    ~(Collinear:point->point->point->bool) (A:point) (B:point)
     (C:point) /\
    (Collinear:point->point->point->bool) (B:point) (C:point) (Y:point) /\
    (Collinear:point->point->point->bool) (A:point) (C:point) (Y:point)
    ==> (Y:point) = (C:point) [1] by StringToTactic "\n    intro_TAC !A B C Y, ABCcol BCYcol ACYcol;\n    assume ~(C = Y)     [notCY] by fol;\n    consider l such that\n    Line l /\\  C IN l /\\  Y IN l     [l_line] by fol - I1;\n    B IN l /\\  A IN l     [] by fol - BCYcol ACYcol Collinear_DEF notCY I1;\n    fol - l_line Collinear_DEF ABCcol;\n ";
|miz});;

let OriginInRay = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:415:4:OriginInRay:0" {miz|!(O:point) (Q:point).
    ~((Q:point) = (O:point))
    ==> (O:point) IN
        (ray:point->point->point->bool) (O:point) (Q:point) [1] by StringToTactic "\n    intro_TAC !O Q, H1;\n    O NOTIN Open (O, Q)     [OOQ] by fol B1' NOTIN;\n    Collinear O Q O     [] by fol H1 I1 Collinear_DEF;\n    fol H1 - OOQ IN_Ray;\n ";
|miz});;

let EndpointInRay = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:426:4:EndpointInRay:0" {miz|!(O:point) (Q:point).
    ~((Q:point) = (O:point))
    ==> (Q:point) IN
        (ray:point->point->point->bool) (O:point) (Q:point) [1] by StringToTactic "\n    intro_TAC !O Q, H1;\n    O NOTIN Open (Q, Q)     [notOQQ] by fol B1' NOTIN;\n    Collinear O Q Q     [] by fol H1 I1 Collinear_DEF;\n    fol H1 - notOQQ IN_Ray;\n ";
|miz});;

let I1Uniqueness = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:437:4:I1Uniqueness:0" {miz|!(X:point) (l:point->bool) (m:point->bool).
    (Line:(point->bool)->bool) (l:point->bool) /\
    (Line:(point->bool)->bool) (m:point->bool) /\
    ~((l:point->bool) = (m:point->bool)) /\
    (X:point) IN (l:point->bool) /\
    (X:point) IN (m:point->bool)
    ==> (l:point->bool) INTER (m:point->bool) = {(X:point)} [1] by StringToTactic "\n    intro_TAC !X l m, H0l H0m H1 H2l H2m;\n    assume ~(l INTER m = {X})     [H3] by fol;\n    consider A such that\n    A IN l INTER m  /\\  ~(A = X)     [X1] by fol H2l H2m IN_INTER H3 EXTENSION IN_SING;\n    fol H0l H0m H2l H2m IN_INTER X1 I1 H1;\n ";
|miz});;

let DisjointLinesImplySameSide = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:450:4:DisjointLinesImplySameSide:0" {miz|!(l:point->bool) (m:point->bool) (A:point) (B:point).
    (Line:(point->bool)->bool) (l:point->bool) /\
    (Line:(point->bool)->bool) (m:point->bool) /\
    (A:point) IN (m:point->bool) /\
    (B:point) IN (m:point->bool) /\
    (l:point->bool) INTER (m:point->bool) = {}
    ==> (A:point),(B:point) same_side (l:point->bool) [1] by StringToTactic "\n    intro_TAC !l m A B, l_line m_line Am Bm lm0;\n      l INTER Open (A,B) = {}     [] by fol Am Bm m_line BetweenLinear SUBSET lm0 SUBSET_REFL INTER_TENSOR SUBSET_EMPTY;\n      fol l_line - SameSide_DEF SUBSET IN_INTER MEMBER_NOT_EMPTY;\n ";
|miz});;

let EquivIntersection = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:460:4:EquivIntersection:0" {miz|!(A:point) (B:point) (X:point) (l:point->bool) (m:point->bool).
    (Line:(point->bool)->bool) (l:point->bool) /\
    (Line:(point->bool)->bool) (m:point->bool) /\
    (l:point->bool) INTER (m:point->bool) = {(X:point)} /\
    (A:point) IN (m:point->bool) DIFF {(X:point)} /\
    (B:point) IN (m:point->bool) DIFF {(X:point)} /\
    (X:point) NOTIN
    (Open:point#point->point->bool) ((A:point),(B:point))
    ==> (A:point),(B:point) same_side (l:point->bool) [1] by StringToTactic "\n    intro_TAC !A B X l m, l_line m_line H1 H2l H2m H3;\n    Open (A, B) SUBSET m     [] by fol l_line m_line SUBSET_DIFF IN_DIFF IN_SING  H2l H2m BetweenLinear SUBSET;\n    l INTER Open (A, B) SUBSET {X}     [] by fol - H1 SUBSET_REFL INTER_TENSOR;\n    l INTER Open (A, B) SUBSET {}     [] by fol - SUBSET IN_SING IN_INTER H3 NOTIN;\n    fol l_line - SameSide_DEF SUBSET IN_INTER NOT_IN_EMPTY;\n ";
|miz});;

let RayLine = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:473:4:RayLine:0" {miz|!(O:point) (P:point) (l:point->bool).
    (Line:(point->bool)->bool) (l:point->bool) /\
    (O:point) IN (l:point->bool) /\
    (P:point) IN (l:point->bool)
    ==> (ray:point->point->point->bool) (O:point) (P:point) SUBSET
        (l:point->bool) [1] by StepToTactic " fol IN_Ray CollinearLinear SUBSET";
|miz});;

let RaySameSide = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:477:4:RaySameSide:0" {miz|!(l:point->bool) (O:point) (A:point) (P:point).
    (Line:(point->bool)->bool) (l:point->bool) /\
    (O:point) IN (l:point->bool) /\
    (A:point) NOTIN (l:point->bool) /\
    (P:point) IN
    (ray:point->point->point->bool) (O:point) (A:point) DIFF
    {(O:point)}
    ==> (P:point) NOTIN (l:point->bool) /\
        (P:point),(A:point) same_side (l:point->bool) [1] by StringToTactic "\n    intro_TAC !l O A P, l_line Ol notAl PrOA;\n    ~(O = A)     [notOA] by fol l_line Ol notAl NOTIN;\n    consider d such that\n    Line d /\\  O IN d /\\  A IN d     [d_line] by fol notOA I1;\n    ~(l = d)     [] by fol - notAl NOTIN;\n    l INTER d = {O}     [ldO] by fol l_line Ol d_line - I1Uniqueness;\n    A IN d DIFF {O}     [Ad_O] by fol d_line notOA IN_DIFF IN_SING;\n    ray O A SUBSET d     [] by fol d_line RayLine;\n    P IN d DIFF {O}     [Pd_O] by fol PrOA - SUBSET IN_DIFF IN_SING;\n    P NOTIN l     [notPl] by fol ldO - EquivIntersectionHelp;\n    O NOTIN Open (P, A)     [] by fol PrOA IN_DIFF IN_SING IN_Ray;\n    P,A same_side l     [] by fol l_line Ol d_line ldO Ad_O Pd_O - EquivIntersection;\n    fol notPl -;\n ";
|miz});;

let IntervalRayEZ = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:498:4:IntervalRayEZ:0" {miz|!(A:point) (B:point) (C:point).
    (B:point) IN (Open:point#point->point->bool) ((A:point),(C:point))
    ==> (B:point) IN
        (ray:point->point->point->bool) (A:point) (C:point) DIFF
        {(A:point)} /\
        (C:point) IN
        (ray:point->point->point->bool) (A:point) (B:point) DIFF
        {(A:point)} [1] by StringToTactic "\n    intro_TAC !A B C, H1;\n    ~(A = B) /\\  ~(A = C) /\\  ~(B = C) /\\  Collinear A B C     [ABC] by fol H1 B1';\n    A NOTIN Open (B, C)  /\\   A NOTIN Open (C, B)     [] by fol - H1 B3' B1' NOTIN;\n    fol ABC - CollinearSymmetry IN_Ray NOTIN IN_DIFF IN_SING;\n ";
|miz});;

let NoncollinearityExtendsToLine = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:509:4:NoncollinearityExtendsToLine:0" {miz|!(A:point) (O:point) (B:point) (X:point).
    ~(Collinear:point->point->point->bool) (A:point) (O:point)
     (B:point)
    ==> (Collinear:point->point->point->bool) (O:point) (B:point)
        (X:point) /\
        ~((X:point) = (O:point))
    ==> ~(Collinear:point->point->point->bool) (A:point) (O:point)
         (X:point) [1] by StringToTactic "\n    intro_TAC !A O B X, H1, H2;\n    ~(A = O) /\\  ~(A = B) /\\  ~(O = B)     [Distinct] by fol H1 NonCollinearImpliesDistinct;\n    consider b such that\n    Line b /\\  O IN b /\\  B IN b     [b_line] by fol Distinct I1;\n    A NOTIN b     [notAb] by fol b_line H1 Collinear_DEF NOTIN;\n    X IN b     [] by fol H2 b_line Distinct I1 Collinear_DEF;\n    fol b_line - H2 notAb I1 Collinear_DEF NOTIN;\n ";
|miz});;

let SameSideReflexive = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:524:4:SameSideReflexive:0" {miz|!(l:point->bool) (A:point).
    (Line:(point->bool)->bool) (l:point->bool) /\
    (A:point) NOTIN (l:point->bool)
    ==> (A:point),(A:point) same_side (l:point->bool) [1] by StepToTactic " fol B1' SameSide_DEF";
|miz});;

let SameSideSymmetric = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:528:4:SameSideSymmetric:0" {miz|!(l:point->bool) (A:point) (B:point).
    (Line:(point->bool)->bool) (l:point->bool) /\
    (A:point) NOTIN (l:point->bool) /\
    (B:point) NOTIN (l:point->bool)
    ==> (A:point),(B:point) same_side (l:point->bool)
    ==> (B:point),(A:point) same_side (l:point->bool) [1] by StepToTactic " fol SameSide_DEF B1'";
|miz});;

let SameSideTransitive = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:533:4:SameSideTransitive:0" {miz|!(l:point->bool) (A:point) (B:point) (C:point).
    (Line:(point->bool)->bool) (l:point->bool)
    ==> (A:point) NOTIN (l:point->bool) /\
        (B:point) NOTIN (l:point->bool) /\
        (C:point) NOTIN (l:point->bool)
    ==> (A:point),(B:point) same_side (l:point->bool)
    ==> (B:point),(C:point) same_side (l:point->bool)
    ==> (A:point),(C:point) same_side (l:point->bool) [1] by StringToTactic "\n    intro_TAC !l A B C, l_line, notABCl, Asim_lB, Bsim_lC;\n    assume Collinear A B C  /\\  ~(A = B) /\\  ~(A = C) /\\  ~(B = C)     [Distinct] by fol l_line notABCl Asim_lB Bsim_lC B4'' SameSideReflexive;\n    consider m such that\n    Line m /\\  A IN m /\\  C IN m     [m_line] by fol Distinct I1;\n    B IN m     [Bm] by fol - Distinct CollinearLinear;\n    assume ~(m INTER l = {})     [Intersect] by fol m_line l_line BetweenLinear SameSide_DEF IN_INTER NOT_IN_EMPTY;\n    consider X such that\n    X IN l /\\  X IN m     [Xlm] by fol - MEMBER_NOT_EMPTY IN_INTER;\n    Collinear A X B  /\\   Collinear B A C  /\\   Collinear A B C     [ABXcol] by fol m_line Bm - Collinear_DEF;\n    consider E such that\n    E IN l /\\  ~(E = X)     [El_X] by fol l_line Xlm ExistsNewPointOnLine;\n    ~Collinear E A X     [EAXncol] by fol l_line El_X Xlm notABCl I1 Collinear_DEF NOTIN;\n    consider B' such that\n    ~(B = E)  /\\   B IN Open (E, B')     [EBB'] by fol notABCl El_X NOTIN B2';\n    ~(B' = E) /\\  ~(B' = B) /\\  Collinear B E B'     [EBB'col] by fol - B1' CollinearSymmetry;\n    ~Collinear A B B'  /\\   ~Collinear B' B A  /\\   ~Collinear B' A B     [ABB'ncol] by fol EAXncol ABXcol Distinct - NoncollinearityExtendsToLine CollinearSymmetry;\n    ~Collinear B' B C /\\   ~Collinear B' A C /\\   ~Collinear A B' C     [AB'Cncol] by fol ABB'ncol ABXcol Distinct NoncollinearityExtendsToLine CollinearSymmetry;\n    B' IN ray E B DIFF {E}  /\\   B IN ray E B' DIFF {E}     [] by fol EBB' IntervalRayEZ;\n    B' NOTIN l  /\\   B',B same_side l  /\\   B,B' same_side l     [notB'l] by fol l_line El_X notABCl - RaySameSide;\n    A,B' same_side l /\\   B',C same_side l     [] by fol l_line ABB'ncol notABCl notB'l Asim_lB - AB'Cncol Bsim_lC B4'';\n    fol l_line AB'Cncol notABCl notB'l - B4'';\n ";
|miz});;

let ConverseCrossbar = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:562:4:ConverseCrossbar:0" {miz|!(O:point) (A:point) (B:point) (G:point).
    ~(Collinear:point->point->point->bool) (A:point) (O:point)
     (B:point) /\
    (G:point) IN (Open:point#point->point->bool) ((A:point),(B:point))
    ==> (G:point) IN
        (int_angle:point->point->point->point->bool) (A:point)
        (O:point)
        (B:point) [1] by StringToTactic "\n    intro_TAC !O A B G, H1 H2;\n    ~(A = O) /\\  ~(A = B) /\\  ~(O = B)     [Distinct] by fol H1 NonCollinearImpliesDistinct;\n    consider a such that\n    Line a /\\  O IN a /\\  A IN a     [a_line] by fol - I1;\n    consider b such that\n    Line b /\\  O IN b /\\  B IN b     [b_line] by fol Distinct I1;\n    consider l such that\n    Line l /\\  A IN l /\\  B IN l     [l_line] by fol Distinct I1;\n    B NOTIN a  /\\   A NOTIN b     [] by fol H1 a_line  b_line Collinear_DEF NOTIN;\n    ~(a = l)  /\\   ~(b = l)     [] by fol - l_line NOTIN;\n    a INTER l = {A}  /\\   b INTER l = {B}     [alA] by fol - a_line l_line b_line I1Uniqueness;\n    ~(A = G) /\\  ~(A = B) /\\  ~(G = B)     [AGB] by fol H2 B1';\n    A NOTIN Open (G, B)  /\\   B NOTIN Open (G, A)     [notGAB] by fol H2 B3' B1' NOTIN;\n    G IN l     [Gl] by fol l_line H2 BetweenLinear;\n    G NOTIN a  /\\   G NOTIN b     [notGa] by fol alA Gl AGB IN_DIFF IN_SING EquivIntersectionHelp;\n    G IN l DIFF {A} /\\  B IN l DIFF {A} /\\  G IN l DIFF {B} /\\  A IN l DIFF {B}      [] by fol Gl l_line AGB IN_DIFF IN_SING;\n    G,B same_side a  /\\   G,A same_side b     [] by fol a_line l_line alA - notGAB b_line EquivIntersection;\n    fol H1 a_line b_line notGa - IN_InteriorAngle;\n ";
|miz});;

let InteriorUse = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:587:4:InteriorUse:0" {miz|!(A:point) (O:point) (B:point) (P:point) (a:point->bool) (b:point->bool).
    (Line:(point->bool)->bool) (a:point->bool) /\
    (O:point) IN (a:point->bool) /\
    (A:point) IN (a:point->bool) /\
    (Line:(point->bool)->bool) (b:point->bool) /\
    (O:point) IN (b:point->bool) /\
    (B:point) IN (b:point->bool)
    ==> (P:point) IN
        (int_angle:point->point->point->point->bool) (A:point)
        (O:point)
        (B:point)
    ==> (P:point) NOTIN (a:point->bool) /\
        (P:point) NOTIN (b:point->bool) /\
        (P:point),(B:point) same_side (a:point->bool) /\
        (P:point),(A:point) same_side (b:point->bool) [1] by StringToTactic "\n    intro_TAC !A O B P a b, aOAbOB, P_AOB;\n    consider alpha beta such that ~Collinear A O B /\\ \n    Line alpha /\\  O IN alpha /\\  A IN alpha /\\ \n    Line beta /\\  O IN beta /\\ B IN beta /\\ \n    P NOTIN alpha /\\  P NOTIN beta /\\ \n    P,B same_side alpha /\\  P,A same_side beta     [exists] by fol P_AOB IN_InteriorAngle;\n    ~(A = O) /\\  ~(A = B) /\\  ~(O = B)     [] by fol - NonCollinearImpliesDistinct;\n    alpha = a /\\  beta = b     [] by fol - aOAbOB exists I1;\n    fol - exists;\n ";
|miz});;

let InteriorEZHelp = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:606:4:InteriorEZHelp:0" {miz|!(A:point) (O:point) (B:point) (P:point).
    (P:point) IN
    (int_angle:point->point->point->point->bool) (A:point) (O:point)
    (B:point)
    ==> ~((P:point) = (A:point)) /\
        ~((P:point) = (O:point)) /\
        ~((P:point) = (B:point)) /\
        ~(Collinear:point->point->point->bool) (A:point) (O:point)
         (P:point) [1] by StringToTactic "\n    intro_TAC !A O B P, P_AOB;\n    consider a b such that\n    ~Collinear A O B /\\ \n    Line a /\\  O IN a /\\  A IN a /\\ \n    Line b /\\  O IN b /\\ B IN b /\\ \n    P NOTIN a /\\  P NOTIN b     [def_int] by fol P_AOB IN_InteriorAngle;\n    ~(P = A) /\\  ~(P = O) /\\  ~(P = B)     [PnotAOB] by fol - NOTIN;\n    ~(A = O)     [] by fol def_int NonCollinearImpliesDistinct;\n    ~Collinear A O P     [] by fol def_int - NonCollinearRaa CollinearSymmetry;\n    fol PnotAOB -;\n ";
|miz});;

let InteriorAngleSymmetry = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:624:4:InteriorAngleSymmetry:0" {miz|!(A:point) (O:point) (B:point) (P:point).
    (P:point) IN
    (int_angle:point->point->point->point->bool) (A:point) (O:point)
    (B:point)
    ==> (P:point) IN
        (int_angle:point->point->point->point->bool) (B:point)
        (O:point)
        (A:point) [1] by StringToTactic "     rewrite IN_InteriorAngle;     fol CollinearSymmetry;    ";
|miz});;

let InteriorWellDefined = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:630:4:InteriorWellDefined:0" {miz|!(A:point) (O:point) (B:point) (X:point) (P:point).
    (P:point) IN
    (int_angle:point->point->point->point->bool) (A:point) (O:point)
    (B:point) /\
    (X:point) IN
    (ray:point->point->point->bool) (O:point) (B:point) DIFF
    {(O:point)}
    ==> (P:point) IN
        (int_angle:point->point->point->point->bool) (A:point)
        (O:point)
        (X:point) [1] by StringToTactic "\n    intro_TAC !A O B X P, H1 H2;\n    consider a b such that\n    ~Collinear A O B /\\ \n    Line a /\\  O IN a /\\  A IN a /\\  P NOTIN a     /\\      Line b /\\  O IN b /\\  B IN b /\\  P NOTIN b /\\ \n    P,B same_side a /\\  P,A same_side b     [def_int] by fol H1 IN_InteriorAngle;\n    ~(X = O) /\\  ~(O = B) /\\  Collinear O B X     [H2'] by fol H2 IN_Ray IN_DIFF IN_SING;\n    B NOTIN a     [notBa] by fol def_int Collinear_DEF NOTIN;\n    ~Collinear A O X     [AOXnoncol] by fol def_int H2' NoncollinearityExtendsToLine;\n    X IN b     [Xb] by fol def_int H2' CollinearLinear;\n    X NOTIN a  /\\   B,X same_side a     [] by fol def_int notBa H2 RaySameSide SameSideSymmetric;\n    P,X same_side a     [] by fol def_int - notBa SameSideTransitive;\n    fol AOXnoncol def_int Xb - IN_InteriorAngle;\n ";
|miz});;

let WholeRayInterior = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:649:4:WholeRayInterior:0" {miz|!(A:point) (O:point) (B:point) (X:point) (P:point).
    (X:point) IN
    (int_angle:point->point->point->point->bool) (A:point) (O:point)
    (B:point) /\
    (P:point) IN
    (ray:point->point->point->bool) (O:point) (X:point) DIFF
    {(O:point)}
    ==> (P:point) IN
        (int_angle:point->point->point->point->bool) (A:point)
        (O:point)
        (B:point) [1] by StringToTactic "\n    intro_TAC !A O B X P, XintAOB PrOX;\n    consider a b such that\n    ~Collinear A O B /\\ \n    Line a /\\  O IN a /\\  A IN a /\\  X NOTIN a   /\\    Line b /\\  O IN b /\\  B IN b /\\  X NOTIN b /\\ \n    X,B same_side a /\\  X,A same_side b     [def_int] by fol XintAOB IN_InteriorAngle;\n    P NOTIN a /\\  P,X same_side a /\\  P NOTIN b /\\  P,X same_side b     [Psim_abX] by fol def_int PrOX RaySameSide;\n    P,B same_side a  /\\  P,A same_side b     [] by fol - def_int Collinear_DEF SameSideTransitive NOTIN;\n       fol def_int Psim_abX - IN_InteriorAngle;\n ";
|miz});;

let AngleOrdering = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:664:4:AngleOrdering:0" {miz|!(O:point) (A:point) (P:point) (Q:point) (a:point->bool).
    ~((O:point) = (A:point))
    ==> (Line:(point->bool)->bool) (a:point->bool) /\
        (O:point) IN (a:point->bool) /\
        (A:point) IN (a:point->bool)
    ==> (P:point) NOTIN (a:point->bool) /\
        (Q:point) NOTIN (a:point->bool)
    ==> (P:point),(Q:point) same_side (a:point->bool)
    ==> ~(Collinear:point->point->point->bool) (P:point) (O:point)
         (Q:point)
    ==> (P:point) IN
        (int_angle:point->point->point->point->bool) (Q:point)
        (O:point)
        (A:point) \/
        (Q:point) IN
        (int_angle:point->point->point->point->bool) (P:point)
        (O:point)
        (A:point) [1] by StringToTactic "\n    intro_TAC !O A P Q a, H1, H2, H3, H4, H5;\n    ~(P = O) /\\  ~(P = Q) /\\  ~(O = Q)     [Distinct] by fol H5 NonCollinearImpliesDistinct;\n    consider q such that\n    Line q /\\  O IN q /\\  Q IN q     [q_line] by fol Distinct I1;\n    P NOTIN q     [notPq] by fol - H5 Collinear_DEF NOTIN;\n    assume ~(P IN int_angle Q O A)     [notPintQOA] by fol;\n    ~Collinear Q O A  /\\   ~Collinear P O A     [POAncol] by fol H1 H2 H3 I1 Collinear_DEF NOTIN;\n~(P,A same_side q)     [] by fol - H2 q_line H3 notPq H4 notPintQOA IN_InteriorAngle;\n    consider G such that\n    G IN q /\\  G IN Open (P, A)     [existG] by fol q_line - SameSide_DEF;\n    G IN int_angle P O A     [G_POA] by fol POAncol existG ConverseCrossbar;\n    G NOTIN a /\\  G,P same_side a /\\  ~(G = O)     [Gsim_aP] by fol - H1 H2 IN_InteriorAngle I1 NOTIN;\n    G,Q same_side a     [] by fol H2 Gsim_aP H3 H4 SameSideTransitive;\n    O NOTIN Open (Q, G)     [notQOG] by fol - H2 SameSide_DEF B1' NOTIN;\n    Collinear O G Q     [] by fol q_line existG Collinear_DEF;\n    Q IN ray O G DIFF {O}     [] by fol Gsim_aP - notQOG Distinct IN_Ray IN_DIFF IN_SING;\n    fol G_POA - WholeRayInterior;\n ";
|miz});;

let InteriorsDisjointSupplement = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:690:4:InteriorsDisjointSupplement:0" {miz|!(A:point) (O:point) (B:point) (A':point).
    ~(Collinear:point->point->point->bool) (A:point) (O:point)
     (B:point) /\
    (O:point) IN (Open:point#point->point->bool) ((A:point),(A':point))
    ==> (int_angle:point->point->point->point->bool) (B:point)
        (O:point)
        (A':point) INTER
        (int_angle:point->point->point->point->bool) (A:point)
        (O:point)
        (B:point) =
        {} [1] by StringToTactic "\n    intro_TAC !A O B A', H1 H2;\n    !D. D IN int_angle A O B  ==>  D NOTIN int_angle B O A'     []\n    proof\n      intro_TAC !D, H3;\n      ~(A = O) /\\  ~(O = B)     [] by fol H1 NonCollinearImpliesDistinct;\n      consider a b such that\n      Line a /\\  O IN a /\\  A IN a /\\  Line b /\\  O IN b /\\  B IN b /\\  A' IN a     [ab_line] by fol - H2 I1 BetweenLinear;\n      ~Collinear B O A'     [] by fol H1 H2 CollinearSymmetry B1' NoncollinearityExtendsToLine;\n      A NOTIN b  /\\   A' NOTIN b     [notAb] by fol ab_line H1 - Collinear_DEF NOTIN;\n      ~(A',A same_side b)     [A'nsim_bA] by fol ab_line H2 B1' SameSide_DEF;\n      D NOTIN b  /\\   D,A same_side b     [DintAOB] by fol ab_line H3 InteriorUse;\n      ~(D,A' same_side b)     [] by fol ab_line notAb DintAOB A'nsim_bA SameSideSymmetric SameSideTransitive;\n      fol ab_line - InteriorUse NOTIN;\n    qed;\n    fol - DisjointOneNotOther;\n ";
|miz});;

let InteriorReflectionInterior = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:713:4:InteriorReflectionInterior:0" {miz|!(A:point) (O:point) (B:point) (D:point) (A':point).
    (O:point) IN (Open:point#point->point->bool) ((A:point),(A':point)) /\
    (D:point) IN
    (int_angle:point->point->point->point->bool) (A:point) (O:point)
    (B:point)
    ==> (B:point) IN
        (int_angle:point->point->point->point->bool) (D:point)
        (O:point)
        (A':point) [1] by StringToTactic "\n    intro_TAC !A O B D A', H1 H2;\n    consider a b such that\n    ~Collinear A O B /\\  Line a /\\  O IN a /\\  A IN a /\\  D NOTIN a /\\ \n    Line b /\\  O IN b /\\  B IN b /\\  D NOTIN b /\\  D,B same_side a     [DintAOB] by fol H2 IN_InteriorAngle;\n    ~(O = B) /\\  ~(O = A') /\\  B NOTIN a     [Distinct] by fol - H1 NonCollinearImpliesDistinct B1' Collinear_DEF NOTIN;\n    ~Collinear D O B     [DOB_ncol] by fol DintAOB - NonCollinearRaa CollinearSymmetry;\n    A' IN a     [A'a] by fol H1 DintAOB BetweenLinear;\n    D NOTIN int_angle B O A'     [] by fol DintAOB H1 H2 InteriorsDisjointSupplement DisjointOneNotOther;\n    fol Distinct DintAOB A'a DOB_ncol - AngleOrdering NOTIN;\n ";
|miz});;

let Crossbar_THM = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:730:4:Crossbar_THM:0" {miz|!(O:point) (A:point) (B:point) (D:point).
    (D:point) IN
    (int_angle:point->point->point->point->bool) (A:point) (O:point)
    (B:point)
    ==> (?(G:point).
             (G:point) IN
             (Open:point#point->point->bool) ((A:point),(B:point)) /\
             (G:point) IN
             (ray:point->point->point->bool) (O:point) (D:point) DIFF
             {(O:point)}) [1] by StringToTactic "\n    intro_TAC !O A B D, H1;\n    consider a b such that\n    ~Collinear A O B /\\ \n    Line a /\\  O IN a /\\  A IN a /\\ \n    Line b /\\  O IN b /\\  B IN b /\\ \n    D NOTIN a /\\  D NOTIN b /\\  D,B same_side a /\\  D,A same_side b     [DintAOB] by fol H1 IN_InteriorAngle;\n    B NOTIN a     [notBa] by fol DintAOB Collinear_DEF NOTIN;\n    ~(A = O) /\\  ~(A = B) /\\  ~(O = B) /\\  ~(D = O)     [Distinct] by fol DintAOB NonCollinearImpliesDistinct NOTIN;\n    consider l such that\n    Line l /\\  O IN l /\\  D IN l     [l_line] by fol - I1;\n    consider A' such that\n    O IN Open (A, A')     [AOA'] by fol Distinct B2';\n    A' IN a /\\  Collinear A O A' /\\  ~(A' = O)      [A'a] by fol DintAOB - BetweenLinear B1';\n    ~(A,A' same_side l)     [Ansim_lA'] by fol l_line AOA' SameSide_DEF;\n    B IN int_angle D O A'     [] by fol H1 AOA' InteriorReflectionInterior;\n    B,A' same_side l     [Bsim_lA'] by fol l_line DintAOB A'a - InteriorUse;\n    ~Collinear A O D  /\\   ~Collinear B O D      [AODncol] by fol H1 InteriorEZHelp InteriorAngleSymmetry;\n    ~Collinear D O A'      [] by fol - A'a CollinearSymmetry NoncollinearityExtendsToLine;\n    A NOTIN l /\\  B NOTIN l /\\  A' NOTIN l     [] by fol l_line AODncol - Collinear_DEF NOTIN;\n    ~(A,B same_side l)     [] by fol l_line - Bsim_lA' Ansim_lA' SameSideTransitive;\n    consider G such that\n    G IN Open (A, B) /\\  G IN l     [AGB] by fol l_line - SameSide_DEF;\n    Collinear O D G     [ODGcol] by fol - l_line Collinear_DEF;\n    G IN int_angle A O B     [] by fol DintAOB AGB ConverseCrossbar;\n    G NOTIN a  /\\   G,B same_side a  /\\   ~(G = O)     [Gsim_aB] by fol DintAOB - InteriorUse NOTIN;\n    B,D same_side a     [] by fol DintAOB notBa SameSideSymmetric;\n    G,D same_side a     [Gsim_aD] by fol DintAOB Gsim_aB notBa - SameSideTransitive;\n    O NOTIN Open (G, D)     [] by fol DintAOB - SameSide_DEF NOTIN;\n    G IN ray O D DIFF {O}     [] by fol Distinct ODGcol - Gsim_aB IN_Ray IN_DIFF IN_SING;\n    fol AGB -;\n ";
|miz});;

let AlternateConverseCrossbar = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:767:4:AlternateConverseCrossbar:0" {miz|!(O:point) (A:point) (B:point) (G:point).
    (Collinear:point->point->point->bool) (A:point) (G:point) (B:point) /\
    (G:point) IN
    (int_angle:point->point->point->point->bool) (A:point) (O:point)
    (B:point)
    ==> (G:point) IN
        (Open:point#point->point->bool) ((A:point),(B:point)) [1] by StringToTactic "\n    intro_TAC !O A B G, H1;\n    consider a b such that\n    ~Collinear A O B  /\\   Line a /\\  O IN a /\\  A IN a  /\\   Line b /\\  O IN b /\\  B IN b  /\\ \n    G,B same_side a  /\\   G,A same_side b     [GintAOB] by fol H1 IN_InteriorAngle;\n    ~(A = B) /\\  ~(G = A) /\\  ~(G = B)  /\\   A NOTIN Open (G, B)  /\\   B NOTIN Open (G, A)     [] by fol - H1 NonCollinearImpliesDistinct InteriorEZHelp SameSide_DEF NOTIN;\n    fol - H1 B1' B3' NOTIN;\n ";
|miz});;

let InteriorOpposite = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:780:4:InteriorOpposite:0" {miz|!(A:point) (O:point) (B:point) (P:point) (p:point->bool).
    (P:point) IN
    (int_angle:point->point->point->point->bool) (A:point) (O:point)
    (B:point)
    ==> (Line:(point->bool)->bool) (p:point->bool) /\
        (O:point) IN (p:point->bool) /\
        (P:point) IN (p:point->bool)
    ==> ~((A:point),(B:point) same_side (p:point->bool)) [1] by StringToTactic "\n    intro_TAC !A O B P p, PintAOB, p_line;\n    consider G such that\n    G IN Open (A, B) /\\  G IN ray O P     [Gexists] by fol PintAOB Crossbar_THM IN_DIFF;\n    fol p_line p_line - RayLine SUBSET Gexists SameSide_DEF;\n ";
|miz});;

let IntervalTransitivity = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:792:4:IntervalTransitivity:0" {miz|!(O:point) (P:point) (Q:point) (R:point) (m:point->bool).
    (Line:(point->bool)->bool) (m:point->bool) /\
    (O:point) IN (m:point->bool)
    ==> (P:point) IN (m:point->bool) DIFF {(O:point)} /\
        (Q:point) IN (m:point->bool) DIFF {(O:point)} /\
        (R:point) IN (m:point->bool) DIFF {(O:point)}
    ==> (O:point) NOTIN
        (Open:point#point->point->bool) ((P:point),(Q:point)) /\
        (O:point) NOTIN
        (Open:point#point->point->bool) ((Q:point),(R:point))
    ==> (O:point) NOTIN
        (Open:point#point->point->bool) ((P:point),(R:point)) [1] by StringToTactic "\n    intro_TAC !O P Q R m, H0, H2, H3;\n    consider E such that\n    E NOTIN m /\\   ~(O = E)     [notEm] by fol H0 ExistsPointOffLine NOTIN;\n    consider l such that\n    Line l /\\  O IN l /\\  E IN l     [l_line] by fol - I1;\n    ~(m = l)     [] by fol notEm - NOTIN;\n    l INTER m = {O}     [lmO] by fol l_line H0 - l_line I1Uniqueness;\n    P NOTIN l /\\   Q NOTIN l /\\  R NOTIN l     [notPQRl] by fol - H2 EquivIntersectionHelp;\n    P,Q same_side l  /\\   Q,R same_side l     [] by fol l_line H0 lmO H2 H3 EquivIntersection;\n    P,R same_side l     [Psim_lR] by fol l_line notPQRl - SameSideTransitive;\n    fol l_line - SameSide_DEF NOTIN;\n ";
|miz});;

let RayWellDefinedHalfway = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:811:4:RayWellDefinedHalfway:0" {miz|!(O:point) (P:point) (Q:point).
    ~((Q:point) = (O:point)) /\
    (P:point) IN
    (ray:point->point->point->bool) (O:point) (Q:point) DIFF
    {(O:point)}
    ==> (ray:point->point->point->bool) (O:point) (P:point) SUBSET
        (ray:point->point->point->bool) (O:point) (Q:point) [1] by StringToTactic "\n    intro_TAC !O P Q, H1 H2;\n    consider m such that\n    Line m /\\  O IN m /\\  Q IN m     [OQm] by fol H1 I1;\n    P IN ray O Q  /\\   ~(P = O)  /\\   O NOTIN Open (P, Q)     [H2'] by fol H2 IN_Ray IN_DIFF IN_SING;\n    P IN m  /\\   P IN m DIFF {O}  /\\   Q IN m DIFF {O}     [PQm_O] by fol OQm H2' RayLine SUBSET H2' OQm H1 IN_DIFF IN_SING;\n    O NOTIN Open (P, Q)     [notPOQ] by fol H2' IN_Ray;\n    rewrite SUBSET;\n    intro_TAC ![X], XrayOP;\n    X IN m  /\\   O NOTIN Open (X, P)     [XrOP] by fol - SUBSET OQm PQm_O H2' RayLine IN_Ray;\n    Collinear O Q X     [OQXcol] by fol OQm -  Collinear_DEF;\n    assume ~(X = O)     [notXO] by fol H1 OriginInRay;\n    X IN m DIFF {O}     [] by fol XrOP - IN_DIFF IN_SING;\n    O NOTIN Open (X, Q)     [] by fol OQm - PQm_O XrOP H2' IntervalTransitivity;\n    fol H1 OQXcol - IN_Ray;\n ";
|miz});;

let RayWellDefined = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:832:4:RayWellDefined:0" {miz|!(O:point) (P:point) (Q:point).
    ~((Q:point) = (O:point)) /\
    (P:point) IN
    (ray:point->point->point->bool) (O:point) (Q:point) DIFF
    {(O:point)}
    ==> (ray:point->point->point->bool) (O:point) (P:point) =
        (ray:point->point->point->bool) (O:point) (Q:point) [1] by StringToTactic "\n    intro_TAC !O P Q, H1  H2;\n    ray O P SUBSET ray O Q     [PsubsetQ] by fol H1 H2 RayWellDefinedHalfway;\n    ~(P = O)  /\\   Collinear O Q P  /\\   O NOTIN Open (P, Q)     [H2'] by fol H2 IN_Ray IN_DIFF IN_SING;\n    Q IN ray O P DIFF {O}     [] by fol H2' B1' NOTIN CollinearSymmetry IN_Ray H1 IN_DIFF IN_SING;\n    ray O Q SUBSET ray O P     [QsubsetP] by fol H2' - RayWellDefinedHalfway;\n    fol PsubsetQ QsubsetP SUBSET_ANTISYM;\n ";
|miz});;

let OppositeRaysIntersect1pointHelp = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:845:4:OppositeRaysIntersect1pointHelp:0" {miz|!(A:point) (O:point) (B:point) (X:point).
    (O:point) IN (Open:point#point->point->bool) ((A:point),(B:point)) /\
    (X:point) IN
    (ray:point->point->point->bool) (O:point) (B:point) DIFF
    {(O:point)}
    ==> (X:point) NOTIN
        (ray:point->point->point->bool) (O:point) (A:point) /\
        (O:point) IN
        (Open:point#point->point->bool) ((X:point),(A:point)) [1] by StringToTactic "\n    intro_TAC !A O B X, H1 H2;\n    ~(A = O) /\\  ~(A = B) /\\  ~(O = B) /\\  Collinear A O B     [AOB] by fol H1 B1';\n    ~(X = O) /\\  Collinear O B X /\\  O NOTIN Open (X, B)     [H2'] by fol H2 IN_Ray IN_DIFF IN_SING;\n    consider m such that\n    Line m /\\  A IN m /\\  B IN m     [m_line] by fol AOB I1;\n    O IN m  /\\  X IN m     [Om] by fol m_line H2' AOB CollinearLinear;\n    A IN m DIFF {O}  /\\   X IN m DIFF {O}  /\\   B IN m DIFF {O}     [] by fol m_line - H2' AOB IN_DIFF IN_SING;\n    fol H1 m_line Om - H2' IntervalTransitivity NOTIN B1' IN_Ray;\n ";
|miz});;

let OppositeRaysIntersect1point = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:861:4:OppositeRaysIntersect1point:0" {miz|!(A:point) (O:point) (B:point).
    (O:point) IN (Open:point#point->point->bool) ((A:point),(B:point))
    ==> (ray:point->point->point->bool) (O:point) (A:point) INTER
        (ray:point->point->point->bool) (O:point) (B:point) =
        {(O:point)} [1] by StringToTactic "\n    intro_TAC !A O B, H1;\n    ~(A = O) /\\  ~(O = B)     [] by fol H1 B1';\n    rewrite GSYM SUBSET_ANTISYM_EQ SUBSET IN_INTER;\n    conj_tac     [Right] by fol - OriginInRay IN_SING;\n    fol H1 OppositeRaysIntersect1pointHelp IN_DIFF IN_SING NOTIN;\n ";
|miz});;

let IntervalRay = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:873:4:IntervalRay:0" {miz|!(A:point) (B:point) (C:point).
    (B:point) IN (Open:point#point->point->bool) ((A:point),(C:point))
    ==> (ray:point->point->point->bool) (A:point) (B:point) =
        (ray:point->point->point->bool) (A:point) (C:point) [1] by StepToTactic " fol B1' IntervalRayEZ RayWellDefined";
|miz});;

let Reverse4Order = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:877:4:Reverse4Order:0" {miz|!(A:point) (B:point) (C:point) (D:point).
    (ordered:point->point->point->point->bool) (A:point) (B:point)
    (C:point)
    (D:point)
    ==> (ordered:point->point->point->point->bool) (D:point) (C:point)
        (B:point)
        (A:point) [1] by StringToTactic "\n    rewrite Ordered_DEF;\n    fol B1';\n ";
|miz});;

let TransitivityBetweennessHelp = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:885:4:TransitivityBetweennessHelp:0" {miz|!(A:point) (B:point) (C:point) (D:point).
    (B:point) IN (Open:point#point->point->bool) ((A:point),(C:point)) /\
    (C:point) IN (Open:point#point->point->bool) ((B:point),(D:point))
    ==> (B:point) IN
        (Open:point#point->point->bool) ((A:point),(D:point)) [1] by StringToTactic "\n    intro_TAC !A B C D, H1;\n    D IN ray B C DIFF {B}     [] by fol H1 IntervalRayEZ;\n    fol H1 - OppositeRaysIntersect1pointHelp B1';\n ";
|miz});;

let TransitivityBetweenness = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:896:4:TransitivityBetweenness:0" {miz|!(A:point) (B:point) (C:point) (D:point).
    (B:point) IN (Open:point#point->point->bool) ((A:point),(C:point)) /\
    (C:point) IN (Open:point#point->point->bool) ((B:point),(D:point))
    ==> (ordered:point->point->point->point->bool) (A:point) (B:point)
        (C:point)
        (D:point) [1] by StringToTactic "\n    intro_TAC !A B C D, H1;\n    B IN Open (A, D)     [ABD] by fol H1 TransitivityBetweennessHelp;\n    C IN Open (D, B)  /\\   B IN Open (C, A)     [] by fol H1 B1';\n    C IN Open (D, A)     [] by fol - TransitivityBetweennessHelp;\n    fol H1 ABD - B1' Ordered_DEF;\n ";
|miz});;

let IntervalsAreConvex = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:908:4:IntervalsAreConvex:0" {miz|!(A:point) (B:point) (C:point).
    (B:point) IN (Open:point#point->point->bool) ((A:point),(C:point))
    ==> (Open:point#point->point->bool) ((A:point),(B:point)) SUBSET
        (Open:point#point->point->bool) ((A:point),(C:point)) [1] by StringToTactic "\n    intro_TAC !A B C, H1;\n    !X. X IN Open (A, B)  ==>  X IN Open (A, C)     []\n    proof\n      intro_TAC !X, AXB;\n      X IN ray B A DIFF {B}     [] by fol AXB B1' IntervalRayEZ;\n      B IN Open (X, C)     [] by fol H1 B1' - OppositeRaysIntersect1pointHelp;\n      fol AXB - TransitivityBetweennessHelp;\n    qed;\n    fol - SUBSET;\n ";
|miz});;

let TransitivityBetweennessVariant = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:924:4:TransitivityBetweennessVariant:0" {miz|!(A:point) (X:point) (B:point) (C:point).
    (X:point) IN (Open:point#point->point->bool) ((A:point),(B:point)) /\
    (B:point) IN (Open:point#point->point->bool) ((A:point),(C:point))
    ==> (ordered:point->point->point->point->bool) (A:point) (X:point)
        (B:point)
        (C:point) [1] by StringToTactic "\n    intro_TAC !A X B C, H1;\n    X IN ray B A DIFF {B}     [] by fol H1 B1' IntervalRayEZ;\n    B IN Open (X, C)     [] by fol H1 B1' - OppositeRaysIntersect1pointHelp;\n    fol H1 - TransitivityBetweenness;\n ";
|miz});;

let Interval2sides2aLineHelp = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:935:4:Interval2sides2aLineHelp:0" {miz|!(A:point) (B:point) (C:point) (X:point).
    (B:point) IN (Open:point#point->point->bool) ((A:point),(C:point))
    ==> (X:point) NOTIN
        (Open:point#point->point->bool) ((A:point),(B:point)) \/
        (X:point) NOTIN
        (Open:point#point->point->bool) ((B:point),(C:point)) [1] by StringToTactic "\n    intro_TAC !A B C X, H1;\n    assume ~(X NOTIN Open (A, B))     [AXB] by fol;\n    ordered A X B C     [] by fol - NOTIN H1 TransitivityBetweennessVariant;\n    fol MESON [-; Ordered_DEF] [B IN Open (X, C)] B1' B3' NOTIN;\n ";
|miz});;

let Interval2sides2aLine = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:946:4:Interval2sides2aLine:0" {miz|!(A:point) (B:point) (C:point) (X:point).
    (Collinear:point->point->point->bool) (A:point) (B:point) (C:point)
    ==> (X:point) NOTIN
        (Open:point#point->point->bool) ((A:point),(B:point)) \/
        (X:point) NOTIN
        (Open:point#point->point->bool) ((A:point),(C:point)) \/
        (X:point) NOTIN
        (Open:point#point->point->bool) ((B:point),(C:point)) [1] by StringToTactic "\n    intro_TAC !A B C X, H1;\n    assume ~(A = B) /\\  ~(A = C) /\\  ~(B = C)     [Distinct] by fol B1' NOTIN;\n    B IN Open (A, C)  \\/  C IN Open (B, A)  \\/  A IN Open (C, B)     [] by fol - H1 B3';\n    fol - Interval2sides2aLineHelp B1' NOTIN;\n ";
|miz});;

let TwosidesTriangle2aLine = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:958:4:TwosidesTriangle2aLine:0" {miz|!(A:point) (B:point) (C:point) (l:point->bool).
    (Line:(point->bool)->bool) (l:point->bool) /\
    ~(Collinear:point->point->point->bool) (A:point) (B:point)
     (C:point)
    ==> (A:point) NOTIN (l:point->bool) /\
        (B:point) NOTIN (l:point->bool) /\
        (C:point) NOTIN (l:point->bool)
    ==> ~((A:point),(B:point) same_side (l:point->bool)) /\
        ~((B:point),(C:point) same_side (l:point->bool))
    ==> (A:point),(C:point) same_side (l:point->bool) [1] by StringToTactic "\n    intro_TAC ! A B C l, H1, off_l, H2;\n    ~(A = B) /\\  ~(A = C) /\\  ~(B = C)     [ABCdistinct] by fol H1 NonCollinearImpliesDistinct;\n    consider m such that\n    Line m /\\  A IN m /\\  C IN m     [m_line] by fol - I1;\n    assume ~(l INTER m = {})     [lmIntersect] by fol H1 m_line DisjointLinesImplySameSide;\n    consider Y such that\n    Y IN l /\\  Y IN m     [Ylm] by fol lmIntersect MEMBER_NOT_EMPTY IN_INTER;\n    consider X Z such that\n    X IN l  /\\   X IN Open (A, B)  /\\   Z IN l  /\\   Z IN Open (C, B)     [H2'] by fol H1 H2 SameSide_DEF B1';\n    ~(A = B) /\\  ~(A = C) /\\  ~(B = C) /\\  Y IN m DIFF {A}  /\\   Y IN m DIFF {C}  /\\   C IN m DIFF {A}  /\\   A IN m DIFF {C}     [Distinct] by fol H1 NonCollinearImpliesDistinct Ylm off_l NOTIN m_line IN_DIFF IN_SING;\n    consider p such that\n    Line p /\\  B IN p /\\  A IN p     [p_line] by fol Distinct I1;\n    consider q such that\n    Line q /\\  B IN q /\\  C IN q     [q_line] by fol Distinct I1;\n    X IN p  /\\  Z IN q     [Xp] by fol p_line H2' BetweenLinear q_line H2';\n    A NOTIN q /\\  B NOTIN m /\\  C NOTIN p     [vertex_off_line] by fol q_line m_line p_line H1 Collinear_DEF NOTIN;\n    X NOTIN q  /\\   X,A same_side q  /\\   Z NOTIN p  /\\   Z,C same_side p     [Xsim_qA] by fol q_line p_line - H2' B1' IntervalRayEZ RaySameSide;\n    ~(m = p)  /\\   ~(m = q)     [] by fol m_line vertex_off_line NOTIN;\n    p INTER m = {A}  /\\   q INTER m = {C}     [pmA] by fol p_line m_line q_line H1 - Xp H2' I1Uniqueness;\n    Y NOTIN p  /\\   Y NOTIN q     [notYpq] by fol - Distinct EquivIntersectionHelp;\n    X IN ray A B DIFF {A}  /\\   Z IN ray C B DIFF {C}     [] by fol H2' IntervalRayEZ H2' B1';\n    X NOTIN m  /\\   Z NOTIN m  /\\   X,B same_side m  /\\   B,Z same_side m     [notXZm] by fol m_line vertex_off_line - RaySameSide SameSideSymmetric;\n    X,Z same_side m     [] by fol m_line - vertex_off_line SameSideTransitive;\n    Collinear X Y Z /\\  Y NOTIN Open (X, Z) /\\   ~(Y = X) /\\  ~(Y = Z) /\\  ~(X = Z)     [] by fol H1 H2' Ylm Collinear_DEF m_line - SameSide_DEF notXZm Xsim_qA Xp NOTIN;\n    Z IN Open (X, Y)  \\/  X IN Open (Z, Y)     [] by fol - B3' NOTIN B1';\n    case_split ZXY | XZY     by fol -;\n    suppose X IN Open (Z, Y);\n      ~(Z,Y same_side p)     [] by fol p_line Xp - SameSide_DEF;\n      ~(C,Y same_side p)     [] by fol p_line Xsim_qA vertex_off_line notYpq - SameSideTransitive;\n      A IN Open (C, Y)     [] by fol p_line m_line pmA Distinct - EquivIntersection NOTIN;\n      fol H1 Ylm off_l - B1' IntervalRayEZ RaySameSide;\n    end;\n    suppose Z IN Open (X, Y);\n      ~(X,Y same_side q)     [] by fol q_line Xp - SameSide_DEF;\n      ~(A,Y same_side q)     [] by fol q_line Xsim_qA vertex_off_line notYpq - SameSideTransitive;\n      C IN Open (Y, A)     [] by fol q_line m_line pmA Distinct - EquivIntersection NOTIN B1';\n      fol H1 Ylm off_l - IntervalRayEZ RaySameSide;\n    end;\n ";
|miz});;

let LineUnionOf2Rays = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1004:4:LineUnionOf2Rays:0" {miz|!(A:point) (O:point) (B:point) (l:point->bool).
    (Line:(point->bool)->bool) (l:point->bool) /\
    (A:point) IN (l:point->bool) /\
    (B:point) IN (l:point->bool)
    ==> (O:point) IN
        (Open:point#point->point->bool) ((A:point),(B:point))
    ==> (l:point->bool) =
        (ray:point->point->point->bool) (O:point) (A:point) UNION
        (ray:point->point->point->bool) (O:point) (B:point) [1] by StringToTactic "\n    intro_TAC !A O B l, H1, H2;\n    ~(A = O) /\\  ~(O = B) /\\  O IN l     [Distinct] by fol H2 B1' H1 BetweenLinear;\n    ray O A UNION ray O B  SUBSET  l     [AOBsub_l] by fol H1 - RayLine UNION_SUBSET;\n    !X. X IN l  ==>  X IN ray O A  \\/  X IN ray O B     []\n    proof\n      intro_TAC !X, Xl;\n      assume ~(X IN ray O B)     [notXrOB] by fol;\n      Collinear O B X  /\\   Collinear X A B  /\\   Collinear O A X     [XABcol] by fol Distinct H1 Xl Collinear_DEF;\n      O IN Open (X, B)     [] by fol notXrOB Distinct - IN_Ray NOTIN;\n      O NOTIN Open (X, A)     [] by fol NOTIN B1' XABcol - H2 Interval2sides2aLine;\n      fol Distinct XABcol - IN_Ray;\n    qed;\n    l SUBSET ray O A UNION ray O B     [] by fol - IN_UNION SUBSET;\n    fol - AOBsub_l SUBSET_ANTISYM;\n ";
|miz});;

let AtMost2Sides = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1026:4:AtMost2Sides:0" {miz|!(A:point) (B:point) (C:point) (l:point->bool).
    (Line:(point->bool)->bool) (l:point->bool)
    ==> (A:point) NOTIN (l:point->bool) /\
        (B:point) NOTIN (l:point->bool) /\
        (C:point) NOTIN (l:point->bool)
    ==> (A:point),(B:point) same_side (l:point->bool) \/
        (A:point),(C:point) same_side (l:point->bool) \/
        (B:point),(C:point) same_side (l:point->bool) [1] by StringToTactic "\n    intro_TAC !A B C l, l_line, H2;\n    assume ~(A = C)     [notAC] by fol l_line H2 SameSideReflexive;\n    assume Collinear A B C     [ABCcol] by fol l_line H2 TwosidesTriangle2aLine;\n    consider m such that\n    Line m /\\  A IN m /\\  B IN m /\\  C IN m     [m_line] by fol notAC - I1 Collinear_DEF;\n    assume ~(m INTER l = {})     [m_lNot0] by fol m_line l_line BetweenLinear SameSide_DEF IN_INTER NOT_IN_EMPTY;\n    consider X such that\n    X IN l /\\  X IN m     [Xlm] by fol - IN_INTER MEMBER_NOT_EMPTY;\n    A IN m DIFF {X}  /\\   B IN m DIFF {X}  /\\   C IN m DIFF {X}     [ABCm_X] by fol m_line - H2 NOTIN IN_DIFF IN_SING;\n    X NOTIN Open (A, B)  \\/  X NOTIN Open (A, C)  \\/  X NOTIN Open (B, C)     [] by fol ABCcol Interval2sides2aLine;\n    fol l_line m_line m_line Xlm H2 NOTIN I1Uniqueness ABCm_X - EquivIntersection;\n ";
|miz});;

let FourPointsOrder = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1045:4:FourPointsOrder:0" {miz|!(A:point) (B:point) (C:point) (X:point) (l:point->bool).
    (Line:(point->bool)->bool) (l:point->bool) /\
    (A:point) IN (l:point->bool) /\
    (B:point) IN (l:point->bool) /\
    (C:point) IN (l:point->bool) /\
    (X:point) IN (l:point->bool)
    ==> ~((X:point) = (A:point)) /\
        ~((X:point) = (B:point)) /\
        ~((X:point) = (C:point))
    ==> (B:point) IN
        (Open:point#point->point->bool) ((A:point),(C:point))
    ==> (ordered:point->point->point->point->bool) (X:point) (A:point)
        (B:point)
        (C:point) \/
        (ordered:point->point->point->point->bool) (A:point) (X:point)
        (B:point)
        (C:point) \/
        (ordered:point->point->point->point->bool) (A:point) (B:point)
        (X:point)
        (C:point) \/
        (ordered:point->point->point->point->bool) (A:point) (B:point)
        (C:point)
        (X:point) [1] by StringToTactic "\n    intro_TAC !A B C X l, H1, H2, H3;\n    A IN Open (X, B)  \\/  X IN Open (A, B)  \\/  X IN Open (B, C)  \\/  C IN Open (B, X)     []\n    proof\n      ~(A = B) /\\  ~(B = C)     [ABCdistinct] by fol H3 B1';\n      Collinear A B X /\\  Collinear A C X /\\  Collinear C B X     [ACXcol] by fol H1 Collinear_DEF;\n      A IN Open (X, B)  \\/  X IN Open (A, B)  \\/  B IN Open (A, X)     [3pos] by fol H2 ABCdistinct - B3' B1';\n      assume B IN Open (A, X)     [ABX] by fol 3pos;\n      B NOTIN Open (C, X)     [] by fol ACXcol H3 - Interval2sides2aLine NOTIN;\n      fol H2 ABCdistinct ACXcol - B3' B1' NOTIN;\n    qed;\n    fol - H3 B1' TransitivityBetweenness TransitivityBetweennessVariant Reverse4Order;\n ";
|miz});;

let HilbertAxiomRedundantByMoore = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1066:4:HilbertAxiomRedundantByMoore:0" {miz|!(A:point) (B:point) (C:point) (D:point) (l:point->bool).
    (Line:(point->bool)->bool) (l:point->bool) /\
    (A:point) IN (l:point->bool) /\
    (B:point) IN (l:point->bool) /\
    (C:point) IN (l:point->bool) /\
    (D:point) IN (l:point->bool)
    ==> ~((A:point) = (B:point)) /\
        ~((A:point) = (C:point)) /\
        ~((A:point) = (D:point)) /\
        ~((B:point) = (C:point)) /\
        ~((B:point) = (D:point)) /\
        ~((C:point) = (D:point))
    ==> (ordered:point->point->point->point->bool) (D:point) (A:point)
        (B:point)
        (C:point) \/
        (ordered:point->point->point->point->bool) (A:point) (D:point)
        (B:point)
        (C:point) \/
        (ordered:point->point->point->point->bool) (A:point) (B:point)
        (D:point)
        (C:point) \/
        (ordered:point->point->point->point->bool) (A:point) (B:point)
        (C:point)
        (D:point) \/
        (ordered:point->point->point->point->bool) (D:point) (A:point)
        (C:point)
        (B:point) \/
        (ordered:point->point->point->point->bool) (A:point) (D:point)
        (C:point)
        (B:point) \/
        (ordered:point->point->point->point->bool) (A:point) (C:point)
        (D:point)
        (B:point) \/
        (ordered:point->point->point->point->bool) (A:point) (C:point)
        (B:point)
        (D:point) \/
        (ordered:point->point->point->point->bool) (D:point) (C:point)
        (A:point)
        (B:point) \/
        (ordered:point->point->point->point->bool) (C:point) (D:point)
        (A:point)
        (B:point) \/
        (ordered:point->point->point->point->bool) (C:point) (A:point)
        (D:point)
        (B:point) \/
        (ordered:point->point->point->point->bool) (C:point) (A:point)
        (B:point)
        (D:point) [1] by StringToTactic "\n    intro_TAC !A B C D l, H1, H2;\n    Collinear A B C     [] by fol H1 Collinear_DEF;\n    B IN Open (A, C)  \\/  C IN Open (A, B)  \\/  A IN Open (C, B)     [] by fol H2 - B3' B1';\n    fol - H1 H2 FourPointsOrder;\n ";
|miz});;

let InteriorTransitivity = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1081:4:InteriorTransitivity:0" {miz|!(A:point) (O:point) (B:point) (M:point) (G:point).
    (G:point) IN
    (int_angle:point->point->point->point->bool) (A:point) (O:point)
    (B:point) /\
    (M:point) IN
    (int_angle:point->point->point->point->bool) (A:point) (O:point)
    (G:point)
    ==> (M:point) IN
        (int_angle:point->point->point->point->bool) (A:point)
        (O:point)
        (B:point) [1] by StringToTactic "\n    intro_TAC !A O B M G, GintAOB MintAOG;\n    ~Collinear A O B     [AOBncol] by fol GintAOB IN_InteriorAngle;\n    consider G' such that\n    G' IN Open (A, B)  /\\   G' IN ray O G DIFF {O}     [CrossG] by fol GintAOB Crossbar_THM;\n    M IN int_angle A O G'     [] by fol MintAOG - InteriorWellDefined;\n    consider M' such that\n    M' IN Open (A, G')  /\\   M' IN ray O M DIFF {O}     [CrossM] by fol - Crossbar_THM;\n    ~(M' = O) /\\  ~(M = O) /\\  Collinear O M M' /\\  O NOTIN Open (M', M)     [] by fol - IN_Ray IN_DIFF IN_SING;\n    M IN ray O M' DIFF {O}     [MrOM'] by fol - CollinearSymmetry B1' NOTIN IN_Ray IN_DIFF IN_SING;\n    Open (A, G') SUBSET Open (A, B)  /\\   M' IN Open (A, B)     [] by fol CrossG IntervalsAreConvex CrossM SUBSET;\n    M' IN int_angle A O B     [] by fol AOBncol - ConverseCrossbar;\n    fol - MrOM' WholeRayInterior;\n ";
|miz});;

let HalfPlaneConvexNonempty = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1101:4:HalfPlaneConvexNonempty:0" {miz|!(l:point->bool) (H:point->bool) (A:point).
    (Line:(point->bool)->bool) (l:point->bool) /\
    (A:point) NOTIN (l:point->bool)
    ==> (H:point->bool) =
        {(X:point) | (X:point) NOTIN (l:point->bool) /\
                     (X:point),(A:point) same_side (l:point->bool)}
    ==> ~((H:point->bool) = {}) /\
        (H:point->bool) SUBSET
        (complement:(point->bool)->point->bool) (l:point->bool) /\
        (Convex:(point->bool)->bool) (H:point->bool) [1] by StringToTactic "\n    intro_TAC !l H A, l_line, HalfPlane;\n    !X. X IN H  <=>  X NOTIN l  /\\   X,A same_side l     [Hdef] by simplify HalfPlane IN_ELIM_THM;\n    H SUBSET complement l     [Hsub] by fol - IN_PlaneComplement SUBSET;\n    A,A same_side l  /\\   A IN H     [] by fol l_line SameSideReflexive Hdef;\n    ~(H = {})     [Hnonempty] by fol - MEMBER_NOT_EMPTY;\n    !P Q X.  P IN H /\\  Q IN H /\\  X IN Open (P, Q)  ==>  X IN H     []\n    proof\n      intro_TAC !P Q X, PXQ;\n      P NOTIN l  /\\   P,A same_side l  /\\   Q NOTIN l  /\\   Q,A same_side l     [PQinH] by fol - Hdef;\n      P,Q same_side l     [Psim_lQ] by fol l_line - SameSideSymmetric SameSideTransitive;\n      X NOTIN l     [notXl] by fol - PXQ SameSide_DEF NOTIN;\n      Open (X, P) SUBSET Open (P, Q)     [] by fol PXQ IntervalsAreConvex B1' SUBSET;\n      X,P same_side l     [] by fol l_line - SUBSET Psim_lQ SameSide_DEF;\n      X,A same_side l     [] by fol l_line notXl PQinH - Psim_lQ PQinH SameSideTransitive;\n      fol - notXl Hdef;\n    qed;\n    fol Hnonempty Hsub - SUBSET CONVEX;\n ";
|miz});;

let PlaneSeparation = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1126:4:PlaneSeparation:0" {miz|!(l:point->bool).
    (Line:(point->bool)->bool) (l:point->bool)
    ==> (?(H1:point->bool) (H2:point->bool).
             (H1:point->bool) INTER (H2:point->bool) = {} /\
             ~((H1:point->bool) = {}) /\
             ~((H2:point->bool) = {}) /\
             (Convex:(point->bool)->bool) (H1:point->bool) /\
             (Convex:(point->bool)->bool) (H2:point->bool) /\
             (complement:(point->bool)->point->bool) (l:point->bool) =
             (H1:point->bool) UNION (H2:point->bool) /\
             (!(P:point) (Q:point).
                  (P:point) IN (H1:point->bool) /\
                  (Q:point) IN (H2:point->bool)
                  ==> ~((P:point),(Q:point) same_side (l:point->bool)))) [1] by StringToTactic "\n    intro_TAC !l, l_line;\n    consider A such that\n    A NOTIN l     [notAl] by fol l_line ExistsPointOffLine;\n    consider E such that\n    E IN l  /\\   ~(A = E)     [El] by fol l_line I2 - NOTIN;\n    consider B such that\n    E IN Open (A, B)  /\\   ~(E = B)  /\\   Collinear A E B     [AEB] by fol - B2' B1';\n    B NOTIN l     [notBl] by fol - l_line El NOTIN notAl NonCollinearRaa CollinearSymmetry;\n    ~(A,B same_side l)     [Ansim_lB] by fol l_line El AEB SameSide_DEF;\n    consider H1 H2 such that\n    H1 = {X | X NOTIN l  /\\   X,A same_side l}  /\\ \n    H2 = {X | X NOTIN l  /\\   X,B same_side l}     [H12sets] by fol;\n    !X. (X IN H1  <=>  X NOTIN l /\\  X,A same_side l) /\\ \n         (X IN H2  <=>  X NOTIN l /\\  X,B same_side l)     [H12def] by simplify IN_ELIM_THM -;\n    H1 INTER H2 = {}     [H12disjoint]\n    proof\n      assume ~(H1 INTER H2 = {})     [nonempty] by fol;\n      consider V such that\n      V IN H1 /\\  V IN H2     [VinH12] by fol - MEMBER_NOT_EMPTY IN_INTER;\n      V NOTIN l  /\\   V,A same_side l  /\\   V NOTIN l  /\\   V,B same_side l     [] by fol - H12def;\n      A,B same_side l     [] by fol l_line - notAl notBl SameSideSymmetric SameSideTransitive;\n      fol - Ansim_lB;\n    qed;\n    ~(H1 = {}) /\\  ~(H2 = {}) /\\  H1 SUBSET complement l /\\  H2 SUBSET complement l /\\ \n    Convex H1 /\\  Convex H2     [H12convex_nonempty] by fol l_line notAl notBl H12sets HalfPlaneConvexNonempty;\n    H1 UNION H2  SUBSET  complement l     [H12sub] by fol H12convex_nonempty UNION_SUBSET;\n    !C. C IN complement l  ==>  C IN H1 UNION H2     []\n    proof\n      intro_TAC !C, compl;\n      C NOTIN l     [notCl] by fol - IN_PlaneComplement;\n      C,A same_side l  \\/  C,B same_side l     [] by fol l_line notAl notBl - Ansim_lB AtMost2Sides;\n      fol notCl - H12def IN_UNION;\n    qed;\n    complement l  SUBSET  H1 UNION H2     [] by fol - SUBSET;\n    complement l  =  H1 UNION H2     [compl_H1unionH2] by fol H12sub - SUBSET_ANTISYM;\n    !P Q. P IN H1 /\\  Q IN H2  ==>  ~(P,Q same_side l)     [opp_sides]\n    proof\n      intro_TAC !P Q, both;\n      P NOTIN l  /\\   P,A same_side l  /\\    Q NOTIN l  /\\   Q,B same_side l     [PH1_QH2] by fol - H12def IN;\n      fol l_line - notAl SameSideSymmetric notBl Ansim_lB SameSideTransitive;\n    qed;\n    fol H12disjoint H12convex_nonempty compl_H1unionH2 opp_sides;\n ";
|miz});;

let TetralateralSymmetry = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1178:4:TetralateralSymmetry:0" {miz|!(A:point) (B:point) (C:point) (D:point).
    (Tetralateral:point->point->point->point->bool) (A:point) (B:point)
    (C:point)
    (D:point)
    ==> (Tetralateral:point->point->point->point->bool) (B:point)
        (C:point)
        (D:point)
        (A:point) /\
        (Tetralateral:point->point->point->point->bool) (A:point)
        (B:point)
        (D:point)
        (C:point) [1] by StringToTactic "\n    intro_TAC !A B C D, H1;\n    ~Collinear A B D /\\  ~Collinear B D C /\\  ~Collinear D C A /\\  ~Collinear C A B      [TetraABCD] by fol H1 Tetralateral_DEF CollinearSymmetry;\n    simplify H1 - Tetralateral_DEF;\n    fol H1 Tetralateral_DEF;\n ";
|miz});;

let EasyEmptyIntersectionsTetralateralHelp = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1190:4:EasyEmptyIntersectionsTetralateralHelp:0" {miz|!(A:point) (B:point) (C:point) (D:point).
    (Tetralateral:point->point->point->point->bool) (A:point) (B:point)
    (C:point)
    (D:point)
    ==> (Open:point#point->point->bool) ((A:point),(B:point)) INTER
        (Open:point#point->point->bool) ((B:point),(C:point)) =
        {} [1] by StringToTactic "\n    intro_TAC !A B C D, H1;\n    !X. X IN Open (B, C)  ==>  X NOTIN Open (A, B)     []\n    proof\n      intro_TAC !X, BXC;\n      ~Collinear A B C /\\  Collinear B X C /\\  ~(X = B)     [] by fol H1 Tetralateral_DEF - B1';\n      ~Collinear A X B     [] by fol - CollinearSymmetry B1' NoncollinearityExtendsToLine;\n      fol - B1' NOTIN;\n    qed;\n    fol - DisjointOneNotOther;\n ";
|miz});;

let EasyEmptyIntersectionsTetralateral = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1206:4:EasyEmptyIntersectionsTetralateral:0" {miz|!(A:point) (B:point) (C:point) (D:point).
    (Tetralateral:point->point->point->point->bool) (A:point) (B:point)
    (C:point)
    (D:point)
    ==> (Open:point#point->point->bool) ((A:point),(B:point)) INTER
        (Open:point#point->point->bool) ((B:point),(C:point)) =
        {} /\
        (Open:point#point->point->bool) ((B:point),(C:point)) INTER
        (Open:point#point->point->bool) ((C:point),(D:point)) =
        {} /\
        (Open:point#point->point->bool) ((C:point),(D:point)) INTER
        (Open:point#point->point->bool) ((D:point),(A:point)) =
        {} /\
        (Open:point#point->point->bool) ((D:point),(A:point)) INTER
        (Open:point#point->point->bool) ((A:point),(B:point)) =
        {} [1] by StringToTactic "\n    intro_TAC !A B C D, H1;\n    Tetralateral B C D A  /\\  Tetralateral C D A B  /\\  Tetralateral D A B C     [] by fol H1 TetralateralSymmetry;\n    fol H1 - EasyEmptyIntersectionsTetralateralHelp;\n ";
|miz});;

let SegmentSameSideOppositeLine = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1218:4:SegmentSameSideOppositeLine:0" {miz|!(A:point) (B:point) (C:point) (D:point) (a:point->bool) (c:point->bool).
    (Quadrilateral:point->point->point->point->bool) (A:point)
    (B:point)
    (C:point)
    (D:point)
    ==> (Line:(point->bool)->bool) (a:point->bool) /\
        (A:point) IN (a:point->bool) /\
        (B:point) IN (a:point->bool)
    ==> (Line:(point->bool)->bool) (c:point->bool) /\
        (C:point) IN (c:point->bool) /\
        (D:point) IN (c:point->bool)
    ==> (A:point),(B:point) same_side (c:point->bool) \/
        (C:point),(D:point) same_side (a:point->bool) [1] by StringToTactic "\n    intro_TAC !A B C D a c, H1, a_line, c_line;\n    assume ~(C,D same_side a)     [CDnsim_a] by fol;\n    consider G such that\n    G IN a /\\  G IN Open (C, D)     [CGD] by fol - a_line SameSide_DEF;\n    G IN c /\\  Collinear G B A     [Gc] by fol c_line - BetweenLinear a_line Collinear_DEF;\n    ~Collinear B C D  /\\   ~Collinear C D A  /\\   Open (A, B) INTER Open (C, D) = {}     [quadABCD] by fol H1 Quadrilateral_DEF Tetralateral_DEF;\n    A NOTIN c /\\  B NOTIN c /\\  ~(A = G) /\\  ~(B = G)     [Distinct] by fol - c_line Collinear_DEF NOTIN Gc;\n    G NOTIN Open (A, B)     [] by fol quadABCD CGD DisjointOneNotOther;\n    A IN ray G B DIFF {G}      [] by fol Distinct Gc - IN_Ray IN_DIFF IN_SING;\n    fol c_line Gc Distinct - RaySameSide;\n ";
|miz});;

let ConvexImpliesQuad = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1237:4:ConvexImpliesQuad:0" {miz|!(A:point) (B:point) (C:point) (D:point).
    (Tetralateral:point->point->point->point->bool) (A:point) (B:point)
    (C:point)
    (D:point)
    ==> (C:point) IN
        (int_angle:point->point->point->point->bool) (D:point)
        (A:point)
        (B:point) /\
        (D:point) IN
        (int_angle:point->point->point->point->bool) (A:point)
        (B:point)
        (C:point)
    ==> (Quadrilateral:point->point->point->point->bool) (A:point)
        (B:point)
        (C:point)
        (D:point) [1] by StringToTactic "\n    intro_TAC !A B C D, H1, H2;\n    ~(A = B) /\\  ~(B = C) /\\  ~(A = D)     [TetraABCD] by fol H1 Tetralateral_DEF;\n    consider a such that\n    Line a /\\  A IN a /\\  B IN a     [a_line] by fol TetraABCD I1;\n    consider b such that\n    Line b /\\  B IN b /\\  C IN b     [b_line] by fol TetraABCD I1;\n    consider d such that\n    Line d /\\  D IN d /\\  A IN d     [d_line] by fol TetraABCD I1;\n    Open (B, C) SUBSET b  /\\   Open (A, B) SUBSET a     [BCbABa] by fol b_line a_line BetweenLinear SUBSET;\n    D,A same_side b  /\\   C,D same_side a     [] by fol H2 a_line b_line d_line InteriorUse;\n    b INTER Open (D, A) = {}  /\\   a INTER Open (C, D) = {}     [] by fol - b_line SameSide_DEF IN_INTER MEMBER_NOT_EMPTY;\n    fol H1 BCbABa - INTER_TENSOR SUBSET_REFL SUBSET_EMPTY Quadrilateral_DEF;\n ";
|miz});;

let DiagonalsIntersectImpliesConvexQuad = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1258:4:DiagonalsIntersectImpliesConvexQuad:0" {miz|!(A:point) (B:point) (C:point) (D:point) (G:point).
    ~(Collinear:point->point->point->bool) (B:point) (C:point)
     (D:point)
    ==> (G:point) IN
        (Open:point#point->point->bool) ((A:point),(C:point)) /\
        (G:point) IN
        (Open:point#point->point->bool) ((B:point),(D:point))
    ==> (ConvexQuadrilateral:point->point->point->point->bool)
        (A:point)
        (B:point)
        (C:point)
        (D:point) [1] by StringToTactic "\n    intro_TAC !A B C D G, BCDncol, DiagInt;\n    ~(B = C) /\\  ~(B = D) /\\  ~(C = D) /\\  ~(C = A) /\\  ~(A = G) /\\  ~(D = G) /\\  ~(B = G)     [Distinct] by fol BCDncol NonCollinearImpliesDistinct DiagInt B1';\n    Collinear A G C /\\  Collinear B G D     [Gcols] by fol DiagInt B1';\n    ~Collinear C D G /\\  ~Collinear B C G     [Gncols] by fol BCDncol CollinearSymmetry Distinct Gcols  NoncollinearityExtendsToLine;\n    ~Collinear C D A     [CDAncol] by fol - CollinearSymmetry Distinct Gcols  NoncollinearityExtendsToLine;\n    ~Collinear A B C /\\  ~Collinear D A G     [ABCncol] by fol Gncols - CollinearSymmetry Distinct Gcols NoncollinearityExtendsToLine;\n    ~Collinear D A B     [DABncol] by fol - CollinearSymmetry Distinct Gcols NoncollinearityExtendsToLine;\n    ~(A = B) /\\  ~(A = D)     [] by fol DABncol NonCollinearImpliesDistinct;\n    Tetralateral A B C D     [TetraABCD] by fol Distinct - BCDncol CDAncol DABncol ABCncol Tetralateral_DEF;\n    A IN ray C G DIFF {C}  /\\   B IN ray D G DIFF {D}  /\\   C IN ray A G DIFF {A}  /\\   D IN ray B G DIFF {B}     [ArCG] by fol DiagInt B1' IntervalRayEZ;\n    G IN int_angle B C D /\\  G IN int_angle C D A /\\  G IN int_angle D A B /\\  G IN int_angle A B C     [] by fol BCDncol CDAncol DABncol ABCncol DiagInt B1' ConverseCrossbar;\n    A IN int_angle B C D /\\  B IN int_angle C D A /\\  C IN int_angle D A B /\\  D IN int_angle A B C     [] by fol - ArCG WholeRayInterior;\n    fol TetraABCD - ConvexImpliesQuad ConvexQuad_DEF;\n ";
|miz});;

let DoubleNotSimImpliesDiagonalsIntersect = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1280:4:DoubleNotSimImpliesDiagonalsIntersect:0" {miz|!(A:point) (B:point) (C:point) (D:point) (l:point->bool) (m:point->bool).
    (Line:(point->bool)->bool) (l:point->bool) /\
    (A:point) IN (l:point->bool) /\
    (C:point) IN (l:point->bool)
    ==> (Line:(point->bool)->bool) (m:point->bool) /\
        (B:point) IN (m:point->bool) /\
        (D:point) IN (m:point->bool)
    ==> (Tetralateral:point->point->point->point->bool) (A:point)
        (B:point)
        (C:point)
        (D:point)
    ==> ~((B:point),(D:point) same_side (l:point->bool))
    ==> ~((A:point),(C:point) same_side (m:point->bool))
    ==> (?(G:point).
             (G:point) IN
             (Open:point#point->point->bool) ((A:point),(C:point)) INTER
             (Open:point#point->point->bool) ((B:point),(D:point))) /\
        (ConvexQuadrilateral:point->point->point->point->bool)
        (A:point)
        (B:point)
        (C:point)
        (D:point) [1] by StringToTactic "\n    intro_TAC !A B C D l m, l_line, m_line, H1, H2, H3;\n    ~Collinear A B C /\\  ~Collinear B C D /\\  ~Collinear C D A /\\  ~Collinear D A B     [TetraABCD] by fol H1 Tetralateral_DEF;\n    consider G such that\n    G IN Open (A, C) /\\  G IN m     [AGC] by fol H3 m_line SameSide_DEF;\n    G IN l     [Gl] by fol l_line - BetweenLinear;\n    A NOTIN m /\\  B NOTIN l /\\  D NOTIN l     [] by fol TetraABCD m_line l_line Collinear_DEF NOTIN;\n    ~(l = m) /\\  B IN m DIFF {G} /\\  D IN m DIFF {G}     [BDm_G] by fol - l_line NOTIN m_line Gl IN_DIFF IN_SING;\n    l INTER m = {G}     [] by fol l_line m_line - Gl AGC I1Uniqueness;\n    G IN Open (B, D)     [] by fol l_line m_line - BDm_G H2 EquivIntersection NOTIN;\n    fol AGC - IN_INTER TetraABCD DiagonalsIntersectImpliesConvexQuad;\n ";
|miz});;

let ConvexQuadImpliesDiagonalsIntersect = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1299:4:ConvexQuadImpliesDiagonalsIntersect:0" {miz|!(A:point) (B:point) (C:point) (D:point) (l:point->bool) (m:point->bool).
    (Line:(point->bool)->bool) (l:point->bool) /\
    (A:point) IN (l:point->bool) /\
    (C:point) IN (l:point->bool)
    ==> (Line:(point->bool)->bool) (m:point->bool) /\
        (B:point) IN (m:point->bool) /\
        (D:point) IN (m:point->bool)
    ==> (ConvexQuadrilateral:point->point->point->point->bool)
        (A:point)
        (B:point)
        (C:point)
        (D:point)
    ==> ~((B:point),(D:point) same_side (l:point->bool)) /\
        ~((A:point),(C:point) same_side (m:point->bool)) /\
        (?(G:point).
             (G:point) IN
             (Open:point#point->point->bool) ((A:point),(C:point)) INTER
             (Open:point#point->point->bool) ((B:point),(D:point))) /\
        ~(Quadrilateral:point->point->point->point->bool) (A:point)
         (B:point)
         (D:point)
         (C:point) [1] by StringToTactic "\n    intro_TAC !A B C D l m, l_line, m_line, ConvQuadABCD;\n    Tetralateral A B C D /\\  A IN int_angle B C D /\\  D IN int_angle A B C     [convquadABCD] by fol ConvQuadABCD ConvexQuad_DEF Quadrilateral_DEF;\n    ~(B,D same_side l)  /\\   ~(A,C same_side m)     [opp_sides] by fol convquadABCD l_line m_line InteriorOpposite;\n    consider G such that\n    G IN Open (A, C) INTER Open (B, D)     [Gexists] by fol l_line m_line convquadABCD opp_sides DoubleNotSimImpliesDiagonalsIntersect;\n    ~(Open (B, D) INTER Open (C, A) = {})     [] by fol - IN_INTER B1' MEMBER_NOT_EMPTY;\n    ~Quadrilateral A B D C     [] by fol - Quadrilateral_DEF;\n    fol opp_sides Gexists -;\n ";
|miz});;

let FourChoicesTetralateralHelp = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1317:4:FourChoicesTetralateralHelp:0" {miz|!(A:point) (B:point) (C:point) (D:point).
    (Tetralateral:point->point->point->point->bool) (A:point) (B:point)
    (C:point)
    (D:point) /\
    (C:point) IN
    (int_angle:point->point->point->point->bool) (D:point) (A:point)
    (B:point)
    ==> (ConvexQuadrilateral:point->point->point->point->bool)
        (A:point)
        (B:point)
        (C:point)
        (D:point) \/
        (C:point) IN
        (int_triangle:point->point->point->point->bool) (D:point)
        (A:point)
        (B:point) [1] by StringToTactic "\n    intro_TAC !A B C D, H1 CintDAB;\n    ~(A = B) /\\  ~(D = A) /\\  ~(A = C) /\\  ~(B = D) /\\  ~Collinear A B C /\\  ~Collinear B C D /\\  ~Collinear C D A /\\  ~Collinear D A B     [TetraABCD] by fol H1 Tetralateral_DEF;\n    consider a d such that\n    Line a /\\  A IN a /\\  B IN a  /\\ \n    Line d /\\  D IN d /\\  A IN d     [ad_line] by fol TetraABCD I1;\n    consider l m such that\n    Line l /\\  A IN l /\\  C IN l  /\\ \n    Line m /\\  B IN m /\\  D IN m     [lm_line] by fol TetraABCD I1;\n    C NOTIN a /\\  C NOTIN d /\\  B NOTIN l /\\  D NOTIN l /\\  A NOTIN m /\\  C NOTIN m /\\  ~Collinear A B D /\\  ~Collinear B D A          [tetra'] by fol TetraABCD ad_line lm_line Collinear_DEF NOTIN CollinearSymmetry;\n    ~(B,D same_side l)     [Bsim_lD] by fol CintDAB lm_line InteriorOpposite - SameSideSymmetric;\n    assume A,C same_side m     [same] by fol lm_line H1 Bsim_lD DoubleNotSimImpliesDiagonalsIntersect;\n    C,A same_side m     [Csim_mA] by fol lm_line - tetra' SameSideSymmetric;\n    C,B same_side d  /\\   C,D same_side a     [] by fol ad_line CintDAB InteriorUse;\n    C IN int_angle A B D  /\\   C IN int_angle B D A     [] by fol tetra' ad_line lm_line Csim_mA - IN_InteriorAngle;\n    fol CintDAB - IN_InteriorTriangle;\n ";
|miz});;

let FourChoicesTetralateralHelp = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1340:4:FourChoicesTetralateralHelp:0" {miz|!(A:point) (B:point) (C:point) (D:point).
    (Tetralateral:point->point->point->point->bool) (A:point) (B:point)
    (C:point)
    (D:point) /\
    (C:point) IN
    (int_angle:point->point->point->point->bool) (D:point) (A:point)
    (B:point)
    ==> (ConvexQuadrilateral:point->point->point->point->bool)
        (A:point)
        (B:point)
        (C:point)
        (D:point) \/
        (C:point) IN
        (int_triangle:point->point->point->point->bool) (D:point)
        (A:point)
        (B:point) [1] by StringToTactic "\n    intro_TAC !A B C D, H1 CintDAB;\n    ~(A = B) /\\  ~(D = A) /\\  ~(A = C) /\\  ~(B = D) /\\  ~Collinear A B C /\\  ~Collinear B C D /\\  ~Collinear C D A /\\  ~Collinear D A B     [TetraABCD] by fol H1 Tetralateral_DEF;\n    consider a d such that\n    Line a /\\  A IN a /\\  B IN a  /\\ \n    Line d /\\  D IN d /\\  A IN d     [ad_line] by fol TetraABCD I1;\n    consider l m such that\n    Line l /\\  A IN l /\\  C IN l  /\\ \n    Line m /\\  B IN m /\\  D IN m     [lm_line] by fol TetraABCD I1;\n    C NOTIN a /\\  C NOTIN d /\\  B NOTIN l /\\  D NOTIN l /\\  A NOTIN m /\\  C NOTIN m /\\  ~Collinear A B D /\\  ~Collinear B D A          [tetra'] by fol TetraABCD ad_line lm_line Collinear_DEF NOTIN CollinearSymmetry;\n    ~(B,D same_side l)     [Bsim_lD] by fol CintDAB lm_line InteriorOpposite - SameSideSymmetric;\n    assume A,C same_side m     [same] by fol lm_line H1 Bsim_lD  DoubleNotSimImpliesDiagonalsIntersect;\n    C,A same_side m     [Csim_mA] by fol lm_line - tetra' SameSideSymmetric;\n    C,B same_side d  /\\   C,D same_side a     [] by fol ad_line CintDAB InteriorUse;\n    C IN int_angle A B D  /\\   C IN int_angle B D A     [] by fol tetra' ad_line lm_line Csim_mA - IN_InteriorAngle;\n    fol CintDAB - IN_InteriorTriangle;\n ";
|miz});;

let InteriorTriangleSymmetry = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1363:4:InteriorTriangleSymmetry:0" {miz|!(A:point) (B:point) (C:point) (P:point).
    (P:point) IN
    (int_triangle:point->point->point->point->bool) (A:point) (B:point)
    (C:point)
    ==> (P:point) IN
        (int_triangle:point->point->point->point->bool) (B:point)
        (C:point)
        (A:point) [1] by StepToTactic " fol IN_InteriorTriangle";
|miz});;

let FourChoicesTetralateral = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1367:4:FourChoicesTetralateral:0" {miz|!(A:point) (B:point) (C:point) (D:point) (a:point->bool).
    (Tetralateral:point->point->point->point->bool) (A:point) (B:point)
    (C:point)
    (D:point)
    ==> (Line:(point->bool)->bool) (a:point->bool) /\
        (A:point) IN (a:point->bool) /\
        (B:point) IN (a:point->bool)
    ==> (C:point),(D:point) same_side (a:point->bool)
    ==> (ConvexQuadrilateral:point->point->point->point->bool)
        (A:point)
        (B:point)
        (C:point)
        (D:point) \/
        (ConvexQuadrilateral:point->point->point->point->bool)
        (A:point)
        (B:point)
        (D:point)
        (C:point) \/
        (D:point) IN
        (int_triangle:point->point->point->point->bool) (A:point)
        (B:point)
        (C:point) \/
        (C:point) IN
        (int_triangle:point->point->point->point->bool) (D:point)
        (A:point)
        (B:point) [1] by StringToTactic "\n    intro_TAC !A B C D a, H1, a_line, Csim_aD;\n     ~(A = B) /\\  ~Collinear A B C /\\  ~Collinear C D A /\\  ~Collinear D A B /\\  Tetralateral A B D C     [TetraABCD] by fol H1 Tetralateral_DEF TetralateralSymmetry;\n    ~Collinear C A D /\\  C NOTIN a /\\  D NOTIN a     [notCDa] by fol TetraABCD CollinearSymmetry a_line Collinear_DEF NOTIN;\n    C IN int_angle D A B  \\/  D IN int_angle C A B     [] by fol TetraABCD a_line - Csim_aD AngleOrdering;\n    case_split CintDAB | DintCAB     by fol -;\n    suppose C IN int_angle D A B;\n      ConvexQuadrilateral A B C D  \\/  C IN int_triangle D A B     [] by fol H1 - FourChoicesTetralateralHelp;\n      fol -;\n    end;\n    suppose D IN int_angle C A B;\n      ConvexQuadrilateral A B D C  \\/  D IN int_triangle C A B     [] by fol TetraABCD - FourChoicesTetralateralHelp;\n      fol - InteriorTriangleSymmetry;\n    end;\n ";
|miz});;

let QuadrilateralSymmetry = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1390:4:QuadrilateralSymmetry:0" {miz|!(A:point) (B:point) (C:point) (D:point).
    (Quadrilateral:point->point->point->point->bool) (A:point)
    (B:point)
    (C:point)
    (D:point)
    ==> (Quadrilateral:point->point->point->point->bool) (B:point)
        (C:point)
        (D:point)
        (A:point) /\
        (Quadrilateral:point->point->point->point->bool) (C:point)
        (D:point)
        (A:point)
        (B:point) /\
        (Quadrilateral:point->point->point->point->bool) (D:point)
        (A:point)
        (B:point)
        (C:point) [1] by StepToTactic " fol Quadrilateral_DEF INTER_COMM TetralateralSymmetry Quadrilateral_DEF";
|miz});;

let FiveChoicesQuadrilateral = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1395:4:FiveChoicesQuadrilateral:0" {miz|!(A:point) (B:point) (C:point) (D:point) (l:point->bool) (m:point->bool).
    (Quadrilateral:point->point->point->point->bool) (A:point)
    (B:point)
    (C:point)
    (D:point)
    ==> (Line:(point->bool)->bool) (l:point->bool) /\
        (A:point) IN (l:point->bool) /\
        (C:point) IN (l:point->bool) /\
        (Line:(point->bool)->bool) (m:point->bool) /\
        (B:point) IN (m:point->bool) /\
        (D:point) IN (m:point->bool)
    ==> ((ConvexQuadrilateral:point->point->point->point->bool)
         (A:point)
         (B:point)
         (C:point)
         (D:point) \/
         (A:point) IN
         (int_triangle:point->point->point->point->bool) (B:point)
         (C:point)
         (D:point) \/
         (B:point) IN
         (int_triangle:point->point->point->point->bool) (C:point)
         (D:point)
         (A:point) \/
         (C:point) IN
         (int_triangle:point->point->point->point->bool) (D:point)
         (A:point)
         (B:point) \/
         (D:point) IN
         (int_triangle:point->point->point->point->bool) (A:point)
         (B:point)
         (C:point)) /\
        (~((B:point),(D:point) same_side (l:point->bool)) \/
         ~((A:point),(C:point) same_side (m:point->bool))) [1] by StringToTactic "\n    intro_TAC !A B C D l m, H1, lm_line;\n    Tetralateral A B C D     [H1Tetra] by fol H1 Quadrilateral_DEF;\n    ~(A = B) /\\  ~(A = D) /\\  ~(B = C) /\\  ~(C = D)     [Distinct] by fol H1Tetra Tetralateral_DEF;\n    consider a c such that\n    Line a /\\  A IN a /\\  B IN a  /\\ \n    Line c /\\  C IN c /\\  D IN c     [ac_line] by fol Distinct I1;\n    Quadrilateral C D A B  /\\   Tetralateral C D A B     [tetraCDAB] by fol H1 QuadrilateralSymmetry Quadrilateral_DEF;\n    ~ConvexQuadrilateral A B D C  /\\   ~ConvexQuadrilateral C D B A     [notconvquad] by fol Distinct I1 H1 - ConvexQuadImpliesDiagonalsIntersect;\n    ConvexQuadrilateral A B C D  \\/  A IN int_triangle B C D  \\/\n    B IN int_triangle C D A  \\/  C IN int_triangle D A B  \\/\n    D IN int_triangle A B C     [5choices]\n    proof\n      A,B same_side c  \\/  C,D same_side a     [2pos] by fol H1 ac_line SegmentSameSideOppositeLine;\n      assume A,B same_side c     [Asym_cB] by fol 2pos H1Tetra ac_line notconvquad FourChoicesTetralateral;\n      ConvexQuadrilateral C D A B  \\/  B IN int_triangle C D A  \\/\n      A IN int_triangle B C D     [X1] by fol tetraCDAB ac_line - notconvquad FourChoicesTetralateral;\n      fol - QuadrilateralSymmetry ConvexQuad_DEF;\n    qed;\n    ~(B,D same_side l) \\/ ~(A,C same_side m)     [] by fol - lm_line ConvexQuadImpliesDiagonalsIntersect IN_InteriorTriangle InteriorAngleSymmetry InteriorOpposite;\n    fol 5choices -;\n ";
|miz});;

let IntervalSymmetry = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1427:4:IntervalSymmetry:0" {miz|!(A:point) (B:point).
    (Open:point#point->point->bool) ((A:point),(B:point)) =
    (Open:point#point->point->bool) ((B:point),(A:point)) [1] by StepToTactic " fol B1' EXTENSION";
|miz});;

let SegmentSymmetry = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1431:4:SegmentSymmetry:0" {miz|!(A:point) (B:point).
    (seg:point->point->point->bool) (A:point) (B:point) =
    (seg:point->point->point->bool) (B:point) (A:point) [1] by StepToTactic " fol Segment_DEF INSERT_COMM IntervalSymmetry";
|miz});;

let C1OppositeRay = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1435:4:C1OppositeRay:0" {miz|!(O:point) (P:point) (s:point->bool).
    (Segment:(point->bool)->bool) (s:point->bool) /\
    ~((O:point) = (P:point))
    ==> (?(Q:point).
             (P:point) IN
             (Open:point#point->point->bool) ((O:point),(Q:point)) /\
             (seg:point->point->point->bool) (P:point) (Q:point) ===
             (s:point->bool)) [1] by StringToTactic "\n    intro_TAC !O P s, H1;\n    consider Z such that\n    P IN Open (O, Z)  /\\   ~(P = Z)     [OPZ] by fol H1 B2' B1';\n    consider Q such that\n    Q IN ray P Z DIFF {P} /\\  seg P Q === s     [PQeq] by fol H1 - C1;\n    P IN Open (Q, O)     [] by fol OPZ - OppositeRaysIntersect1pointHelp;\n    fol - B1' PQeq;\n ";
|miz});;

let OrderedCongruentSegments = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1449:4:OrderedCongruentSegments:0" {miz|!(A:point) (B:point) (C:point) (D:point) (G:point).
    ~((A:point) = (C:point)) /\ ~((D:point) = (G:point))
    ==> (seg:point->point->point->bool) (A:point) (C:point) ===
        (seg:point->point->point->bool) (D:point) (G:point)
    ==> (B:point) IN
        (Open:point#point->point->bool) ((A:point),(C:point))
    ==> (?(E:point).
             (E:point) IN
             (Open:point#point->point->bool) ((D:point),(G:point)) /\
             (seg:point->point->point->bool) (A:point) (B:point) ===
             (seg:point->point->point->bool) (D:point) (E:point)) [1] by StringToTactic "\n    intro_TAC !A B C D G, H1, H2, H3;\n    Segment (seg A B) /\\  Segment (seg A C) /\\  Segment (seg B C) /\\  Segment (seg D G)     [segs] by fol H3 B1' H1 SEGMENT;\n    seg D G === seg A C     [DGeqAC] by fol - H2 C2Symmetric;\n    consider E such that\n    E IN ray D G DIFF {D} /\\  seg D E === seg A B     [DEeqAB] by fol segs H1 C1;\n    ~(E = D) /\\  Collinear D E G /\\  D NOTIN Open (G, E)     [ErDG] by fol - IN_DIFF IN_SING IN_Ray B1' CollinearSymmetry NOTIN;\n    consider G' such that\n    E IN Open (D, G') /\\  seg E G' === seg B C     [DEG'] by fol segs - C1OppositeRay;\n    seg D G' === seg A C     [DG'eqAC] by fol DEG' H3 DEeqAB C3;\n    Segment (seg D G') /\\  Segment (seg D E)     [] by fol DEG' B1' SEGMENT;\n    seg A C === seg D G' /\\  seg A B === seg D E     [ABeqDE] by fol segs - DG'eqAC C2Symmetric DEeqAB;\n    G' IN ray D E DIFF {D}  /\\   G IN ray D E DIFF {D}     [] by fol DEG' IntervalRayEZ ErDG IN_Ray H1 IN_DIFF IN_SING;\n    G' = G     [] by fol ErDG segs - DG'eqAC DGeqAC C1;\n    fol - DEG' ABeqDE;\n ";
|miz});;

let SegmentSubtraction = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1471:4:SegmentSubtraction:0" {miz|!(A:point) (B:point) (C:point) (A':point) (B':point) (C':point).
    (B:point) IN (Open:point#point->point->bool) ((A:point),(C:point)) /\
    (B':point) IN
    (Open:point#point->point->bool) ((A':point),(C':point))
    ==> (seg:point->point->point->bool) (A:point) (B:point) ===
        (seg:point->point->point->bool) (A':point) (B':point)
    ==> (seg:point->point->point->bool) (A:point) (C:point) ===
        (seg:point->point->point->bool) (A':point) (C':point)
    ==> (seg:point->point->point->bool) (B:point) (C:point) ===
        (seg:point->point->point->bool) (B':point) (C':point) [1] by StringToTactic "\n    intro_TAC !A B C A' B' C', H1, H2, H3;\n    ~(A = B) /\\  ~(A = C) /\\  Collinear A B C /\\  Segment (seg A' C') /\\  Segment (seg B' C')     [Distinct] by fol H1 B1' SEGMENT;\n    consider Q such that\n    B IN Open (A, Q)  /\\   seg B Q === seg B' C'     [defQ] by fol - C1OppositeRay;\n    seg A Q === seg A' C'     [AQ_A'C'] by fol H1 H2 - C3;\n    ~(A = Q)  /\\   Collinear A B Q  /\\   A NOTIN Open (C, B)  /\\   A NOTIN Open (Q, B)     []\n    proof     simplify defQ B1' NOTIN;     fol defQ B1' H1 B3';     qed;\n    C IN ray A B DIFF {A}  /\\   Q IN ray A B DIFF {A}     [] by fol Distinct - IN_Ray IN_DIFF IN_SING;\n    fol defQ Distinct - AQ_A'C' H3 C1;\n ";
|miz});;

let SegmentOrderingUse = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1489:4:SegmentOrderingUse:0" {miz|!(A:point) (B:point) (s:point->bool).
    (Segment:(point->bool)->bool) (s:point->bool) /\
    ~((A:point) = (B:point))
    ==> (s:point->bool) <__
        (seg:point->point->point->bool) (A:point) (B:point)
    ==> (?(G:point).
             (G:point) IN
             (Open:point#point->point->bool) ((A:point),(B:point)) /\
             (s:point->bool) ===
             (seg:point->point->point->bool) (A:point) (G:point)) [1] by StringToTactic "\n    intro_TAC !A B s, H1, H2;\n    consider A' B' G' such that\n    seg A B = seg A' B'  /\\   G' IN Open (A', B')  /\\   s === seg A' G'     [H2'] by fol H2 SegmentOrdering_DEF;\n    ~(A' = G') /\\  ~(A' = B')  /\\   seg A' B' === seg A B     [A'notB'G'] by fol - B1' H1 SEGMENT C2Reflexive;\n    consider G such that\n    G IN Open (A, B)  /\\   seg A' G' === seg A G     [AGB] by fol A'notB'G' H1 H2' -  OrderedCongruentSegments;\n    s === seg A G     [] by fol H1 A'notB'G' - B1' SEGMENT H2' C2Transitive;\n    fol AGB -;\n ";
|miz});;

let SegmentTrichotomy1 = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1505:4:SegmentTrichotomy1:0" {miz|!(s:point->bool) (t:point->bool).
    (s:point->bool) <__ (t:point->bool)
    ==> ~((s:point->bool) === (t:point->bool)) [1] by StringToTactic "\n    intro_TAC !s t, H1;\n    consider A B G such that\n    Segment s /\\  t = seg A B /\\  G IN Open (A, B) /\\  s === seg A G     [H1'] by fol H1 SegmentOrdering_DEF;\n    ~(A = G) /\\  ~(A = B) /\\  ~(G = B)     [Distinct] by fol H1' B1';\n    seg A B === seg A B     [ABrefl] by fol - SEGMENT C2Reflexive;\n    G IN ray A B DIFF {A}  /\\   B IN ray A B DIFF {A}     [] by fol H1' IntervalRay EndpointInRay Distinct IN_DIFF IN_SING;\n    ~(seg A G === seg A B)  /\\  seg A G === s     [] by fol Distinct SEGMENT - ABrefl C1 H1' C2Symmetric;\n    fol Distinct H1' SEGMENT - C2Transitive;\n ";
|miz});;

let SegmentTrichotomy2 = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1520:4:SegmentTrichotomy2:0" {miz|!(s:point->bool) (t:point->bool) (u:point->bool).
    (s:point->bool) <__ (t:point->bool) /\
    (Segment:(point->bool)->bool) (u:point->bool) /\
    (t:point->bool) === (u:point->bool)
    ==> (s:point->bool) <__ (u:point->bool) [1] by StringToTactic "\n    intro_TAC !s t u, H1 H2;\n    consider A B P such that\n    Segment s  /\\   t = seg A B  /\\   P IN Open (A, B)  /\\   s === seg A P     [H1'] by fol H1 SegmentOrdering_DEF;\n    ~(A = B) /\\  ~(A = P)     [Distinct] by fol - B1';\n    consider X Y such that\n    u = seg X Y /\\  ~(X = Y)     [uXY] by fol H2 SEGMENT;\n    consider Q such that\n    Q IN Open (X, Y)  /\\   seg A P === seg X Q     [XQY] by fol Distinct - H1' H2 OrderedCongruentSegments;\n    ~(X = Q)  /\\   s === seg X Q     [] by fol - B1' H1' Distinct SEGMENT XQY C2Transitive;\n    fol H1' uXY XQY - SegmentOrdering_DEF;\n ";
|miz});;

let SegmentOrderTransitivity = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1537:4:SegmentOrderTransitivity:0" {miz|!(s:point->bool) (t:point->bool) (u:point->bool).
    (s:point->bool) <__ (t:point->bool) /\
    (t:point->bool) <__ (u:point->bool)
    ==> (s:point->bool) <__ (u:point->bool) [1] by StringToTactic "\n    intro_TAC !s t u, H1;\n    consider A B G such that\n    u = seg A B  /\\   G IN Open (A, B)  /\\   t === seg A G     [H1'] by fol H1 SegmentOrdering_DEF;\n    ~(A = B) /\\  ~(A = G) /\\  Segment s     [Distinct] by fol H1'  B1' H1 SegmentOrdering_DEF;\n    s <__ seg A G     [] by fol H1 H1' Distinct SEGMENT SegmentTrichotomy2;\n    consider F such that\n    F IN Open (A, G) /\\  s === seg A F     [AFG] by fol Distinct - SegmentOrderingUse;\n    F IN Open (A, B)     [] by fol H1' IntervalsAreConvex - SUBSET;\n    fol Distinct H1' - AFG SegmentOrdering_DEF;\n ";
|miz});;

let SegmentTrichotomy = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1553:4:SegmentTrichotomy:0" {miz|!(s:point->bool) (t:point->bool).
    (Segment:(point->bool)->bool) (s:point->bool) /\
    (Segment:(point->bool)->bool) (t:point->bool)
    ==> ((s:point->bool) === (t:point->bool) \/
         (s:point->bool) <__ (t:point->bool) \/
         (t:point->bool) <__ (s:point->bool)) /\
        ~((s:point->bool) === (t:point->bool) /\
          (s:point->bool) <__ (t:point->bool)) /\
        ~((s:point->bool) === (t:point->bool) /\
          (t:point->bool) <__ (s:point->bool)) /\
        ~((s:point->bool) <__ (t:point->bool) /\
          (t:point->bool) <__ (s:point->bool)) [1] by StringToTactic "\n    intro_TAC !s t, H1;\n    ~(s === t  /\\   s <__ t)     [Not12] by fol - SegmentTrichotomy1;\n    ~(s === t  /\\   t <__ s)     [Not13] by fol H1 - SegmentTrichotomy1 C2Symmetric;\n    ~(s <__ t  /\\   t <__ s)     [Not23] by fol H1 - SegmentOrderTransitivity SegmentTrichotomy1 H1 C2Reflexive;\n    consider O P such that\n    s = seg O P  /\\   ~(O = P)     [sOP] by fol H1 SEGMENT;\n    consider Q such that\n    Q IN ray O P DIFF {O}  /\\   seg O Q === t     [QrOP] by fol H1 - C1;\n    O NOTIN Open (Q, P)  /\\   Collinear O P Q   /\\   ~(O = Q)     [notQOP] by fol - IN_DIFF IN_SING IN_Ray;\n    s === seg O P  /\\   t === seg O Q  /\\   seg O Q === t  /\\   seg O P === s     [stOPQ] by fol H1 sOP - SEGMENT QrOP C2Reflexive C2Symmetric;\n    assume ~(Q = P) [notQP] by fol stOPQ sOP QrOP Not12 Not13 Not23;\n    P IN Open (O, Q)  \\/  Q IN Open (O, P)     [] by fol sOP - notQOP B3' B1' NOTIN;\n    s <__ seg O Q  \\/  t <__ seg O P     [] by fol H1 - stOPQ SegmentOrdering_DEF;\n    s <__ t  \\/  t <__ s     [] by fol - H1 stOPQ SegmentTrichotomy2;\n    fol - Not12 Not13 Not23;\n ";
|miz});;


let C4Uniqueness = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1578:4:C4Uniqueness:0" {miz|!(O:point) (A:point) (B:point) (P:point) (l:point->bool).
    (Line:(point->bool)->bool) (l:point->bool) /\
    (O:point) IN (l:point->bool) /\
    (A:point) IN (l:point->bool) /\
    ~((O:point) = (A:point))
    ==> (B:point) NOTIN (l:point->bool) /\
        (P:point) NOTIN (l:point->bool) /\
        (P:point),(B:point) same_side (l:point->bool)
    ==> (angle:point->point->point->point->bool) (A:point) (O:point)
        (P:point) ===
        (angle:point->point->point->point->bool) (A:point) (O:point)
        (B:point)
    ==> (ray:point->point->point->bool) (O:point) (B:point) =
        (ray:point->point->point->bool) (O:point) (P:point) [1] by StringToTactic "\n    intro_TAC !O A B P l, H1, H2, H3;\n    ~(O = B) /\\  ~(O = P) /\\  Ray (ray O B) /\\  Ray (ray O P)     [Distinct] by fol H2 H1 NOTIN RAY;\n    ~Collinear A O B  /\\   B,B same_side l     [Bsim_lB] by fol H1 H2 I1 Collinear_DEF NOTIN SameSideReflexive;\n    Angle (angle A O B)  /\\   angle A O B === angle A O B     [] by fol - ANGLE C5Reflexive;\n    fol - H1 H2 Distinct Bsim_lB H3 C4;\n ";
|miz});;

let AngleSymmetry = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1592:4:AngleSymmetry:0" {miz|!(A:point) (O:point) (B:point).
    (angle:point->point->point->point->bool) (A:point) (O:point)
    (B:point) =
    (angle:point->point->point->point->bool) (B:point) (O:point)
    (A:point) [1] by StepToTactic " fol Angle_DEF UNION_COMM";
|miz});;

let TriangleCongSymmetry = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1596:4:TriangleCongSymmetry:0" {miz|!(A:point) (B:point) (C:point) (A':point) (B':point) (C':point).
    (A:point),(B:point),(C:point) cong (A':point),(B':point),(C':point)
    ==> (A:point),(C:point),(B:point) cong
        (A':point),(C':point),(B':point) /\
        (B:point),(A:point),(C:point) cong
        (B':point),(A':point),(C':point) /\
        (B:point),(C:point),(A:point) cong
        (B':point),(C':point),(A':point) /\
        (C:point),(A:point),(B:point) cong
        (C':point),(A':point),(B':point) /\
        (C:point),(B:point),(A:point) cong
        (C':point),(B':point),(A':point) [1] by StringToTactic "\n    intro_TAC !A B C A' B' C', H1;\n    ~Collinear A B C /\\  ~Collinear A' B' C' /\\ \n    seg A B === seg A' B' /\\  seg A C === seg A' C' /\\  seg B C === seg B' C' /\\ \n    angle A B C === angle A' B' C' /\\  angle B C A === angle B' C' A' /\\  angle C A B === angle C' A' B'     [H1'] by fol H1 TriangleCong_DEF;\n    seg B A === seg B' A' /\\  seg C A === seg C' A' /\\  seg C B === seg C' B'     [segments] by fol H1' SegmentSymmetry;\n    angle C B A === angle C' B' A' /\\  angle A C B === angle A' C' B' /\\  angle B A C === angle B' A' C'     [] by fol H1' AngleSymmetry;\n    fol CollinearSymmetry H1' segments - TriangleCong_DEF;\n ";
|miz});;

let SAS = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1612:4:SAS:0" {miz|!(A:point) (B:point) (C:point) (A':point) (B':point) (C':point).
    ~(Collinear:point->point->point->bool) (A:point) (B:point)
     (C:point) /\
    ~(Collinear:point->point->point->bool) (A':point) (B':point)
     (C':point)
    ==> (seg:point->point->point->bool) (B:point) (A:point) ===
        (seg:point->point->point->bool) (B':point) (A':point) /\
        (seg:point->point->point->bool) (B:point) (C:point) ===
        (seg:point->point->point->bool) (B':point) (C':point)
    ==> (angle:point->point->point->point->bool) (A:point) (B:point)
        (C:point) ===
        (angle:point->point->point->point->bool) (A':point) (B':point)
        (C':point)
    ==> (A:point),(B:point),(C:point) cong
        (A':point),(B':point),(C':point) [1] by StringToTactic "\n    intro_TAC !A B C A' B' C', H1, H2, H3;\n    ~(A = B) /\\  ~(A = C) /\\  ~(A' = C')     [Distinct] by fol H1 NonCollinearImpliesDistinct;\n    consider c such that\n    Line c /\\  A IN c /\\  B IN c     [c_line] by fol Distinct I1;\n    C NOTIN c     [notCc] by fol H1 c_line Collinear_DEF NOTIN;\n    angle B C A === angle B' C' A'     [BCAeq] by fol H1 H2 H3 C6;\n    angle B A C === angle B' A' C'     [BACeq] by fol H1 CollinearSymmetry H2 H3 AngleSymmetry C6;\n    consider Y such that\n    Y IN ray A C DIFF {A}  /\\   seg A Y === seg A' C'     [YrAC] by fol Distinct SEGMENT C1;\n    Y NOTIN c  /\\   Y,C same_side c     [Ysim_cC] by fol c_line notCc - RaySameSide;\n    ~Collinear Y A B     [YABncol] by fol Distinct c_line - NonCollinearRaa CollinearSymmetry;\n    ray A Y = ray A C  /\\   angle Y A B = angle C A B     [] by fol Distinct YrAC RayWellDefined Angle_DEF;\n    angle Y A B === angle C' A' B'     [] by fol BACeq - AngleSymmetry;\n    angle A B Y === angle A' B' C'     [ABYeq] by fol YABncol H1 CollinearSymmetry H2 SegmentSymmetry YrAC - C6;\n    Angle (angle A B C) /\\  Angle (angle A' B' C') /\\  Angle (angle A B Y)     [] by fol H1 CollinearSymmetry YABncol ANGLE;\n    angle A B Y === angle A B C     [ABYeqABC] by fol - ABYeq - H3 C5Symmetric C5Transitive;\n    ray B C = ray B Y  /\\   ~(Y = B)  /\\   Y IN ray B C     [] by fol c_line Distinct notCc Ysim_cC ABYeqABC C4Uniqueness NOTIN - EndpointInRay;\n    Collinear B C Y  /\\   Collinear A C Y     [ABCYcol] by fol - YrAC IN_DIFF IN_SING IN_Ray;\n    C = Y     [] by fol H1 ABCYcol TwoSidesTriangle1Intersection;\n    seg A C === seg A' C'     [] by fol - YrAC;\n    fol H1 H2 SegmentSymmetry - H3 BCAeq BACeq AngleSymmetry TriangleCong_DEF;\n ";
|miz});;

let ASA = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1642:4:ASA:0" {miz|!(A:point) (B:point) (C:point) (A':point) (B':point) (C':point).
    ~(Collinear:point->point->point->bool) (A:point) (B:point)
     (C:point) /\
    ~(Collinear:point->point->point->bool) (A':point) (B':point)
     (C':point)
    ==> (seg:point->point->point->bool) (A:point) (C:point) ===
        (seg:point->point->point->bool) (A':point) (C':point)
    ==> (angle:point->point->point->point->bool) (C:point) (A:point)
        (B:point) ===
        (angle:point->point->point->point->bool) (C':point) (A':point)
        (B':point) /\
        (angle:point->point->point->point->bool) (B:point) (C:point)
        (A:point) ===
        (angle:point->point->point->point->bool) (B':point) (C':point)
        (A':point)
    ==> (A:point),(B:point),(C:point) cong
        (A':point),(B':point),(C':point) [1] by StringToTactic "\n    intro_TAC !A B C A' B' C', H1, H2, H3;\n    ~(A = B) /\\  ~(A = C) /\\  ~(B = C) /\\  ~(A' = B') /\\  ~(A' = C') /\\  ~(B' = C') /\\ \n    Segment (seg C' B')     [Distinct] by fol H1 NonCollinearImpliesDistinct SEGMENT;\n    consider D such that\n    D IN ray C B DIFF {C}  /\\   seg C D === seg C' B'  /\\   ~(D = C)     [DrCB] by fol - C1 IN_DIFF IN_SING;\n    Collinear C B D     [CBDcol] by fol - IN_DIFF IN_SING IN_Ray;\n    ~Collinear D C A /\\  Angle (angle C A D) /\\  Angle (angle C' A' B') /\\  Angle (angle C A B)     [DCAncol] by fol H1 CollinearSymmetry - DrCB NoncollinearityExtendsToLine H1 ANGLE;\n    consider b such that\n    Line b /\\  A IN b /\\  C IN b     [b_line] by fol Distinct I1;\n    B NOTIN b /\\  ~(D = A)     [notBb] by fol H1 - Collinear_DEF NOTIN DCAncol NonCollinearImpliesDistinct;\n    D NOTIN b  /\\   D,B same_side b     [Dsim_bB] by fol b_line - DrCB RaySameSide;\n    ray C D = ray C B     [] by fol Distinct DrCB RayWellDefined;\n    angle D C A === angle B' C' A'     [] by fol H3 - Angle_DEF;\n    D,C,A cong B',C',A'     [] by fol DCAncol H1 CollinearSymmetry DrCB H2 SegmentSymmetry - SAS;\n    angle C A D === angle C' A' B'     [] by fol - TriangleCong_DEF;\n    angle C A D === angle C A B     [] by fol DCAncol - H3 C5Symmetric C5Transitive;\n    ray A B = ray A D  /\\   D IN ray A B     [] by fol b_line Distinct notBb Dsim_bB - C4Uniqueness notBb EndpointInRay;\n    Collinear A B D     [ABDcol] by fol - IN_Ray;\n    D = B     [] by fol H1 CBDcol ABDcol CollinearSymmetry TwoSidesTriangle1Intersection;\n    seg C B === seg C' B'     [] by fol - DrCB;\n    B,C,A cong B',C',A'     [] by fol H1 CollinearSymmetry - H2 SegmentSymmetry H3 SAS;\n    fol - TriangleCongSymmetry;\n ";
|miz});;

let AngleSubtraction = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1673:4:AngleSubtraction:0" {miz|!(A:point) (O:point) (B:point) (A':point) (O':point) (B':point) (G:point) 
    (G':point).
    (G:point) IN
    (int_angle:point->point->point->point->bool) (A:point) (O:point)
    (B:point) /\
    (G':point) IN
    (int_angle:point->point->point->point->bool) (A':point) (O':point)
    (B':point)
    ==> (angle:point->point->point->point->bool) (A:point) (O:point)
        (B:point) ===
        (angle:point->point->point->point->bool) (A':point) (O':point)
        (B':point) /\
        (angle:point->point->point->point->bool) (A:point) (O:point)
        (G:point) ===
        (angle:point->point->point->point->bool) (A':point) (O':point)
        (G':point)
    ==> (angle:point->point->point->point->bool) (G:point) (O:point)
        (B:point) ===
        (angle:point->point->point->point->bool) (G':point) (O':point)
        (B':point) [1] by StringToTactic "\n    intro_TAC !A O B A' O' B' G G', H1, H2;\n    ~Collinear A O B /\\  ~Collinear A' O' B'     [A'O'B'ncol] by fol H1 IN_InteriorAngle;\n    ~(A = O) /\\  ~(O = B) /\\  ~(G = O) /\\  ~(G' = O') /\\  Segment (seg O' A') /\\  Segment (seg O' B')     [Distinct] by fol - NonCollinearImpliesDistinct H1 InteriorEZHelp SEGMENT;\n   consider X Y such that\n   X IN ray O A DIFF {O}  /\\   seg O X === seg O' A'  /\\   Y IN ray O B DIFF {O}  /\\   seg O Y === seg O' B'     [XYexists] by fol - C1;\n    G IN int_angle X O Y     [GintXOY] by fol H1 XYexists InteriorWellDefined InteriorAngleSymmetry;\n    consider H H' such that\n    H IN Open (X, Y)  /\\   H IN ray O G DIFF {O}  /\\ \n    H' IN Open (A', B')  /\\   H' IN ray O' G' DIFF {O'}     [Hexists] by fol - H1 Crossbar_THM;\n    H IN int_angle X O Y  /\\   H' IN int_angle A' O' B'     [HintXOY] by fol GintXOY H1 - WholeRayInterior;\n    ray O X = ray O A  /\\   ray O Y = ray O B  /\\   ray O H = ray O G  /\\   ray O' H' = ray O' G'     [Orays] by fol Distinct XYexists Hexists RayWellDefined;\n    angle X O Y === angle A' O' B'  /\\   angle X O H === angle A' O' H'     [H2'] by fol H2 - Angle_DEF;\n    ~Collinear X O Y     [] by fol GintXOY IN_InteriorAngle;\n    X,O,Y cong A',O',B'     [] by fol - A'O'B'ncol H2' XYexists SAS;\n    seg X Y === seg A' B'  /\\   angle O Y X === angle O' B' A'  /\\   angle Y X O === angle B' A' O'     [XOYcong] by fol - TriangleCong_DEF;\n    ~Collinear O H X /\\  ~Collinear O' H' A' /\\  ~Collinear O Y H /\\  ~Collinear O' B' H'     [OHXncol] by fol HintXOY InteriorEZHelp InteriorAngleSymmetry CollinearSymmetry;\n    ray X H = ray X Y  /\\   ray A' H' = ray A' B'  /\\   ray Y H = ray Y X  /\\   ray B' H' = ray B' A'     [Hrays] by fol Hexists B1' IntervalRay;\n    angle H X O === angle H' A' O'     [] by fol XOYcong - Angle_DEF;\n    O,H,X cong O',H',A'     [] by fol OHXncol XYexists - H2' ASA;\n    seg X H === seg A' H'     [] by fol - TriangleCong_DEF SegmentSymmetry;\n    seg H Y === seg H' B'     [] by fol Hexists XOYcong - SegmentSubtraction;\n    seg Y O  === seg B' O'  /\\   seg Y H === seg B' H'     [YHeq] by fol XYexists - SegmentSymmetry;\n    angle O Y H === angle O' B' H'     [] by fol XOYcong Hrays Angle_DEF;\n    O,Y,H cong O',B',H'     [] by fol OHXncol YHeq - SAS;\n  angle H O Y === angle H' O' B'     [] by fol - TriangleCong_DEF;\n  fol - Orays Angle_DEF;\n ";
|miz});;

let OrderedCongruentAngles = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1708:4:OrderedCongruentAngles:0" {miz|!(A:point) (O:point) (B:point) (A':point) (O':point) (B':point) (G:point).
    ~(Collinear:point->point->point->bool) (A':point) (O':point)
     (B':point) /\
    (angle:point->point->point->point->bool) (A:point) (O:point)
    (B:point) ===
    (angle:point->point->point->point->bool) (A':point) (O':point)
    (B':point) /\
    (G:point) IN
    (int_angle:point->point->point->point->bool) (A:point) (O:point)
    (B:point)
    ==> (?(G':point).
             (G':point) IN
             (int_angle:point->point->point->point->bool) (A':point)
             (O':point)
             (B':point) /\
             (angle:point->point->point->point->bool) (A:point)
             (O:point)
             (G:point) ===
             (angle:point->point->point->point->bool) (A':point)
             (O':point)
             (G':point)) [1] by StringToTactic "\n    intro_TAC !A O B A' O' B' G, H1 H2 H3;\n    ~Collinear A O B     [AOBncol] by fol H3 IN_InteriorAngle;\n    ~(A = O) /\\  ~(O = B) /\\  ~(A' = B') /\\  ~(O = G) /\\  Segment (seg O' A') /\\  Segment (seg O' B')     [Distinct] by fol AOBncol H1 NonCollinearImpliesDistinct H3 InteriorEZHelp SEGMENT;\n    consider X Y such that\n    X IN ray O A DIFF {O}  /\\   seg O X === seg O' A'  /\\   Y IN ray O B DIFF {O}  /\\   seg O Y === seg O' B'     [defXY] by fol - C1;\n    G IN int_angle X O Y     [GintXOY] by fol H3 - InteriorWellDefined InteriorAngleSymmetry;\n    ~Collinear X O Y /\\  ~(X = Y)     [XOYncol] by fol - IN_InteriorAngle NonCollinearImpliesDistinct;\n    consider H such that\n    H IN Open (X, Y)  /\\   H IN ray O G DIFF {O}     [defH] by fol GintXOY Crossbar_THM;\n    ray O X = ray O A  /\\   ray O Y = ray O B  /\\   ray O H = ray O G     [Orays] by fol Distinct defXY - RayWellDefined;\n    angle X O Y === angle A' O' B'     [] by fol H2 - Angle_DEF;\n    X,O,Y cong A',O',B'     [] by fol XOYncol H1 defXY - SAS;\n    seg X Y === seg A' B'  /\\   angle O X Y === angle O' A' B'     [YXOcong] by fol - TriangleCong_DEF AngleSymmetry;\n    consider G' such that\n    G' IN Open (A', B')  /\\   seg X H === seg A' G'     [A'G'B'] by fol XOYncol Distinct - defH OrderedCongruentSegments;\n    G' IN int_angle A' O' B'     [G'intA'O'B'] by fol H1 - ConverseCrossbar;\n    ray X H = ray X Y  /\\   ray A' G' = ray A' B'     [] by fol defH A'G'B' IntervalRay;\n    angle O X H === angle O' A' G'     [HXOeq] by fol - Angle_DEF YXOcong;\n    H IN int_angle X O Y     [] by fol GintXOY defH WholeRayInterior;\n    ~Collinear O X H /\\  ~Collinear O' A' G'     [] by fol - G'intA'O'B' InteriorEZHelp CollinearSymmetry;\n    O,X,H cong O',A',G'     [] by fol - A'G'B' defXY SegmentSymmetry HXOeq SAS;\n    angle X O H === angle A' O' G'     [] by fol - TriangleCong_DEF AngleSymmetry;\n    fol G'intA'O'B' - Orays Angle_DEF;\n ";
|miz});;

let AngleAddition = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1739:4:AngleAddition:0" {miz|!(A:point) (O:point) (B:point) (A':point) (O':point) (B':point) (G:point) 
    (G':point).
    (G:point) IN
    (int_angle:point->point->point->point->bool) (A:point) (O:point)
    (B:point) /\
    (G':point) IN
    (int_angle:point->point->point->point->bool) (A':point) (O':point)
    (B':point)
    ==> (angle:point->point->point->point->bool) (A:point) (O:point)
        (G:point) ===
        (angle:point->point->point->point->bool) (A':point) (O':point)
        (G':point) /\
        (angle:point->point->point->point->bool) (G:point) (O:point)
        (B:point) ===
        (angle:point->point->point->point->bool) (G':point) (O':point)
        (B':point)
    ==> (angle:point->point->point->point->bool) (A:point) (O:point)
        (B:point) ===
        (angle:point->point->point->point->bool) (A':point) (O':point)
        (B':point) [1] by StringToTactic "\n    intro_TAC !A O B A' O' B' G G', H1, H2;\n    ~Collinear A O B /\\  ~Collinear A' O' B'     [AOBncol] by fol H1 IN_InteriorAngle;\n    ~(A = O) /\\  ~(A = B) /\\  ~(O = B) /\\  ~(A' = O') /\\  ~(A' = B') /\\  ~(O' = B') /\\  ~(G = O)     [Distinct] by fol - NonCollinearImpliesDistinct H1 InteriorEZHelp;\n    consider a b such that\n    Line a /\\  O IN a /\\  A IN a  /\\ \n    Line b /\\  O IN b /\\  B IN b     [a_line] by fol Distinct I1;\n    consider g such that\n    Line g /\\  O IN g /\\  G IN g     [g_line] by fol  Distinct I1;\n    G NOTIN a /\\  G,B same_side a     [H1'] by fol a_line H1 InteriorUse;\n    ~Collinear A O G /\\  ~Collinear A' O' G'     [AOGncol] by fol H1 InteriorEZHelp IN_InteriorAngle;\n    Angle (angle A O B) /\\  Angle (angle A' O' B') /\\  Angle (angle A O G) /\\  Angle (angle A' O' G')     [angles] by fol AOBncol - ANGLE;\n    ?! r. Ray r /\\  ?X. ~(O = X) /\\  r = ray O X /\\  X NOTIN a /\\  X,G same_side a /\\  angle A O X === angle A' O' B'     [] by simplify C4 - angles Distinct a_line H1';\n    consider X such that\n    X NOTIN a /\\  X,G same_side a /\\  angle A O X === angle A' O' B'     [Xexists] by fol -;\n    ~Collinear A O X     [AOXncol] by fol Distinct a_line Xexists NonCollinearRaa CollinearSymmetry;\n    angle A' O' B' === angle A O X     [] by fol - AOBncol ANGLE Xexists C5Symmetric;\n    consider Y such that\n    Y IN int_angle A O X  /\\   angle A' O' G' === angle A O Y     [YintAOX] by fol AOXncol - H1 OrderedCongruentAngles;\n    ~Collinear A O Y     [] by fol - InteriorEZHelp;\n    angle A O Y  === angle A O G     [AOGeq] by fol - angles - ANGLE YintAOX H2 C5Transitive C5Symmetric;\n    consider x such that\n    Line x /\\  O IN x /\\  X IN x     [x_line] by fol Distinct I1;\n    Y NOTIN a /\\  Y,X same_side a     [] by fol a_line - YintAOX InteriorUse;\n    Y NOTIN a /\\  Y,G same_side a     [] by fol  a_line - Xexists H1' SameSideTransitive;\n    ray O G = ray O Y     [] by fol a_line Distinct H1' - AOGeq C4Uniqueness;\n    G IN ray O Y DIFF {O}     [] by fol Distinct - EndpointInRay IN_DIFF IN_SING;\n    G IN int_angle A O X     [GintAOX] by fol YintAOX - WholeRayInterior;\n    angle G O X === angle G' O' B'     [GOXeq] by fol - H1 Xexists H2 AngleSubtraction;\n    ~Collinear G O X /\\  ~Collinear G O B /\\  ~Collinear G' O' B'     [GOXncol] by fol GintAOX H1 InteriorAngleSymmetry InteriorEZHelp CollinearSymmetry;\n    Angle (angle G O X) /\\  Angle (angle G O B) /\\  Angle (angle G' O' B')     [] by fol - ANGLE;\n    angle G O X === angle G O B     [G'O'Xeq] by fol  angles - GOXeq C5Symmetric H2 C5Transitive;\n    ~(A,X same_side g) /\\  ~(A,B same_side g)     [Ansim_aXB] by fol g_line GintAOX H1 InteriorOpposite;\n    A NOTIN g /\\  B NOTIN g /\\  X NOTIN g     [notABXg] by fol g_line AOGncol GOXncol Distinct I1 Collinear_DEF NOTIN;\n    X,B same_side g     [] by fol g_line - Ansim_aXB AtMost2Sides;\n    ray O X = ray O B     [] by fol g_line Distinct notABXg - G'O'Xeq C4Uniqueness;\n    fol - Xexists Angle_DEF;\n ";
|miz});;

let AngleOrderingUse = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1784:4:AngleOrderingUse:0" {miz|!(A:point) (O:point) (B:point) (alpha:point->bool).
    (Angle:(point->bool)->bool) (alpha:point->bool) /\
    ~(Collinear:point->point->point->bool) (A:point) (O:point)
     (B:point)
    ==> (alpha:point->bool) <_ang
        (angle:point->point->point->point->bool) (A:point) (O:point)
        (B:point)
    ==> (?(G:point).
             (G:point) IN
             (int_angle:point->point->point->point->bool) (A:point)
             (O:point)
             (B:point) /\
             (alpha:point->bool) ===
             (angle:point->point->point->point->bool) (A:point)
             (O:point)
             (G:point)) [1] by StringToTactic "\n    intro_TAC !A O B alpha, H1, H3;\n    consider A' O' B' G' such that\n    ~Collinear A' O' B'  /\\   angle A O B = angle A' O' B'  /\\   G' IN int_angle A' O' B'  /\\   alpha === angle A' O' G'     [H3'] by fol H3 AngleOrdering_DEF;\n    Angle (angle A O B) /\\  Angle (angle A' O' B') /\\  Angle (angle A' O' G')     [angles] by fol H1 - ANGLE InteriorEZHelp;\n    angle A' O' B' === angle A O B     [] by fol - H3' C5Reflexive;\n    consider G such that\n    G IN int_angle A O B  /\\   angle A' O' G' === angle A O G     [GintAOB] by fol H1 H3' -  OrderedCongruentAngles;\n    alpha === angle A O G     [] by fol H1 angles - InteriorEZHelp ANGLE H3' GintAOB C5Transitive;\n    fol - GintAOB;\n ";
|miz});;

let AngleTrichotomy1 = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1801:4:AngleTrichotomy1:0" {miz|!(alpha:point->bool) (beta:point->bool).
    (alpha:point->bool) <_ang (beta:point->bool)
    ==> ~((alpha:point->bool) === (beta:point->bool)) [1] by StringToTactic "\n    intro_TAC !alpha beta, H1;\n    assume alpha === beta     [Con] by fol;\n    consider A O B G such that\n    Angle alpha /\\  ~Collinear A O B /\\  beta = angle A O B /\\  G IN int_angle A O B /\\  alpha === angle A O G     [H1'] by fol H1 AngleOrdering_DEF;\n    ~(A = O) /\\  ~(O = B) /\\  ~Collinear A O G     [Distinct] by fol H1' NonCollinearImpliesDistinct InteriorEZHelp;\n    consider a such that\n    Line a /\\  O IN a /\\  A IN a     [a_line] by fol Distinct I1;\n    consider b such that\n    Line b /\\  O IN b /\\  B IN b     [b_line] by fol Distinct I1;\n    B NOTIN a     [notBa] by fol a_line H1' Collinear_DEF NOTIN;\n    G NOTIN a /\\  G NOTIN b /\\  G,B same_side a     [GintAOB] by fol a_line b_line H1' InteriorUse;\n    angle A O G === alpha     [] by fol H1' Distinct ANGLE C5Symmetric;\n    angle A O G === angle A O B     [] by fol H1' Distinct ANGLE - Con C5Transitive;\n    ray O B = ray O G     [] by fol a_line Distinct notBa GintAOB - C4Uniqueness;\n    G IN b     [] by fol Distinct - EndpointInRay b_line RayLine SUBSET;\n    fol - GintAOB NOTIN;\n ";
|miz});;

let AngleTrichotomy2 = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1824:4:AngleTrichotomy2:0" {miz|!(alpha:point->bool) (beta:point->bool) (gamma:point->bool).
    (alpha:point->bool) <_ang (beta:point->bool) /\
    (Angle:(point->bool)->bool) (gamma:point->bool) /\
    (beta:point->bool) === (gamma:point->bool)
    ==> (alpha:point->bool) <_ang (gamma:point->bool) [1] by StringToTactic "\n    intro_TAC !alpha beta gamma, H1 H2 H3;\n    consider A O B G such that\n    Angle alpha /\\  ~Collinear A O B /\\  beta = angle A O B /\\  G IN int_angle A O B /\\  alpha === angle A O G     [H1'] by fol H1 AngleOrdering_DEF;\n    consider A' O' B' such that\n    gamma = angle A' O' B' /\\  ~Collinear A' O' B'     [gammaA'O'B'] by fol H2 ANGLE;\n    consider G' such that\n    G' IN int_angle A' O' B' /\\  angle A O G === angle A' O' G'     [G'intA'O'B'] by fol gammaA'O'B' H1' H3  OrderedCongruentAngles;\n    ~Collinear A O G /\\  ~Collinear A' O' G'     [ncol] by fol H1' - InteriorEZHelp;\n    alpha === angle A' O' G'     [] by fol H1' ANGLE - G'intA'O'B' C5Transitive;\n    fol H1' - ncol gammaA'O'B' G'intA'O'B' - AngleOrdering_DEF;\n ";
|miz});;

let AngleOrderTransitivity = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1841:4:AngleOrderTransitivity:0" {miz|!(alpha:point->bool) (beta:point->bool) (gamma:point->bool).
    (alpha:point->bool) <_ang (beta:point->bool) /\
    (beta:point->bool) <_ang (gamma:point->bool)
    ==> (alpha:point->bool) <_ang (gamma:point->bool) [1] by StringToTactic "\n    intro_TAC !alpha beta gamma, H1 H2;\n    consider A O B G such that\n    Angle beta /\\  ~Collinear A O B /\\  gamma = angle A O B /\\  G IN int_angle A O B /\\  beta === angle A O G     [H2'] by fol H2 AngleOrdering_DEF;\n    ~Collinear A O G     [AOGncol] by fol H2'  InteriorEZHelp;\n    Angle alpha /\\  Angle (angle A O G)  /\\  Angle gamma     [angles] by fol H1 AngleOrdering_DEF H2' - ANGLE;\n    alpha <_ang angle A O G     [] by fol H1 H2' - AngleTrichotomy2;\n    consider F such that\n    F IN int_angle A O G /\\  alpha === angle A O F     [FintAOG] by fol angles AOGncol - AngleOrderingUse;\n    F IN int_angle A O B     [] by fol H2' - InteriorTransitivity;\n    fol angles H2' - FintAOG AngleOrdering_DEF;\n ";
|miz});;

let AngleTrichotomy = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1858:4:AngleTrichotomy:0" {miz|!(alpha:point->bool) (beta:point->bool).
    (Angle:(point->bool)->bool) (alpha:point->bool) /\
    (Angle:(point->bool)->bool) (beta:point->bool)
    ==> ((alpha:point->bool) === (beta:point->bool) \/
         (alpha:point->bool) <_ang (beta:point->bool) \/
         (beta:point->bool) <_ang (alpha:point->bool)) /\
        ~((alpha:point->bool) === (beta:point->bool) /\
          (alpha:point->bool) <_ang (beta:point->bool)) /\
        ~((alpha:point->bool) === (beta:point->bool) /\
          (beta:point->bool) <_ang (alpha:point->bool)) /\
        ~((alpha:point->bool) <_ang (beta:point->bool) /\
          (beta:point->bool) <_ang (alpha:point->bool)) [1] by StringToTactic "\n    intro_TAC !alpha beta, H1;\n    ~(alpha === beta  /\\   alpha <_ang beta)     [Not12] by fol AngleTrichotomy1;\n    ~(alpha === beta  /\\   beta <_ang alpha)     [Not13] by fol H1 C5Symmetric AngleTrichotomy1;\n    ~(alpha <_ang beta  /\\   beta <_ang alpha)     [Not23] by fol H1 AngleOrderTransitivity AngleTrichotomy1 C5Reflexive;\n    consider P O A such that\n    alpha = angle P O A /\\  ~Collinear P O A     [POA] by fol H1 ANGLE;\n    ~(P = O) /\\  ~(O = A)      [Distinct] by fol - NonCollinearImpliesDistinct;\n    consider a such that\n    Line a /\\  O IN a /\\  A IN a     [a_line] by fol - I1;\n    P NOTIN a     [notPa] by fol - Distinct I1 POA Collinear_DEF NOTIN;\n    ?! r. Ray r /\\  ?Q. ~(O = Q) /\\  r = ray O Q /\\  Q NOTIN a /\\  Q,P same_side a /\\  angle A O Q === beta     [] by simplify H1 Distinct a_line C4 -;\n    consider Q such that\n    ~(O = Q) /\\  Q NOTIN a /\\  Q,P same_side a /\\  angle A O Q === beta     [Qexists] by fol -;\n    O NOTIN Open (Q, P)     [notQOP] by fol a_line Qexists SameSide_DEF NOTIN;\n    ~Collinear A O P     [AOPncol] by fol POA CollinearSymmetry;\n    ~Collinear A O Q     [AOQncol] by fol a_line Distinct I1 Collinear_DEF Qexists NOTIN;\n    Angle (angle A O P) /\\  Angle (angle A O Q)     [] by fol AOPncol - ANGLE;\n    alpha === angle A O P  /\\   beta === angle A O Q  /\\   angle A O P === alpha     [flip] by fol H1 - POA AngleSymmetry C5Reflexive Qexists C5Symmetric;\n    case_split QOPcol | QOPcolncol     by fol -;\n    suppose Collinear Q O P;\n      Collinear O P Q     [] by fol - CollinearSymmetry;\n      Q IN ray O P DIFF {O}     [] by fol Distinct - notQOP IN_Ray Qexists IN_DIFF IN_SING;\n      ray O Q = ray O P     [] by fol Distinct - RayWellDefined;\n      angle P O A = angle A O Q     [] by fol - Angle_DEF AngleSymmetry;\n      fol - POA Qexists Not12 Not13 Not23;\n    end;\n    suppose ~Collinear Q O P;\n      P IN int_angle Q O A \\/ Q IN int_angle P O A     [] by fol Distinct a_line Qexists notPa - AngleOrdering;\n      P IN int_angle A O Q \\/ Q IN int_angle A O P     [] by fol - InteriorAngleSymmetry;\n      alpha <_ang angle A O Q  \\/  beta <_ang angle A O P     [] by fol H1 AOQncol AOPncol - flip AngleOrdering_DEF;\n      alpha <_ang beta  \\/  beta <_ang alpha     [] by fol H1 - Qexists flip AngleTrichotomy2;\n      fol - Not12 Not13 Not23;\n    end;\n ";
|miz});;

let SupplementExists = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1902:4:SupplementExists:0" {miz|!(alpha:point->bool).
    (Angle:(point->bool)->bool) (alpha:point->bool)
    ==> (?(alpha':point->bool).
             (alpha:point->bool) suppl (alpha':point->bool)) [1] by StringToTactic "\n    intro_TAC !alpha, H1;\n    consider A O B such that\n    alpha = angle A O B /\\  ~Collinear A O B /\\  ~(A = O)     [def_alpha] by fol H1 ANGLE NonCollinearImpliesDistinct;\n    consider A' such that\n    O IN Open (A, A')     [AOA'] by fol - B2';\n    angle A O B  suppl  angle A' O B     [AOBsup] by fol def_alpha - SupplementaryAngles_DEF AngleSymmetry;\n    fol - def_alpha;\n ";
|miz});;

let SupplementImpliesAngle = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1916:4:SupplementImpliesAngle:0" {miz|!(alpha:point->bool) (beta:point->bool).
    (alpha:point->bool) suppl (beta:point->bool)
    ==> (Angle:(point->bool)->bool) (alpha:point->bool) /\
        (Angle:(point->bool)->bool) (beta:point->bool) [1] by StringToTactic "\n    intro_TAC !alpha beta, H1;\n    consider A O B A' such that\n    ~Collinear A O B  /\\   O IN Open (A, A')  /\\   alpha = angle A O B  /\\   beta = angle B O A'     [H1'] by fol H1 SupplementaryAngles_DEF;\n    ~(O = A') /\\  Collinear A O A'     [Distinct] by fol - NonCollinearImpliesDistinct B1';\n    ~Collinear B O A'     [] by fol H1' CollinearSymmetry - NoncollinearityExtendsToLine;\n    fol H1' - ANGLE;\n ";
|miz});;

let RightImpliesAngle = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1929:4:RightImpliesAngle:0" {miz|!(alpha:point->bool).
    (Right:(point->bool)->bool) (alpha:point->bool)
    ==> (Angle:(point->bool)->bool) (alpha:point->bool) [1] by StepToTactic " fol RightAngle_DEF SupplementImpliesAngle";
|miz});;

let SupplementSymmetry = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1933:4:SupplementSymmetry:0" {miz|!(alpha:point->bool) (beta:point->bool).
    (alpha:point->bool) suppl (beta:point->bool)
    ==> (beta:point->bool) suppl (alpha:point->bool) [1] by StringToTactic "\n    intro_TAC !alpha beta, H1;\n  consider A O B A' such that\n  ~Collinear A O B  /\\   O IN Open (A, A')  /\\   alpha = angle A O B  /\\   beta = angle B O A'     [H1'] by fol H1 SupplementaryAngles_DEF;\n  ~(O = A') /\\  Collinear A O A'     [] by fol - NonCollinearImpliesDistinct B1';\n  ~Collinear A' O B     [A'OBncol] by fol H1' CollinearSymmetry - NoncollinearityExtendsToLine;\n  O IN Open (A', A)  /\\   beta = angle A' O B  /\\   alpha = angle B O A     [] by fol H1' B1'  AngleSymmetry;\n  fol A'OBncol - SupplementaryAngles_DEF;\n ";
|miz});;

let SupplementsCongAnglesCong = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1947:4:SupplementsCongAnglesCong:0" {miz|!(alpha:point->bool) (beta:point->bool) (alpha':point->bool) (beta':point->bool).
    (alpha:point->bool) suppl (alpha':point->bool) /\
    (beta:point->bool) suppl (beta':point->bool)
    ==> (alpha:point->bool) === (beta:point->bool)
    ==> (alpha':point->bool) === (beta':point->bool) [1] by StringToTactic "\n    intro_TAC !alpha beta alpha' beta', H1, H2;\n    consider A O B A' such that\n    ~Collinear A O B  /\\   O IN Open (A, A')  /\\   alpha = angle A O B  /\\   alpha' = angle B O A'     [def_alpha] by fol H1 SupplementaryAngles_DEF;\n    ~(A = O) /\\  ~(O = B) /\\  ~(A = A') /\\  ~(O = A') /\\  Collinear A O A'     [Distinctalpha] by fol - NonCollinearImpliesDistinct B1';\n    ~Collinear B A A' /\\  ~Collinear O A' B     [BAA'ncol] by fol def_alpha CollinearSymmetry - NoncollinearityExtendsToLine;\n    Segment (seg O A) /\\  Segment (seg O B) /\\  Segment (seg O A')     [Osegments] by fol Distinctalpha SEGMENT;\n    consider C P D C' such that\n    ~Collinear C P D  /\\   P IN Open (C, C')  /\\   beta = angle C P D  /\\   beta' = angle D P C'     [def_beta] by fol H1 SupplementaryAngles_DEF;\n    ~(C = P) /\\  ~(P = D) /\\  ~(P = C')     [Distinctbeta] by fol def_beta NonCollinearImpliesDistinct B1';\n    consider X such that\n    X IN ray P C DIFF {P}  /\\   seg P X === seg O A     [defX] by fol Osegments Distinctbeta C1;\n    consider Y such that\n    Y IN ray P D DIFF {P}  /\\   seg P Y === seg O B  /\\   ~(Y = P)     [defY] by fol Osegments Distinctbeta C1 IN_DIFF IN_SING;\n    consider X' such that\n    X' IN ray P C' DIFF {P}  /\\   seg P X' === seg O A'     [defX'] by fol Osegments Distinctbeta C1;\n    P IN Open (X', C)  /\\   P IN Open (X, X')       [XPX'] by fol def_beta - OppositeRaysIntersect1pointHelp defX;\n    ~(X = P) /\\  ~(X' = P) /\\  Collinear X P X' /\\  ~(X = X') /\\  ray A' O = ray A' A /\\  ray X' P = ray X' X     [XPX'line] by fol defX defX' IN_DIFF IN_SING - B1' def_alpha IntervalRay;\n     Collinear P D Y /\\  Collinear P C X     [] by fol defY defX IN_DIFF IN_SING IN_Ray;\n    ~Collinear C P Y /\\  ~Collinear X P Y     [XPYncol] by fol def_beta - defY NoncollinearityExtendsToLine CollinearSymmetry XPX'line;\n    ~Collinear Y X X' /\\  ~Collinear P X' Y     [YXX'ncol] by fol - CollinearSymmetry XPX' XPX'line NoncollinearityExtendsToLine;\n    ray P X = ray P C  /\\   ray P Y = ray P D  /\\   ray P X' = ray P C'     [equalPrays] by fol Distinctbeta defX defY defX' RayWellDefined;\n    beta = angle X P Y  /\\   beta' = angle Y P X'  /\\   angle A O B === angle X P Y     [AOBeqXPY] by fol def_beta - Angle_DEF H2 def_alpha;\n   seg O A === seg P X  /\\   seg O B === seg P Y  /\\   seg A' O === seg X' P     [OAeq] by fol Osegments XPX'line SEGMENT defX defY defX' C2Symmetric SegmentSymmetry;\n    seg A A' === seg X X'     [AA'eq] by fol def_alpha XPX'line XPX' - SegmentSymmetry C3;\n    A,O,B cong X,P,Y     [] by fol def_alpha XPYncol OAeq AOBeqXPY SAS;\n    seg A B === seg X Y  /\\   angle B A O === angle Y X P     [AOBcong] by fol - TriangleCong_DEF AngleSymmetry;\n    ray A O = ray A A'  /\\   ray X P = ray X  X'  /\\   angle B A A' === angle Y X X'     [] by fol def_alpha XPX' IntervalRay - Angle_DEF;\n    B,A,A' cong Y,X,X'     [] by fol BAA'ncol YXX'ncol AOBcong - AA'eq - SAS;\n    seg A' B === seg X' Y  /\\   angle A A' B === angle X X' Y     [] by fol - TriangleCong_DEF SegmentSymmetry;\n    O,A',B cong P,X',Y     [] by fol BAA'ncol YXX'ncol OAeq - XPX'line Angle_DEF SAS;\n    angle B O A' === angle Y P X'     [] by fol - TriangleCong_DEF;\n    fol - equalPrays def_beta Angle_DEF def_alpha;\n ";
|miz});;

let SupplementUnique = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1987:4:SupplementUnique:0" {miz|!(alpha:point->bool) (beta:point->bool) (beta':point->bool).
    (alpha:point->bool) suppl (beta:point->bool) /\
    (alpha:point->bool) suppl (beta':point->bool)
    ==> (beta:point->bool) === (beta':point->bool) [1] by StepToTactic " fol SupplementaryAngles_DEF ANGLE C5Reflexive SupplementsCongAnglesCong";
|miz});;

let CongRightImpliesRight = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:1991:4:CongRightImpliesRight:0" {miz|!(alpha:point->bool) (beta:point->bool).
    (Angle:(point->bool)->bool) (alpha:point->bool) /\
    (Right:(point->bool)->bool) (beta:point->bool)
    ==> (alpha:point->bool) === (beta:point->bool)
    ==> (Right:(point->bool)->bool) (alpha:point->bool) [1] by StringToTactic "\n    intro_TAC !alpha beta, H1, H2;\n    consider alpha' beta' such that\n    alpha suppl alpha'  /\\   beta suppl beta'  /\\   beta === beta'     [suppl] by fol H1 SupplementExists H1 RightAngle_DEF;\n    alpha' === beta'     [alpha'eqbeta'] by fol suppl H2 SupplementsCongAnglesCong;\n    Angle beta /\\  Angle alpha' /\\  Angle beta'     [] by fol suppl SupplementImpliesAngle;\n    alpha === alpha'     [] by fol     H1 - H2 suppl alpha'eqbeta' C5Symmetric C5Transitive;\n    fol suppl - RightAngle_DEF;\n ";
|miz});;

let RightAnglesCongruentHelp = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:2005:4:RightAnglesCongruentHelp:0" {miz|!(A:point) (O:point) (B:point) (A':point) (P:point) (a:?160434).
    ~(Collinear:point->point->point->bool) (A:point) (O:point)
     (B:point) /\
    (O:point) IN (Open:point#point->point->bool) ((A:point),(A':point))
    ==> (Right:(point->bool)->bool)
        ((angle:point->point->point->point->bool) (A:point) (O:point)
        (B:point)) /\
        (Right:(point->bool)->bool)
        ((angle:point->point->point->point->bool) (A:point) (O:point)
        (P:point))
    ==> (P:point) NOTIN
        (int_angle:point->point->point->point->bool) (A:point)
        (O:point)
        (B:point) [1] by StringToTactic "\n    intro_TAC !A O B A' P a, H1, H2;\n    assume ~(P NOTIN int_angle A O B)     [Con] by fol;\n    P IN int_angle A O B     [PintAOB] by fol - NOTIN;\n    B IN int_angle P O A'  /\\   B IN int_angle A' O P     [BintA'OP] by fol H1 - InteriorReflectionInterior InteriorAngleSymmetry ;\n    ~Collinear A O P /\\  ~Collinear P O A'     [AOPncol] by fol PintAOB InteriorEZHelp - IN_InteriorAngle;\n    angle A O B suppl angle B O A'  /\\   angle A O P suppl angle P O A'     [AOBsup] by fol H1 - SupplementaryAngles_DEF;\n    consider alpha' beta' such that\n    angle A O B suppl alpha'  /\\   angle A O B === alpha'  /\\   angle A O P suppl beta'  /\\   angle A O P === beta'     [supplalpha'] by fol H2 RightAngle_DEF;\n    alpha' === angle B O A'  /\\   beta' === angle P O A'     [alpha'eqA'OB] by fol - AOBsup SupplementUnique;\n    Angle (angle A O B) /\\  Angle alpha' /\\  Angle (angle B O A') /\\  Angle (angle A O P) /\\  Angle beta' /\\  Angle (angle P O A')     [angles] by fol AOBsup supplalpha' SupplementImpliesAngle AngleSymmetry;\n    angle A O B === angle B O A'  /\\   angle A O P === angle P O A'     [H2'] by fol - supplalpha' alpha'eqA'OB C5Transitive;\n    angle A O P === angle A O P  /\\   angle B O A' === angle B O A'     [refl] by fol angles C5Reflexive;\n    angle A O P <_ang angle A O B  /\\   angle B O A' <_ang angle P O A'     [BOA'lessPOA'] by fol angles H1 PintAOB - AngleOrdering_DEF AOPncol CollinearSymmetry BintA'OP AngleSymmetry;\n    angle A O P <_ang angle B O A'     [] by fol - angles H2' AngleTrichotomy2;\n    angle A O P <_ang angle P O A'     [] by fol - BOA'lessPOA' AngleOrderTransitivity;\n    fol - H2' AngleTrichotomy1;\n ";
|miz});;

let RightAnglesCongruent = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:2030:4:RightAnglesCongruent:0" {miz|!(alpha:point->bool) (beta:point->bool).
    (Right:(point->bool)->bool) (alpha:point->bool) /\
    (Right:(point->bool)->bool) (beta:point->bool)
    ==> (alpha:point->bool) === (beta:point->bool) [1] by StringToTactic "\n    intro_TAC !alpha beta, H1;\n    consider alpha' such that\n    alpha suppl alpha'  /\\   alpha === alpha'     [alpharight] by fol H1 RightAngle_DEF;\n    consider A O B A' such that\n    ~Collinear A O B  /\\   O IN Open (A, A')  /\\   alpha = angle A O B  /\\   alpha' = angle B O A'     [def_alpha] by fol - SupplementaryAngles_DEF;\n    ~(A = O) /\\  ~(O = B)     [Distinct] by fol def_alpha NonCollinearImpliesDistinct B1';\n    consider a such that\n    Line a /\\  O IN a /\\  A IN a     [a_line] by fol Distinct I1;\n    B NOTIN a     [notBa] by fol - def_alpha Collinear_DEF NOTIN;\n    Angle beta     [] by fol H1 RightImpliesAngle;\n    ?! r. Ray r /\\  ?P. ~(O = P) /\\  r = ray O P /\\  P NOTIN a /\\  P,B same_side a /\\  angle A O P === beta     [] by simplify C4 - Distinct a_line notBa;\n    consider P such that\n    ~(O = P) /\\  P NOTIN a /\\  P,B same_side a /\\  angle A O P === beta     [defP] by fol -;\n    O NOTIN Open (P, B)     [notPOB] by fol a_line - SameSide_DEF NOTIN;\n    ~Collinear A O P     [AOPncol] by fol a_line Distinct defP NonCollinearRaa CollinearSymmetry;\n    Right (angle A O P)     [AOPright] by fol - ANGLE H1 defP CongRightImpliesRight;\n    P NOTIN int_angle A O B  /\\   B NOTIN int_angle A O P     [] by fol def_alpha H1 - AOPncol AOPright RightAnglesCongruentHelp;\n    Collinear P O B     [] by fol Distinct a_line defP notBa - AngleOrdering InteriorAngleSymmetry NOTIN;\n    P IN ray O B DIFF {O}     [] by fol Distinct - CollinearSymmetry notPOB IN_Ray defP IN_DIFF IN_SING;\n    ray O P = ray O B  /\\   angle A O P = angle A O B     [] by fol Distinct - RayWellDefined Angle_DEF;\n    fol - defP def_alpha;\n ";
|miz});;

let OppositeRightAnglesLinear = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:2058:4:OppositeRightAnglesLinear:0" {miz|!(A:point) (B:point) (O:point) (H:point) (h:point->bool).
    ~(Collinear:point->point->point->bool) (A:point) (O:point)
     (H:point) /\
    ~(Collinear:point->point->point->bool) (H:point) (O:point)
     (B:point)
    ==> (Right:(point->bool)->bool)
        ((angle:point->point->point->point->bool) (A:point) (O:point)
        (H:point)) /\
        (Right:(point->bool)->bool)
        ((angle:point->point->point->point->bool) (H:point) (O:point)
        (B:point))
    ==> (Line:(point->bool)->bool) (h:point->bool) /\
        (O:point) IN (h:point->bool) /\
        (H:point) IN (h:point->bool) /\
        ~((A:point),(B:point) same_side (h:point->bool))
    ==> (O:point) IN
        (Open:point#point->point->bool) ((A:point),(B:point)) [1] by StringToTactic "\n    intro_TAC !A B O H h, H0, H1, H2;\n    ~(A = O) /\\  ~(O = H) /\\  ~(O = B)     [Distinct] by fol  H0 NonCollinearImpliesDistinct;\n    A NOTIN h /\\  B NOTIN h     [notABh] by fol H0 H2 Collinear_DEF NOTIN;\n    consider E such that\n    O IN Open (A, E) /\\  ~(E = O)     [AOE] by fol Distinct B2' B1';\n    angle A O H  suppl  angle H O E     [AOHsupplHOE] by fol H0 - SupplementaryAngles_DEF;\n    E NOTIN h     [notEh] by fol H2 NOTIN AOE BetweenLinear notABh;\n    ~(A,E same_side  h)     [] by fol H2 AOE SameSide_DEF;\n    B,E same_side  h     [Bsim_hE] by fol H2 notABh notEh - H2 AtMost2Sides;\n    consider alpha' such that\n    angle A O H  suppl  alpha'  /\\   angle A O H === alpha'     [AOHsupplalpha'] by fol H1 RightAngle_DEF;\n    Angle (angle H O B) /\\  Angle (angle A O H) /\\  Angle alpha' /\\  Angle (angle H O E)     [angalpha'] by fol H1 RightImpliesAngle - AOHsupplHOE SupplementImpliesAngle;\n    angle H O B === angle A O H  /\\   alpha' === angle H O E     [] by fol H1 RightAnglesCongruent AOHsupplalpha' AOHsupplHOE SupplementUnique;\n    angle H O B === angle H O E     [] by fol angalpha' - AOHsupplalpha' C5Transitive;\n    ray O B = ray O E     [] by fol H2 Distinct notABh notEh Bsim_hE - C4Uniqueness;\n    B IN ray O E DIFF {O}     [] by fol Distinct EndpointInRay - IN_DIFF IN_SING;\n    fol AOE - OppositeRaysIntersect1pointHelp B1';\n ";
|miz});;

let RightImpliesSupplRight = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:2085:4:RightImpliesSupplRight:0" {miz|!(A:point) (O:point) (B:point) (A':point).
    ~(Collinear:point->point->point->bool) (A:point) (O:point)
     (B:point) /\
    (O:point) IN (Open:point#point->point->bool) ((A:point),(A':point)) /\
    (Right:(point->bool)->bool)
    ((angle:point->point->point->point->bool) (A:point) (O:point)
    (B:point))
    ==> (Right:(point->bool)->bool)
        ((angle:point->point->point->point->bool) (B:point) (O:point)
        (A':point)) [1] by StringToTactic "\n    intro_TAC !A O B A', H1 H2 H3;\n    angle A O B suppl angle B O A'  /\\   Angle (angle A O B)  /\\   Angle (angle B O A')     [AOBsuppl] by fol H1 H2 SupplementaryAngles_DEF SupplementImpliesAngle;\n    consider beta such that\n    angle A O B suppl beta /\\  angle A O B === beta     [betasuppl] by fol H3 RightAngle_DEF;\n    Angle beta  /\\   beta === angle A O B     [angbeta] by fol - SupplementImpliesAngle C5Symmetric;\n    angle B O A' === beta     [] by fol AOBsuppl betasuppl SupplementUnique;\n    angle B O A' === angle A O B     [] by fol AOBsuppl angbeta - betasuppl C5Transitive;\n    fol AOBsuppl H3 - CongRightImpliesRight;\n ";
|miz});;

let IsoscelesCongBaseAngles = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:2101:4:IsoscelesCongBaseAngles:0" {miz|!(A:point) (B:point) (C:point).
    ~(Collinear:point->point->point->bool) (A:point) (B:point)
     (C:point) /\
    (seg:point->point->point->bool) (B:point) (A:point) ===
    (seg:point->point->point->bool) (B:point) (C:point)
    ==> (angle:point->point->point->point->bool) (C:point) (A:point)
        (B:point) ===
        (angle:point->point->point->point->bool) (A:point) (C:point)
        (B:point) [1] by StringToTactic "\n    intro_TAC !A B C, H1 H2;\n    ~(A = B) /\\  ~(B = C) /\\  ~Collinear C B A     [CBAncol] by fol H1 NonCollinearImpliesDistinct CollinearSymmetry;\n    seg B C === seg B A  /\\   angle A B C === angle C B A     [] by fol - SEGMENT H2 C2Symmetric H1 ANGLE AngleSymmetry C5Reflexive;\n    fol H1 CBAncol H2 - SAS TriangleCong_DEF;\n ";
|miz});;

let C4withC1 = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:2112:4:C4withC1:0" {miz|!(alpha:point->bool) (l:point->bool) (O:point) (A:point) (Y:point) (P:point) 
    (Q:point).
    (Angle:(point->bool)->bool) (alpha:point->bool) /\
    ~((O:point) = (A:point)) /\
    ~((P:point) = (Q:point))
    ==> (Line:(point->bool)->bool) (l:point->bool) /\
        (O:point) IN (l:point->bool) /\
        (A:point) IN (l:point->bool) /\
        (Y:point) NOTIN (l:point->bool)
    ==> (?(N:point).
             ~((O:point) = (N:point)) /\
             (N:point) NOTIN (l:point->bool) /\
             (N:point),(Y:point) same_side (l:point->bool) /\
             (seg:point->point->point->bool) (O:point) (N:point) ===
             (seg:point->point->point->bool) (P:point) (Q:point) /\
             (angle:point->point->point->point->bool) (A:point)
             (O:point)
             (N:point) ===
             (alpha:point->bool)) [1] by StringToTactic "\n    intro_TAC !alpha l O A Y P Q, H1, l_line;\n    ?! r. Ray r /\\  ?B. ~(O = B) /\\  r = ray O B /\\  B NOTIN l /\\  B,Y same_side l /\\  angle A O B === alpha     [] by simplify C4 H1 l_line;\n    consider B such that\n    ~(O = B) /\\  B NOTIN l /\\  B,Y same_side l /\\  angle A O B === alpha     [Bexists] by fol -;\n    consider N such that\n    N IN ray O B DIFF {O}  /\\   seg O N === seg P Q     [Nexists] by fol H1 - SEGMENT C1;\n    N NOTIN l /\\  N,B same_side l     [notNl] by fol l_line Bexists Nexists RaySameSide;\n    N,Y same_side l     [Nsim_lY] by fol l_line - Bexists SameSideTransitive;\n    ray O N = ray O B     [] by fol Bexists Nexists RayWellDefined;\n    angle A O N === alpha     [] by fol - Bexists Angle_DEF;\n    fol Nexists IN_DIFF IN_SING notNl Nsim_lY Nexists -;\n ";
|miz});;

let C4OppositeSide = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:2132:4:C4OppositeSide:0" {miz|!(alpha:point->bool) (l:point->bool) (O:point) (A:point) (Z:point) (P:point) 
    (Q:point).
    (Angle:(point->bool)->bool) (alpha:point->bool) /\
    ~((O:point) = (A:point)) /\
    ~((P:point) = (Q:point))
    ==> (Line:(point->bool)->bool) (l:point->bool) /\
        (O:point) IN (l:point->bool) /\
        (A:point) IN (l:point->bool) /\
        (Z:point) NOTIN (l:point->bool)
    ==> (?(N:point).
             ~((O:point) = (N:point)) /\
             (N:point) NOTIN (l:point->bool) /\
             ~((Z:point),(N:point) same_side (l:point->bool)) /\
             (seg:point->point->point->bool) (O:point) (N:point) ===
             (seg:point->point->point->bool) (P:point) (Q:point) /\
             (angle:point->point->point->point->bool) (A:point)
             (O:point)
             (N:point) ===
             (alpha:point->bool)) [1] by StringToTactic "\n    intro_TAC !alpha l O A Z P Q, H1, l_line;\n    ~(Z = O)     [] by fol l_line NOTIN;\n    consider Y such that\n    O IN Open (Z, Y)     [ZOY] by fol - B2';\n    ~(O = Y) /\\  Collinear O Z Y     [notOY] by fol - B1' CollinearSymmetry;\n    Y NOTIN l     [notYl] by fol notOY l_line NonCollinearRaa NOTIN;\n    consider N such that\n    ~(O = N) /\\  N NOTIN l  /\\   N,Y same_side l  /\\  seg O N === seg P Q  /\\   angle A O N === alpha     [Nexists] by simplify C4withC1 H1 l_line -;\n    ~(Z,Y same_side l)     [] by fol l_line ZOY SameSide_DEF;\n    ~(Z,N same_side l)     [] by fol l_line Nexists notYl - SameSideTransitive;\n    fol - Nexists;\n ";
|miz});;

let SSS = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:2153:4:SSS:0" {miz|!(A:point) (B:point) (C:point) (A':point) (B':point) (C':point).
    ~(Collinear:point->point->point->bool) (A:point) (B:point)
     (C:point) /\
    ~(Collinear:point->point->point->bool) (A':point) (B':point)
     (C':point)
    ==> (seg:point->point->point->bool) (A:point) (B:point) ===
        (seg:point->point->point->bool) (A':point) (B':point) /\
        (seg:point->point->point->bool) (A:point) (C:point) ===
        (seg:point->point->point->bool) (A':point) (C':point) /\
        (seg:point->point->point->bool) (B:point) (C:point) ===
        (seg:point->point->point->bool) (B':point) (C':point)
    ==> (A:point),(B:point),(C:point) cong
        (A':point),(B':point),(C':point) [1] by StringToTactic "\n    intro_TAC !A B C A' B' C', H1, H2;\n    ~(A = B) /\\  ~(A = C) /\\  ~(B = C) /\\  ~(A' = B') /\\  ~(B' = C')     [Distinct] by fol H1 NonCollinearImpliesDistinct;\n    consider h such that\n    Line h /\\  A IN h /\\  C IN h     [h_line] by fol Distinct I1;\n    B NOTIN h     [notBh] by fol h_line H1 NOTIN Collinear_DEF;\n    Segment (seg A B) /\\  Segment (seg C B) /\\  Segment (seg A' B') /\\  Segment (seg C' B')     [segments] by fol Distinct - SEGMENT;\n    Angle (angle C' A' B')     [] by fol H1 CollinearSymmetry ANGLE;\n    consider N such that\n    ~(A = N) /\\  N NOTIN h /\\  ~(B,N same_side h) /\\  seg A N === seg A' B'  /\\   angle C A N === angle C' A' B'     [Nexists] by simplify C4OppositeSide - Distinct h_line notBh;\n    ~(C = N)     [] by fol h_line Nexists NOTIN;\n    Segment (seg A N) /\\  Segment (seg C N)     [segN] by fol Nexists - SEGMENT;\n    ~Collinear A N C     [ANCncol] by fol Distinct h_line Nexists NonCollinearRaa;\n    Angle (angle A B C) /\\  Angle (angle A' B' C') /\\  Angle (angle A N C)     [angles] by fol H1 - ANGLE;\n    seg A B === seg A N     [ABeqAN] by fol segments segN Nexists H2 C2Symmetric C2Transitive;\n    C,A,N cong C',A',B'     [] by fol ANCncol H1 CollinearSymmetry H2 Nexists SAS;\n    angle A N C === angle A' B' C'  /\\   seg C N === seg C' B'     [ANCeq] by fol - TriangleCong_DEF;\n    seg C B === seg C N     [CBeqCN] by fol segments segN - H2 SegmentSymmetry C2Symmetric C2Transitive;\n    consider G such that\n    G IN h /\\  G IN Open (B, N)     [BGN] by fol Nexists h_line SameSide_DEF;\n    ~(B = N)     [notBN] by fol - B1';\n    ray B G = ray B N  /\\   ray N G = ray N B     [Grays] by fol BGN B1' IntervalRay;\n    consider v such that\n    Line v /\\  B IN v /\\  N IN v     [v_line] by fol notBN I1;\n    G IN v /\\  ~(h = v)     [] by fol v_line BGN BetweenLinear notBh NOTIN;\n    h INTER v = {G}     [hvG] by fol h_line v_line - BGN I1Uniqueness;\n    ~(G = A)  ==>  angle A B G === angle A N G     [ABGeqANG]\n    proof\n      intro_TAC notGA;\n      A NOTIN v     [] by fol hvG h_line - EquivIntersectionHelp IN_DIFF IN_SING;\n      ~Collinear B A N     [] by fol v_line notBN I1 Collinear_DEF - NOTIN;\n      angle N B A === angle B N A     [] by fol - ABeqAN IsoscelesCongBaseAngles;\n      angle G B A === angle G N A     [] by fol - Grays Angle_DEF notGA;\n      fol - AngleSymmetry;\n    qed;\n    ~(G = C)  ==>  angle G B C === angle G N C     [GBCeqGNC]\n    proof\n      intro_TAC notGC;\n      C NOTIN v     [] by fol hvG h_line - EquivIntersectionHelp IN_DIFF IN_SING;\n      ~Collinear B C N     [] by fol v_line notBN I1 Collinear_DEF - NOTIN;\n      angle N B C === angle B N C     [] by fol - CBeqCN IsoscelesCongBaseAngles AngleSymmetry;\n      fol - Grays Angle_DEF;\n    qed;\n    angle A B C === angle A N C     []\n    proof\n      assume ~(G = A) /\\  ~(G = C) [AGCdistinct] by fol Distinct GBCeqGNC ABGeqANG;\n      angle A B G === angle A N G  /\\   angle G B C === angle G N C     [Gequivs] by fol - ABGeqANG GBCeqGNC;\n      ~Collinear G B C /\\  ~Collinear G N C /\\  ~Collinear G B A /\\  ~Collinear G N A     [Gncols] by fol AGCdistinct h_line BGN notBh Nexists NonCollinearRaa;\n      Collinear A G C     [] by fol h_line BGN Collinear_DEF;\n      G IN Open (A, C) \\/ C IN Open (G, A) \\/ A IN Open (C, G)     [] by fol Distinct AGCdistinct - B3';\n      case_split AGC | GAC | CAG     by fol -;\n      suppose G IN Open (A, C);\n        G IN int_angle A B C  /\\   G IN int_angle A N C     [] by fol H1 ANCncol - ConverseCrossbar;\n        fol - Gequivs AngleAddition;\n      end;\n      suppose C IN Open (G, A);\n        C IN int_angle G B A  /\\   C IN int_angle G N A     [] by fol Gncols - B1' ConverseCrossbar;\n        fol - Gequivs AngleSubtraction AngleSymmetry;\n      end;\n      suppose A IN Open (C, G);\n        A IN int_angle G B C  /\\   A IN int_angle G N C     [] by fol Gncols - B1' ConverseCrossbar;\n        fol - Gequivs AngleSymmetry AngleSubtraction;\n      end;\n    qed;\n    angle A B C === angle A' B' C'     [] by fol angles - ANCeq C5Transitive;\n    fol H1 H2 SegmentSymmetry - SAS;\n ";
|miz});;

let AngleBisector = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:2227:4:AngleBisector:0" {miz|!(A:point) (B:point) (C:point).
    ~(Collinear:point->point->point->bool) (B:point) (A:point)
     (C:point)
    ==> (?(M:point).
             (M:point) IN
             (int_angle:point->point->point->point->bool) (B:point)
             (A:point)
             (C:point) /\
             (angle:point->point->point->point->bool) (B:point)
             (A:point)
             (M:point) ===
             (angle:point->point->point->point->bool) (M:point)
             (A:point)
             (C:point)) [1] by StringToTactic "\n    intro_TAC !A B C, H1;\n    ~(A = B) /\\  ~(A = C)     [Distinct] by fol H1 NonCollinearImpliesDistinct;\n    consider D such that\n    B IN Open (A, D)     [ABD] by fol Distinct B2';\n    ~(A = D) /\\  Collinear A B D /\\  Segment (seg A D)     [ABD'] by fol - B1' SEGMENT;\n    consider E such that\n    E IN ray A C DIFF {A}  /\\   seg A E === seg A D  /\\   ~(A = E)     [ErAC] by fol - Distinct C1 IN_Ray IN_DIFF IN_SING;\n    Collinear A C E  /\\   D IN ray A B DIFF {A}     [notAE] by fol - IN_Ray ABD IntervalRayEZ IN_DIFF IN_SING;\n    ray A D = ray A B  /\\   ray A E =  ray A C     [equalrays] by fol Distinct notAE ErAC RayWellDefined;\n    ~Collinear D A E /\\  ~Collinear E A D /\\  ~Collinear A E D     [EADncol] by fol H1 ABD' notAE ErAC CollinearSymmetry NoncollinearityExtendsToLine;\n    angle D E A === angle E D A     [DEAeq] by fol EADncol ErAC IsoscelesCongBaseAngles;\n    ~Collinear E D A /\\  Angle (angle E D A) /\\  ~Collinear A D E /\\  ~Collinear D E A     [angEDA] by fol EADncol CollinearSymmetry ANGLE;\n    ~(D = E)     [notDE] by fol EADncol NonCollinearImpliesDistinct;\n    consider h such that\n    Line h /\\  D IN h /\\  E IN h     [h_line] by fol - I1;\n    A NOTIN h     [notAh] by fol - Collinear_DEF EADncol NOTIN;\n    consider M such that\n    ~(D = M)  /\\   M NOTIN h  /\\   ~(A,M same_side h)  /\\   seg D M === seg D A  /\\   angle E D M === angle E D A     [Mexists] by simplify C4OppositeSide angEDA notDE ABD' h_line -;\n    ~(A = M)     [notAM] by fol h_line - SameSideReflexive;\n    ~Collinear E D M /\\  ~Collinear D E M /\\  ~Collinear M E D     [EDMncol] by fol  notDE h_line Mexists NonCollinearRaa CollinearSymmetry;\n    seg D E === seg D E  /\\   seg M A === seg M A     [MArefl] by fol notDE notAM SEGMENT C2Reflexive;\n    E,D,M cong E,D,A     [] by fol EDMncol angEDA - Mexists SAS;\n    seg M E === seg A E /\\  angle M E D === angle A E D /\\  angle D E M === angle D E A     [MEDcong] by fol - TriangleCong_DEF SegmentSymmetry AngleSymmetry;\n    angle E D A === angle D E A  /\\   angle E D A === angle E D M  /\\   angle D E A === angle D E M     [EDAeqEDM] by fol EDMncol ANGLE angEDA Mexists MEDcong DEAeq C5Symmetric;\n    consider G such that\n    G IN h /\\  G IN Open (A, M)     [AGM] by fol Mexists h_line SameSide_DEF;\n    M IN ray A G DIFF {A}     [MrAG] by fol - IntervalRayEZ;\n    consider v such that\n    Line v /\\  A IN v /\\  M IN v /\\  G IN v     [v_line] by fol notAM I1 AGM BetweenLinear;\n    ~(v = h)  /\\   v INTER h = {G}     [vhG] by fol - notAh NOTIN h_line AGM I1Uniqueness;\n    D NOTIN v     [notDv]\n    proof\n      assume ~(D NOTIN v)     [Con] by fol;\n      D IN v  /\\   D = G     [DG] by fol h_line - NOTIN vhG IN_INTER IN_SING;\n      D IN Open (A, M)     [] by fol DG AGM;\n      angle E D A suppl angle E D M     [EDAsuppl] by fol angEDA - SupplementaryAngles_DEF AngleSymmetry;\n      Right (angle E D A)     [] by fol EDAsuppl EDAeqEDM RightAngle_DEF;\n      Right (angle A E D)     [RightAED] by fol angEDA ANGLE - DEAeq CongRightImpliesRight AngleSymmetry;\n      Right (angle D E M)     [] by fol EDMncol ANGLE - MEDcong CongRightImpliesRight AngleSymmetry;\n      E IN Open (A, M)     [] by fol EADncol EDMncol RightAED - h_line Mexists  OppositeRightAnglesLinear;\n      E IN v  /\\   E = G     [] by fol v_line - BetweenLinear h_line vhG IN_INTER IN_SING;\n      fol - DG notDE;\n    qed;\n    E NOTIN v     [notEv]\n    proof\n      assume ~(E NOTIN v)     [Con] by fol;\n      E IN v  /\\   E = G     [EG] by fol h_line - NOTIN vhG IN_INTER IN_SING;\n      E IN Open (A, M)     [] by fol - AGM;\n      angle D E A suppl angle D E M     [DEAsuppl] by fol EADncol - SupplementaryAngles_DEF AngleSymmetry;\n      Right (angle D E A)     [RightDEA] by fol DEAsuppl EDAeqEDM RightAngle_DEF;\n      Right (angle E D A)     [RightEDA] by fol angEDA RightDEA EDAeqEDM CongRightImpliesRight;\n      Right (angle E D M)     [] by fol EDMncol ANGLE RightEDA Mexists CongRightImpliesRight;\n      D IN Open (A, M)     [] by fol angEDA EDMncol RightEDA AngleSymmetry - h_line Mexists  OppositeRightAnglesLinear;\n      D IN v /\\  D = G     [] by fol v_line - BetweenLinear h_line vhG IN_INTER IN_SING;\n      fol - EG notDE;\n    qed;\n    ~Collinear M A E /\\  ~Collinear M A D  /\\   ~(M = E)     [MAEncol] by fol notAM v_line notEv notDv NonCollinearRaa CollinearSymmetry NonCollinearImpliesDistinct;\n    seg M E === seg A D     [MEeqAD] by fol - ErAC ABD' SEGMENT MEDcong ErAC C2Transitive;\n    seg A D === seg M D     [] by fol SegmentSymmetry ABD' Mexists SEGMENT C2Symmetric;\n    seg M E === seg M D     [] by fol MAEncol ABD' Mexists SEGMENT MEeqAD - C2Transitive;\n    M,A,E cong M,A,D     [] by fol MAEncol MArefl - ErAC SSS;\n    angle M A E === angle M A D     [MAEeq] by fol - TriangleCong_DEF;\n    angle D A M === angle M A E     [] by fol MAEncol ANGLE MAEeq C5Symmetric AngleSymmetry;\n    angle B A M === angle M A C     [BAMeqMAC] by fol - equalrays Angle_DEF;\n    ~(E,D same_side v)     []\n    proof\n      assume E,D same_side v     [Con] by fol;\n      ray A D = ray A E     [] by fol v_line notAM notDv notEv - MAEeq C4Uniqueness;\n      fol ABD' EndpointInRay - IN_Ray EADncol;\n    qed;\n    consider H such that\n    H IN v /\\  H IN Open (E, D)     [EHD] by fol v_line - SameSide_DEF;\n    H = G     [] by fol - h_line BetweenLinear IN_INTER vhG IN_SING;\n    G IN int_angle E A D     [GintEAD] by fol EADncol  - EHD ConverseCrossbar;\n    M IN int_angle E A D     [MintEAD] by fol GintEAD MrAG WholeRayInterior;\n    B IN ray A D DIFF {A}   /\\    C IN ray A E DIFF {A}     [] by fol equalrays Distinct EndpointInRay IN_DIFF IN_SING;\n    M IN int_angle B A C     [] by fol MintEAD - InteriorWellDefined InteriorAngleSymmetry;\n    fol - BAMeqMAC;\n ";
|miz});;

let EuclidPropositionI_6 = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:2312:4:EuclidPropositionI_6:0" {miz|!(A:point) (B:point) (C:point).
    ~(Collinear:point->point->point->bool) (A:point) (B:point)
     (C:point) /\
    (angle:point->point->point->point->bool) (B:point) (A:point)
    (C:point) ===
    (angle:point->point->point->point->bool) (B:point) (C:point)
    (A:point)
    ==> (seg:point->point->point->bool) (B:point) (A:point) ===
        (seg:point->point->point->bool) (B:point) (C:point) [1] by StringToTactic "\n    intro_TAC !A B C, H1 H2;\n    ~(A = C)     [] by fol H1 NonCollinearImpliesDistinct;\n    seg C A === seg A C     [CAeqAC] by fol SegmentSymmetry - SEGMENT C2Reflexive;\n    ~Collinear B C A /\\  ~Collinear C B A /\\  ~Collinear B A C     [BCAncol] by fol H1 CollinearSymmetry;\n    angle A C B === angle C A B     [] by fol - ANGLE H2 C5Symmetric AngleSymmetry;\n    C,B,A cong A,B,C     [] by fol H1 BCAncol CAeqAC H2 - ASA;\n    fol - TriangleCong_DEF;\n ";
|miz});;

let IsoscelesExists = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:2326:4:IsoscelesExists:0" {miz|!(A:point) (B:point).
    ~((A:point) = (B:point))
    ==> (?(D:point).
             ~(Collinear:point->point->point->bool) (A:point) (D:point)
              (B:point) /\
             (seg:point->point->point->bool) (D:point) (A:point) ===
             (seg:point->point->point->bool) (D:point) (B:point)) [1] by StringToTactic "\n    intro_TAC !A B, H1;\n    consider l such that\n    Line l /\\  A IN l /\\  B IN l     [l_line] by fol H1 I1;\n    consider C such that\n    C NOTIN l     [notCl] by fol - ExistsPointOffLine;\n    ~Collinear C A B /\\  ~Collinear C B A /\\  ~Collinear A B C /\\  ~Collinear A C B /\\  ~Collinear B A C     [CABncol] by fol l_line H1 I1 Collinear_DEF - NOTIN;\n    angle C A B === angle C B A  \\/  angle C A B <_ang angle C B A  \\/  angle C B A <_ang angle C A B     [] by fol - ANGLE AngleTrichotomy;\n    case_split cong | less | greater     by fol -;\n    suppose angle C A B === angle C B A;\n      fol - CABncol EuclidPropositionI_6;\n    end;\n    suppose angle C A B <_ang angle C B A;\n      angle C A B <_ang angle A B C     [] by fol - AngleSymmetry;\n      consider E such that\n      E IN int_angle A B C  /\\   angle C A B === angle A B E     [Eexists] by fol CABncol ANGLE - AngleOrderingUse;\n      ~(B = E)     [notBE] by fol - InteriorEZHelp;\n      consider D such that\n      D IN Open (A, C)  /\\   D IN ray B E DIFF {B}     [Dexists] by fol Eexists Crossbar_THM;\n      D IN int_angle A B C     [] by fol Eexists - WholeRayInterior;\n      ~Collinear A D B     [ADBncol] by fol - InteriorEZHelp CollinearSymmetry;\n      ray B D = ray B E  /\\   ray A D = ray A C     [] by fol notBE Dexists RayWellDefined IntervalRay;\n      angle D A B === angle A B D     [] by fol Eexists - Angle_DEF;\n      fol ADBncol - AngleSymmetry EuclidPropositionI_6;\n    end;\n    suppose angle C B A <_ang angle C A B;\n      angle C B A <_ang angle B A C     [] by fol - AngleSymmetry;\n      consider E such that\n      E IN int_angle B A C  /\\   angle C B A === angle B A E     [Eexists] by fol CABncol ANGLE - AngleOrderingUse;\n      ~(A = E)     [notAE] by fol - InteriorEZHelp;\n      consider D such that\n      D IN Open (B, C) /\\  D IN ray A E DIFF {A}     [Dexists] by fol Eexists Crossbar_THM;\n      D IN int_angle B A C     [] by fol Eexists - WholeRayInterior;\n      ~Collinear A D B /\\  ~Collinear D A B /\\  ~Collinear D B A     [ADBncol] by fol - InteriorEZHelp CollinearSymmetry;\n      ray A D = ray A E  /\\   ray B D = ray B C     [] by fol notAE Dexists RayWellDefined IntervalRay;\n      angle D B A === angle B A D     [] by fol Eexists - Angle_DEF;\n      angle D A B === angle D B A     [] by fol AngleSymmetry  ADBncol ANGLE - C5Symmetric;\n      fol ADBncol - EuclidPropositionI_6;\n    end;\n ";
|miz});;

let MidpointExists = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:2371:4:MidpointExists:0" {miz|!(A:point) (B:point).
    ~((A:point) = (B:point))
    ==> (?(M:point).
             (M:point) IN
             (Open:point#point->point->bool) ((A:point),(B:point)) /\
             (seg:point->point->point->bool) (A:point) (M:point) ===
             (seg:point->point->point->bool) (M:point) (B:point)) [1] by StringToTactic "\n    intro_TAC !A B, H1;\n    consider D such that\n    ~Collinear A D B  /\\   seg D A === seg D B     [Dexists] by fol H1 IsoscelesExists;\n    consider F such that\n    F IN int_angle A D B  /\\   angle A D F === angle F D B     [Fexists] by fol - AngleBisector;\n    ~(D = F)     [notDF] by fol - InteriorEZHelp;\n    consider M such that\n    M IN Open (A, B) /\\   M IN ray D F DIFF {D}     [Mexists] by fol Fexists Crossbar_THM;\n    ray D M = ray D F     [] by fol notDF - RayWellDefined;\n    angle A D M === angle M D B     [ADMeqMDB] by fol Fexists - Angle_DEF;\n    M IN int_angle A D B     [] by fol Fexists Mexists WholeRayInterior;\n    ~(D = M) /\\  ~Collinear A D M /\\  ~Collinear B D M     [ADMncol] by fol - InteriorEZHelp InteriorAngleSymmetry;\n    seg D M === seg D M     [] by fol - SEGMENT C2Reflexive;\n    A,D,M cong B,D,M     [] by fol ADMncol Dexists - ADMeqMDB AngleSymmetry SAS;\n    fol Mexists - TriangleCong_DEF SegmentSymmetry;\n ";
|miz});;

let EuclidPropositionI_7short = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:2393:4:EuclidPropositionI_7short:0" {miz|!(A:point) (B:point) (C:point) (D:point) (a:point->bool).
    ~((A:point) = (B:point)) /\
    (Line:(point->bool)->bool) (a:point->bool) /\
    (A:point) IN (a:point->bool) /\
    (B:point) IN (a:point->bool)
    ==> ~((C:point) = (D:point)) /\
        (C:point) NOTIN (a:point->bool) /\
        (D:point) NOTIN (a:point->bool) /\
        (C:point),(D:point) same_side (a:point->bool)
    ==> (seg:point->point->point->bool) (A:point) (C:point) ===
        (seg:point->point->point->bool) (A:point) (D:point)
    ==> ~((seg:point->point->point->bool) (B:point) (C:point) ===
          (seg:point->point->point->bool) (B:point) (D:point)) [1] by StringToTactic "\n    intro_TAC !A B C D a, a_line, Csim_aD, ACeqAD;\n    ~(A = C) /\\  ~(A = D)     [AnotCD] by fol a_line Csim_aD NOTIN;\n    assume seg B C === seg B D     [Con] by fol;\n    seg C B === seg D B  /\\   seg A B === seg A B  /\\   seg A D === seg A D     [segeqs] by fol - SegmentSymmetry a_line AnotCD SEGMENT C2Reflexive;\n    ~Collinear A C B  /\\  ~Collinear A D B     [] by fol a_line I1 Csim_aD Collinear_DEF NOTIN;\n    A,C,B cong A,D,B     [] by fol - ACeqAD segeqs SSS;\n    angle B A C === angle B A D     [] by fol - TriangleCong_DEF;\n    ray A D = ray A C     [] by fol a_line Csim_aD - C4Uniqueness;\n    C IN ray A D DIFF {A}  /\\   D IN ray A D DIFF {A}     [] by fol AnotCD - EndpointInRay IN_DIFF IN_SING;\n    C = D     [] by fol AnotCD SEGMENT - ACeqAD segeqs C1;\n    fol - Csim_aD;\n ";
|miz});;

let EuclidPropositionI_7Help = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:2413:4:EuclidPropositionI_7Help:0" {miz|!(A:point) (B:point) (C:point) (D:point) (a:point->bool).
    ~((A:point) = (B:point))
    ==> (Line:(point->bool)->bool) (a:point->bool) /\
        (A:point) IN (a:point->bool) /\
        (B:point) IN (a:point->bool)
    ==> ~((C:point) = (D:point)) /\
        (C:point) NOTIN (a:point->bool) /\
        (D:point) NOTIN (a:point->bool) /\
        (C:point),(D:point) same_side (a:point->bool)
    ==> (seg:point->point->point->bool) (A:point) (C:point) ===
        (seg:point->point->point->bool) (A:point) (D:point)
    ==> (C:point) IN
        (int_triangle:point->point->point->point->bool) (D:point)
        (A:point)
        (B:point) \/
        (ConvexQuadrilateral:point->point->point->point->bool)
        (A:point)
        (B:point)
        (C:point)
        (D:point)
    ==> ~((seg:point->point->point->bool) (B:point) (C:point) ===
          (seg:point->point->point->bool) (B:point) (D:point)) [1] by StringToTactic "\n    intro_TAC !A B C D a, notAB, a_line, Csim_aD, ACeqAD, Int_ConvQuad;\n    ~(A = C) /\\  ~(A = D) /\\  ~(B = C) /\\  ~(B = D)     [Distinct] by fol a_line Csim_aD NOTIN SameSide_DEF;\n    case_split convex | CintDAB     by fol Int_ConvQuad;\n    suppose ConvexQuadrilateral A B C D;\n      A IN int_angle B C D  /\\   B IN int_angle C D A  /\\   Tetralateral A B C D     [ABint] by fol - ConvexQuad_DEF Quadrilateral_DEF;\n      ~Collinear B C D /\\  ~Collinear D C B /\\  ~Collinear C B D /\\  ~Collinear C D A /\\  ~Collinear D A C /\\  Angle (angle D C A) /\\  Angle (angle C D B)     [angCDB] by fol - Tetralateral_DEF CollinearSymmetry ANGLE;\n      angle C D A === angle D C A     [CDAeqDCA] by fol angCDB Distinct SEGMENT ACeqAD C2Symmetric IsoscelesCongBaseAngles;\n      A IN int_angle D C B  /\\   angle D C A === angle D C A  /\\   angle C D B === angle C D B     [] by fol ABint InteriorAngleSymmetry angCDB ANGLE C5Reflexive;\n      angle D C A <_ang angle D C B  /\\   angle C D B <_ang angle C D A     [] by fol angCDB ABint - AngleOrdering_DEF;\n      angle C D B <_ang angle D C B     [] by fol - angCDB CDAeqDCA AngleTrichotomy2 AngleOrderTransitivity;\n      ~(angle D C B === angle C D B)     [] by fol - AngleTrichotomy1 angCDB ANGLE C5Symmetric;\n      fol angCDB - IsoscelesCongBaseAngles;\n    end;\n    suppose C IN int_triangle D A B;\n      C IN int_angle A D B  /\\   C IN int_angle D A B     [CintADB] by fol - IN_InteriorTriangle InteriorAngleSymmetry;\n      ~Collinear A D C /\\  ~Collinear B D C     [ADCncol] by fol CintADB InteriorEZHelp InteriorAngleSymmetry;\n      ~Collinear D A C /\\  ~Collinear C D A /\\  ~Collinear A C D /\\  ~Collinear A D C     [DACncol] by fol - CollinearSymmetry;\n      ~Collinear B C D /\\  Angle (angle D C A) /\\  Angle (angle C D B) /\\  ~Collinear D C B     [angCDB] by fol ADCncol - CollinearSymmetry ANGLE;\n      angle C D A === angle D C A     [CDAeqDCA] by fol DACncol Distinct ADCncol SEGMENT ACeqAD C2Symmetric IsoscelesCongBaseAngles;\n      consider E such that\n      D IN Open (A, E) /\\  ~(D = E) /\\  Collinear A D E     [ADE] by fol Distinct B2' B1';\n      B IN int_angle C D E /\\  Collinear D A E     [BintCDE] by fol CintADB - InteriorReflectionInterior CollinearSymmetry;\n      ~Collinear C D E     [CDEncol] by fol DACncol - ADE NoncollinearityExtendsToLine;\n      consider F such that\n      F IN Open (B, D)  /\\   F IN ray A C DIFF {A}     [Fexists] by fol CintADB Crossbar_THM B1';\n      F IN int_angle B C D     [FintBCD] by fol ADCncol CollinearSymmetry - ConverseCrossbar;\n      ~Collinear D C F     [DCFncol] by fol Distinct ADCncol CollinearSymmetry Fexists B1' NoncollinearityExtendsToLine;\n      Collinear A C F  /\\   F IN ray D B DIFF {D}  /\\   C IN int_angle A D F     [] by fol Fexists IN_DIFF IN_SING IN_Ray B1' IntervalRayEZ CintADB InteriorWellDefined;\n      C IN Open (A, F)     [] by fol - AlternateConverseCrossbar;\n      angle A D C suppl angle C D E  /\\   angle A C D suppl angle D C F     [] by fol ADE DACncol - SupplementaryAngles_DEF;\n      angle C D E === angle D C F     [CDEeqDCF] by fol - CDAeqDCA AngleSymmetry SupplementsCongAnglesCong;\n      angle C D B <_ang angle C D E     [] by fol angCDB CDEncol BintCDE C5Reflexive AngleOrdering_DEF;\n      angle C D B <_ang angle D C F     [CDBlessDCF] by fol - DCFncol ANGLE CDEeqDCF AngleTrichotomy2;\n      angle D C F <_ang angle D C B     [] by fol DCFncol ANGLE angCDB FintBCD InteriorAngleSymmetry C5Reflexive AngleOrdering_DEF;\n      angle C D B <_ang angle D C B     [] by fol CDBlessDCF - AngleOrderTransitivity;\n      ~(angle D C B === angle C D B)     [] by fol - AngleTrichotomy1 angCDB CollinearSymmetry ANGLE C5Symmetric;\n      fol Distinct ADCncol CollinearSymmetry - IsoscelesCongBaseAngles;\n    end;\n ";
|miz});;

let EuclidPropositionI_7 = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:2461:4:EuclidPropositionI_7:0" {miz|!(A:point) (B:point) (C:point) (D:point) (a:point->bool).
    ~((A:point) = (B:point))
    ==> (Line:(point->bool)->bool) (a:point->bool) /\
        (A:point) IN (a:point->bool) /\
        (B:point) IN (a:point->bool)
    ==> ~((C:point) = (D:point)) /\
        (C:point) NOTIN (a:point->bool) /\
        (D:point) NOTIN (a:point->bool) /\
        (C:point),(D:point) same_side (a:point->bool)
    ==> (seg:point->point->point->bool) (A:point) (C:point) ===
        (seg:point->point->point->bool) (A:point) (D:point)
    ==> ~((seg:point->point->point->bool) (B:point) (C:point) ===
          (seg:point->point->point->bool) (B:point) (D:point)) [1] by StringToTactic "\n    intro_TAC !A B C D a, notAB, a_line, Csim_aD, ACeqAD;\n    ~Collinear A B C /\\  ~Collinear D A B     [ABCncol] by fol a_line notAB Csim_aD NonCollinearRaa CollinearSymmetry;\n    ~(A = C) /\\  ~(A = D) /\\  ~(B = C) /\\  ~(B = D) /\\  A NOTIN Open (C, D)     [Distinct] by fol a_line Csim_aD NOTIN SameSide_DEF;\n    ~Collinear A D C      [ADCncol]\n    proof\n      assume Collinear A D C     [Con] by fol;\n      C IN ray A D DIFF {A}  /\\   D IN ray A D DIFF {A}  /\\   seg A D === seg A D     [] by fol Distinct - IN_Ray EndpointInRay IN_DIFF IN_SING SEGMENT C2Reflexive;\n      fol Distinct SEGMENT - ACeqAD C1 Csim_aD;\n    qed;\n    D,C same_side a     [Dsim_aC] by fol a_line Csim_aD SameSideSymmetric;\n    seg A D === seg A C  /\\   seg B D === seg B D     [ADeqAC] by fol Distinct SEGMENT ACeqAD C2Symmetric C2Reflexive;\n    ~Collinear D A C /\\  ~Collinear C D A /\\  ~Collinear A C D /\\  ~Collinear A D C     [DACncol] by fol ADCncol CollinearSymmetry;\n    ~(seg B D === seg B C)  ==>  ~(seg B C === seg B D)     [BswitchDC] by fol Distinct SEGMENT C2Symmetric;\n    case_split BDCcol | BDCncol     by fol -;\n    suppose Collinear B D C;\n      B NOTIN Open (C, D)  /\\   C IN ray B D DIFF {B}  /\\   D IN ray B D DIFF {B}     [] by fol a_line Csim_aD SameSide_DEF NOTIN Distinct - IN_Ray Distinct IN_DIFF IN_SING EndpointInRay;\n      fol Distinct SEGMENT - ACeqAD ADeqAC C1 Csim_aD;\n    end;\n    suppose ~Collinear B D C;\n      Tetralateral A B C D     [] by fol notAB Distinct Csim_aD ABCncol - CollinearSymmetry DACncol Tetralateral_DEF;\n      ConvexQuadrilateral A B C D  \\/  C IN int_triangle D A B  \\/\n      ConvexQuadrilateral A B D C  \\/  D IN int_triangle C A B     [] by fol - a_line Csim_aD  FourChoicesTetralateral InteriorTriangleSymmetry;\n      fol notAB a_line Csim_aD Dsim_aC ACeqAD ADeqAC - EuclidPropositionI_7Help BswitchDC;\n    end;\n ";
|miz});;

let EuclidPropositionI_11 = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:2495:4:EuclidPropositionI_11:0" {miz|!A B. ~(A = B) ==> (?F. Right (angle A B F)) [1] by StringToTactic "\n    intro_TAC !A B, notAB;\n    consider C such that\n    B IN Open (A, C)  /\\   seg B C === seg B A     [ABC] by fol notAB SEGMENT C1OppositeRay;\n    ~(A = B) /\\  ~(A = C) /\\  ~(B = C) /\\  Collinear A B C     [Distinct] by fol ABC B1';\n    seg B A === seg B C     [BAeqBC] by fol - SEGMENT ABC C2Symmetric;\n    consider F such that\n    ~Collinear A F C  /\\   seg F A  === seg F C     [Fexists] by fol Distinct IsoscelesExists;\n    ~Collinear B F A /\\  ~Collinear B F C     [BFAncol] by fol - CollinearSymmetry Distinct NoncollinearityExtendsToLine;\n    ~Collinear A B F /\\  Angle (angle A B F)     [angABF] by fol BFAncol CollinearSymmetry ANGLE;\n    angle A B F suppl angle F B C     [ABFsuppl] by fol - ABC SupplementaryAngles_DEF;\n    ~(B = F)  /\\   seg B F === seg B F     [] by fol BFAncol NonCollinearImpliesDistinct SEGMENT C2Reflexive;\n    B,F,A cong B,F,C     [] by fol BFAncol - BAeqBC Fexists SSS;\n    angle A B F === angle F B C     [] by fol - TriangleCong_DEF AngleSymmetry;\n    fol angABF ABFsuppl - RightAngle_DEF;\n ";
|miz});;

let DropPerpendicularToLine = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:2516:4:DropPerpendicularToLine:0" {miz|!(P:point) (l:point->bool).
    (Line:(point->bool)->bool) (l:point->bool) /\
    (P:point) NOTIN (l:point->bool)
    ==> (?(E:point) (Q:point).
             (E:point) IN (l:point->bool) /\
             (Q:point) IN (l:point->bool) /\
             (Right:(point->bool)->bool)
             ((angle:point->point->point->point->bool) (P:point)
              (Q:point)
             (E:point))) [1] by StringToTactic "\n    intro_TAC !P l, l_line;\n    consider A B such that\n    A IN l /\\  B IN l /\\  ~(A = B)     [ABl] by fol l_line I2;\n    ~Collinear B A P /\\  ~Collinear P A B /\\  ~(A = P)     [BAPncol] by fol ABl l_line NonCollinearRaa CollinearSymmetry NOTIN;\n    Angle (angle B A P) /\\  Angle (angle P A B)     [angBAP] by fol - ANGLE AngleSymmetry;\n    consider P' such that\n    ~(A = P') /\\  P' NOTIN l /\\  ~(P,P' same_side l) /\\  seg A P' === seg A P  /\\   angle B A P' === angle B A P     [P'exists] by simplify C4OppositeSide - ABl BAPncol l_line;\n    consider Q such that\n    Q IN l /\\  Q IN Open (P, P') /\\  Collinear A B Q     [Qexists] by fol l_line - SameSide_DEF ABl Collinear_DEF;\n    ~Collinear B A P'     [BAP'ncol] by fol l_line ABl I1 Collinear_DEF P'exists NOTIN;\n    angle B A P === angle B A P'     [BAPeqBAP'] by fol - ANGLE angBAP P'exists C5Symmetric;\n    ?E. E IN l  /\\   ~Collinear P Q E  /\\   angle P Q E === angle E Q P'     []\n    proof\n      assume ~(A = Q) [notAQ] by fol ABl BAPncol BAPeqBAP' AngleSymmetry;\n      seg A Q  === seg A Q  /\\   seg A P === seg A P'     [APeqAP'] by fol - SEGMENT C2Reflexive BAPncol P'exists C2Symmetric;\n      ~Collinear Q A P' /\\  ~Collinear Q A P     [QAP'ncol] by fol notAQ l_line ABl Qexists P'exists NonCollinearRaa CollinearSymmetry;\n      angle Q A P === angle Q A P'     []\n      proof\n        case_split QAB | notQAB     by fol - NOTIN;\n        suppose A IN Open (Q, B);\n          angle B A P suppl angle P A Q   /\\   angle B A P' suppl angle P' A Q     [] by fol BAPncol BAP'ncol - B1'  SupplementaryAngles_DEF;\n          fol - BAPeqBAP' SupplementsCongAnglesCong AngleSymmetry;\n        end;\n        suppose A NOTIN Open (Q, B);\n          Q IN ray A B DIFF {A}     [QrayAB_A] by fol ABl Qexists notQAB IN_Ray notAQ IN_DIFF IN_SING;\n          ray A Q = ray A B     [] by fol - ABl RayWellDefined;\n          fol notAQ QrayAB_A - BAPeqBAP' Angle_DEF;\n        end;\n      qed;\n      Q,A,P cong Q,A,P'     [] by fol QAP'ncol APeqAP' - SAS;\n      fol - TriangleCong_DEF AngleSymmetry ABl QAP'ncol CollinearSymmetry;\n    qed;\n    consider E such that\n    E IN l /\\  ~Collinear P Q E /\\  angle P Q E === angle E Q P'     [Eexists] by fol -;\n    angle P Q E suppl angle E Q P'  /\\   Right (angle P Q E)     [] by fol - Qexists SupplementaryAngles_DEF RightAngle_DEF;\n    fol Eexists Qexists -;\n ";
|miz});;

let EuclidPropositionI_14 = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:2559:4:EuclidPropositionI_14:0" {miz|!(A:point) (B:point) (C:point) (D:point) (l:point->bool).
    (Line:(point->bool)->bool) (l:point->bool) /\
    (A:point) IN (l:point->bool) /\
    (B:point) IN (l:point->bool) /\
    ~((A:point) = (B:point))
    ==> (C:point) NOTIN (l:point->bool) /\
        (D:point) NOTIN (l:point->bool) /\
        ~((C:point),(D:point) same_side (l:point->bool))
    ==> (angle:point->point->point->point->bool) (C:point) (B:point)
        (A:point) suppl
        (angle:point->point->point->point->bool) (A:point) (B:point)
        (D:point)
    ==> (B:point) IN
        (Open:point#point->point->bool) ((C:point),(D:point)) [1] by StringToTactic "\n    intro_TAC !A B C D l, l_line, Cnsim_lD, CBAsupplABD;\n    ~(B = C) /\\  ~(B = D) /\\  ~Collinear C B A     [Distinct] by fol l_line Cnsim_lD NOTIN I1 Collinear_DEF;\n    consider E such that\n    B IN Open (C, E)     [CBE] by fol Distinct B2';\n    E NOTIN l /\\  ~(C,E same_side l)     [Csim_lE] by fol l_line NOTIN - BetweenLinear Cnsim_lD SameSide_DEF;\n    D,E same_side l     [Dsim_lE] by fol l_line Cnsim_lD - AtMost2Sides;\n    angle C B A suppl angle A B E     [] by fol Distinct CBE SupplementaryAngles_DEF;\n    angle A B D === angle A B E     [] by fol CBAsupplABD - SupplementUnique;\n    ray B E = ray B D     [] by fol l_line Csim_lE Cnsim_lD Dsim_lE - C4Uniqueness;\n    D IN ray B E DIFF {B}     [] by fol Distinct - EndpointInRay IN_DIFF IN_SING;\n    fol CBE - OppositeRaysIntersect1pointHelp B1';\n ";
|miz});;

(* Euclid's Proposition I.15 *)

let VerticalAnglesCong = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:2581:4:VerticalAnglesCong:0" {miz|!(A:point) (B:point) (O:point) (A':point) (B':point).
    ~(Collinear:point->point->point->bool) (A:point) (O:point)
     (B:point)
    ==> (O:point) IN
        (Open:point#point->point->bool) ((A:point),(A':point)) /\
        (O:point) IN
        (Open:point#point->point->bool) ((B:point),(B':point))
    ==> (angle:point->point->point->point->bool) (B:point) (O:point)
        (A':point) ===
        (angle:point->point->point->point->bool) (B':point) (O:point)
        (A:point) [1] by StringToTactic "\n    intro_TAC !A B O A' B', H1, H2;\n    angle A O B suppl angle B O A'     [AOBsupplBOA'] by fol H1 H2 SupplementaryAngles_DEF;\n    angle B O A suppl angle A O B'     [] by fol H1 CollinearSymmetry H2 SupplementaryAngles_DEF;\n    fol AOBsupplBOA' - AngleSymmetry SupplementUnique;\n ";
|miz});;

let EuclidPropositionI_16 = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:2593:4:EuclidPropositionI_16:0" {miz|!(A:point) (B:point) (C:point) (D:point).
    ~(Collinear:point->point->point->bool) (A:point) (B:point)
     (C:point) /\
    (C:point) IN (Open:point#point->point->bool) ((B:point),(D:point))
    ==> (angle:point->point->point->point->bool) (B:point) (A:point)
        (C:point) <_ang
        (angle:point->point->point->point->bool) (D:point) (C:point)
        (A:point) [1] by StringToTactic "\n    intro_TAC !A B C D, H1 H2;\n    ~(A = B) /\\  ~(A = C) /\\  ~(B = C)     [Distinct] by fol H1 NonCollinearImpliesDistinct;\n    consider l such that\n    Line l /\\  A IN l /\\  C IN l     [l_line] by fol Distinct I1;\n    consider m such that\n    Line m /\\  B IN m /\\  C IN m     [m_line] by fol Distinct I1;\n    D IN m     [Dm] by fol m_line H2 BetweenLinear;\n    consider E such that\n    E IN Open (A, C) /\\  seg A E === seg E C     [AEC] by fol Distinct MidpointExists;\n    ~(A = E) /\\  ~(E = C) /\\  Collinear A E C /\\  ~(B = E)     [AECcol] by fol - B1' H1;\n    E IN l     [El] by fol l_line AEC BetweenLinear;\n    consider F such that\n    E IN Open (B, F) /\\  seg E F === seg E B     [BEF] by fol AECcol SEGMENT C1OppositeRay;\n    ~(B = E) /\\  ~(B = F) /\\  ~(E = F) /\\  Collinear B E F     [BEF'] by fol BEF B1';\n    B NOTIN l     [notBl] by fol l_line Distinct I1 Collinear_DEF H1 NOTIN;\n    ~Collinear A E B /\\  ~Collinear C E B     [AEBncol] by fol AECcol l_line El notBl NonCollinearRaa CollinearSymmetry;\n    Angle (angle B A E)     [angBAE] by fol - CollinearSymmetry ANGLE;\n    ~Collinear C E F     [CEFncol] by fol AEBncol BEF' CollinearSymmetry NoncollinearityExtendsToLine;\n    angle B E A === angle F E C     [BEAeqFEC] by fol AEBncol AEC B1' BEF VerticalAnglesCong;\n    seg E A === seg E C  /\\   seg E B === seg E F     [] by fol AEC SegmentSymmetry AECcol BEF'  SEGMENT BEF C2Symmetric;\n    A,E,B cong C,E,F     [] by fol AEBncol CEFncol - BEAeqFEC AngleSymmetry SAS;\n    angle B A E === angle F C E     [BAEeqFCE] by fol - TriangleCong_DEF;\n    ~Collinear E C D     [ECDncol] by fol AEBncol H2 B1' CollinearSymmetry NoncollinearityExtendsToLine;\n    F NOTIN l /\\  D NOTIN l     [notFl] by fol l_line El Collinear_DEF CEFncol - NOTIN;\n    F IN ray B E DIFF {B}  /\\   E NOTIN m     [] by fol BEF IntervalRayEZ m_line Collinear_DEF AEBncol NOTIN;\n    F NOTIN m  /\\   F,E same_side m     [Fsim_mE] by fol m_line - RaySameSide;\n    ~(B,F same_side l)  /\\   ~(B,D same_side l)     [] by fol El l_line BEF H2 SameSide_DEF;\n    F,D same_side l     [] by fol l_line notBl notFl - AtMost2Sides;\n    F IN int_angle E C D     [] by fol ECDncol l_line El m_line Dm notFl Fsim_mE - IN_InteriorAngle;\n    angle B A E <_ang angle E C D     [BAElessECD] by fol angBAE ECDncol - BAEeqFCE AngleSymmetry AngleOrdering_DEF;\n    ray A E = ray A C  /\\   ray C E = ray C A     [] by fol AEC B1' IntervalRay;\n    angle B A C <_ang angle A C D     [] by fol BAElessECD - Angle_DEF;\n    fol - AngleSymmetry;\n ";
|miz});;

let ExteriorAngle = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:2634:4:ExteriorAngle:0" {miz|!(A:point) (B:point) (C:point) (D:point).
    ~(Collinear:point->point->point->bool) (A:point) (B:point)
     (C:point) /\
    (C:point) IN (Open:point#point->point->bool) ((B:point),(D:point))
    ==> (angle:point->point->point->point->bool) (A:point) (B:point)
        (C:point) <_ang
        (angle:point->point->point->point->bool) (A:point) (C:point)
        (D:point) [1] by StringToTactic "\n    intro_TAC !A B C D, H1 H2;\n    ~(C = D) /\\  C IN Open (D, B) /\\  Collinear B C D     [H2'] by fol H2 BetweenLinear B1';\n    ~Collinear B A C /\\  ~(A = C)     [BACncol] by fol H1 CollinearSymmetry NonCollinearImpliesDistinct;\n    consider E such that\n    C IN Open (A, E)     [ACE] by fol - B2';\n    ~(C = E) /\\  C IN Open (E, A) /\\  Collinear A C E     [ACE'] by fol - B1';\n    ~Collinear A C D /\\  ~Collinear D C E     [DCEncol] by fol H1 CollinearSymmetry H2' - NoncollinearityExtendsToLine;\n    angle A B C <_ang angle E C B     [ABClessECB] by fol BACncol ACE EuclidPropositionI_16;\n    angle E C B === angle A C D     [] by fol DCEncol ACE' H2' VerticalAnglesCong;\n    fol ABClessECB DCEncol ANGLE - AngleTrichotomy2;\n ";
|miz});;

let EuclidPropositionI_17 = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:2652:4:EuclidPropositionI_17:0" {miz|!(A:point) (B:point) (C:point) (alpha:point->bool) (beta:point->bool) 
    (gamma:point->bool).
    ~(Collinear:point->point->point->bool) (A:point) (B:point)
     (C:point) /\
    (alpha:point->bool) =
    (angle:point->point->point->point->bool) (A:point) (B:point)
    (C:point) /\
    (beta:point->bool) =
    (angle:point->point->point->point->bool) (B:point) (C:point)
    (A:point)
    ==> (beta:point->bool) suppl (gamma:point->bool)
    ==> (alpha:point->bool) <_ang (gamma:point->bool) [1] by StringToTactic "\n    intro_TAC !A B C alpha beta gamma, H1, H2;\n    Angle gamma     [anggamma] by fol H2 SupplementImpliesAngle;\n    ~(A = B) /\\  ~(A = C) /\\  ~(B = C)     [Distinct] by fol H1 NonCollinearImpliesDistinct;\n    ~Collinear B A C /\\  ~Collinear A C B     [BACncol] by fol H1 CollinearSymmetry;\n    consider D such that\n    C IN Open (A, D)     [ACD] by fol Distinct B2';\n    angle A B C <_ang angle D C B     [ABClessDCB] by fol BACncol ACD EuclidPropositionI_16;\n    beta suppl angle B C D     [] by fol - H1 AngleSymmetry BACncol ACD SupplementaryAngles_DEF;\n    angle B C D === gamma     [] by fol H2 - SupplementUnique;\n    fol ABClessDCB H1 AngleSymmetry anggamma - AngleTrichotomy2;\n ";
|miz});;

let EuclidPropositionI_18 = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:2671:4:EuclidPropositionI_18:0" {miz|!(A:point) (B:point) (C:point).
    ~(Collinear:point->point->point->bool) (A:point) (B:point)
     (C:point) /\
    (seg:point->point->point->bool) (A:point) (C:point) <__
    (seg:point->point->point->bool) (A:point) (B:point)
    ==> (angle:point->point->point->point->bool) (A:point) (B:point)
        (C:point) <_ang
        (angle:point->point->point->point->bool) (B:point) (C:point)
        (A:point) [1] by StringToTactic "\n    intro_TAC !A B C, H1 H2;\n    ~(A = B) /\\  ~(A = C)     [Distinct] by fol H1 NonCollinearImpliesDistinct;\n    consider D such that\n    D IN Open (A, B) /\\  seg A C === seg A D     [ADB] by fol Distinct SEGMENT H2 SegmentOrderingUse;\n    ~(D = A) /\\  ~(D = B) /\\  D IN Open (B, A) /\\  Collinear A D B /\\  ray B D = ray B A     [ADB'] by fol - B1' IntervalRay;\n    D IN int_angle A C B  /\\  ~Collinear A C B      [DintACB] by fol H1 CollinearSymmetry ADB ConverseCrossbar;\n    ~Collinear D A C /\\  ~Collinear C B D /\\  ~Collinear C D A     [DACncol] by fol H1 CollinearSymmetry ADB' NoncollinearityExtendsToLine;\n    seg A D === seg A C     [] by fol ADB' Distinct SEGMENT ADB C2Symmetric;\n    angle C D A === angle A C D     [] by fol DACncol - IsoscelesCongBaseAngles AngleSymmetry;\n    angle C D A <_ang angle A C B     [CDAlessACB] by fol DACncol ANGLE H1 DintACB - AngleOrdering_DEF;\n    angle B D C suppl angle C D A     [] by fol DACncol CollinearSymmetry ADB' SupplementaryAngles_DEF;\n    angle C B D <_ang angle C D A     [] by fol DACncol - EuclidPropositionI_17;\n    angle C B D <_ang angle A C B     [] by fol - CDAlessACB AngleOrderTransitivity;\n    fol - ADB' Angle_DEF AngleSymmetry;\n ";
|miz});;

let EuclidPropositionI_19 = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:2693:4:EuclidPropositionI_19:0" {miz|!(A:point) (B:point) (C:point).
    ~(Collinear:point->point->point->bool) (A:point) (B:point)
     (C:point) /\
    (angle:point->point->point->point->bool) (A:point) (B:point)
    (C:point) <_ang
    (angle:point->point->point->point->bool) (B:point) (C:point)
    (A:point)
    ==> (seg:point->point->point->bool) (A:point) (C:point) <__
        (seg:point->point->point->bool) (A:point) (B:point) [1] by StringToTactic "\n    intro_TAC !A B C, H1 H2;\n    ~Collinear B A C /\\  ~Collinear B C A /\\  ~Collinear A C B     [BACncol] by fol H1 CollinearSymmetry;\n    ~(A = B) /\\  ~(A = C)     [Distinct] by fol H1 NonCollinearImpliesDistinct;\n    assume ~(seg A C  <__ seg A B)     [Con] by fol;\n    seg A B === seg A C   \\/  seg A B  <__ seg A C     [] by fol Distinct SEGMENT - SegmentTrichotomy;\n    case_split cong | less     by fol -;\n    suppose seg A B === seg A C;\n      angle C B A === angle B C A     [] by fol BACncol - IsoscelesCongBaseAngles;\n      fol - AngleSymmetry H2 AngleTrichotomy1;\n    end;\n    suppose seg A B  <__ seg A C;\n      angle A C B <_ang angle C B A     [] by fol BACncol - EuclidPropositionI_18;\n      fol H1 BACncol ANGLE - AngleSymmetry H2 AngleTrichotomy;\n    end;\n ";
|miz});;

let EuclidPropositionI_20 = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:2715:4:EuclidPropositionI_20:0" {miz|!(A:point) (B:point) (C:point) (D:point).
    ~(Collinear:point->point->point->bool) (A:point) (B:point)
     (C:point)
    ==> (A:point) IN
        (Open:point#point->point->bool) ((B:point),(D:point)) /\
        (seg:point->point->point->bool) (A:point) (D:point) ===
        (seg:point->point->point->bool) (A:point) (C:point)
    ==> (seg:point->point->point->bool) (B:point) (C:point) <__
        (seg:point->point->point->bool) (B:point) (D:point) [1] by StringToTactic "\n    intro_TAC !A B C D, H1, H2;\n    ~(B = D) /\\  ~(A = D) /\\  A IN Open (D, B) /\\  Collinear B A D /\\  ray D A = ray D B     [BAD'] by fol H2 B1' IntervalRay;\n    ~Collinear C A D     [CADncol] by fol H1 CollinearSymmetry BAD' NoncollinearityExtendsToLine;\n    ~Collinear D C B /\\  ~Collinear B D C     [DCBncol] by fol H1 CollinearSymmetry BAD' NoncollinearityExtendsToLine;\n    Angle (angle C D A)     [angCDA] by fol CADncol CollinearSymmetry ANGLE;\n    angle C D A === angle D C A     [CDAeqDCA] by fol CADncol CollinearSymmetry H2 IsoscelesCongBaseAngles;\n    A IN int_angle D C B     [] by fol DCBncol BAD' ConverseCrossbar;\n    angle C D A <_ang angle D C B     [] by fol angCDA DCBncol - CDAeqDCA AngleOrdering_DEF;\n    angle B D C <_ang angle D C B     [] by fol - BAD' Angle_DEF AngleSymmetry;\n    fol DCBncol - EuclidPropositionI_19;\n ";
|miz});;

let EuclidPropositionI_21 = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:2733:4:EuclidPropositionI_21:0" {miz|!(A:point) (B:point) (C:point) (D:point).
    ~(Collinear:point->point->point->bool) (A:point) (B:point)
     (C:point) /\
    (D:point) IN
    (int_triangle:point->point->point->point->bool) (A:point) (B:point)
    (C:point)
    ==> (angle:point->point->point->point->bool) (A:point) (B:point)
        (C:point) <_ang
        (angle:point->point->point->point->bool) (C:point) (D:point)
        (A:point) [1] by StringToTactic "\n    intro_TAC !A B C D, H1 H2;\n    ~(B = A) /\\  ~(B = C) /\\  ~(A = C)     [Distinct] by fol H1 NonCollinearImpliesDistinct;\n    D IN int_angle B A C  /\\   D IN int_angle C B A     [DintTri] by fol H2 IN_InteriorTriangle InteriorAngleSymmetry;\n    consider E such that\n    E IN Open (B, C) /\\  E IN ray A D DIFF {A}     [BEC] by fol - Crossbar_THM;\n    ~(B = E) /\\  ~(E = C) /\\  Collinear B E C  /\\   Collinear A D E      [BEC'] by fol - B1' IN_Ray IN_DIFF IN_SING;\n    ray B E = ray B C  /\\   E IN ray B C DIFF {B}     [rBErBC] by fol BEC IntervalRay IntervalRayEZ;\n    D IN int_angle A B E     [DintABE] by fol DintTri - InteriorAngleSymmetry InteriorWellDefined;\n    D IN Open (A, E)     [ADE] by fol BEC' - AlternateConverseCrossbar;\n    ray E D = ray E A     [rEDrEA] by fol - B1' IntervalRay;\n    ~Collinear A B E /\\  ~Collinear B E A  /\\  ~Collinear C B D /\\  ~(A = D)     [ABEncol] by fol DintABE IN_InteriorAngle CollinearSymmetry DintTri InteriorEZHelp;\n    ~Collinear E D C /\\  ~Collinear C E D     [EDCncol] by fol - CollinearSymmetry BEC'  NoncollinearityExtendsToLine;\n    angle A B E <_ang angle A E C  /\\   angle C E D = angle D E C     [] by fol ABEncol BEC ExteriorAngle AngleSymmetry;\n    angle A B C <_ang angle C E D     [ABClessAEC] by fol - rBErBC rEDrEA Angle_DEF;\n    angle C E D  <_ang  angle C D A     [] by fol EDCncol ADE B1' ExteriorAngle;\n    fol ABClessAEC - AngleOrderTransitivity;\n ";
|miz});;

let AngleTrichotomy3 = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:2757:4:AngleTrichotomy3:0" {miz|!(alpha:point->bool) (beta:point->bool) (gamma:point->bool).
    (alpha:point->bool) <_ang (beta:point->bool) /\
    (Angle:(point->bool)->bool) (gamma:point->bool) /\
    (gamma:point->bool) === (alpha:point->bool)
    ==> (gamma:point->bool) <_ang (beta:point->bool) [1] by StringToTactic "\n    intro_TAC !alpha beta gamma, H1;\n    consider A O B G such that\n    Angle alpha /\\  ~Collinear A O B /\\  beta = angle A O B /\\  G IN int_angle A O B /\\  alpha === angle A O G     [H1'] by fol H1 AngleOrdering_DEF;\n    ~Collinear A O G     [] by fol - InteriorEZHelp;\n    gamma === angle A O G     [] by fol H1 H1' - ANGLE C5Transitive;\n    fol H1 H1' - AngleOrdering_DEF;\n ";
|miz});;

let InteriorCircleConvexHelp = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:2770:4:InteriorCircleConvexHelp:0" {miz|!(O:point) (A:point) (B:point) (C:point).
    ~(Collinear:point->point->point->bool) (A:point) (O:point)
     (C:point)
    ==> (B:point) IN
        (Open:point#point->point->bool) ((A:point),(C:point))
    ==> (seg:point->point->point->bool) (O:point) (A:point) <__
        (seg:point->point->point->bool) (O:point) (C:point) \/
        (seg:point->point->point->bool) (O:point) (A:point) ===
        (seg:point->point->point->bool) (O:point) (C:point)
    ==> (seg:point->point->point->bool) (O:point) (B:point) <__
        (seg:point->point->point->bool) (O:point) (C:point) [1] by StringToTactic "\n    intro_TAC !O A B C, H1, H2, H3;\n    ~Collinear O C A /\\  ~Collinear C O A /\\  ~(O = A) /\\  ~(O = C)     [H1'] by fol H1 CollinearSymmetry NonCollinearImpliesDistinct;\n    ray A B = ray A C  /\\   ray C B = ray C A     [equal_rays] by fol H2 IntervalRay B1';\n    angle O C A <_ang angle C A O  \\/  angle O C A === angle C A O     []\n    proof\n      assume seg O A === seg O C [seg_eq] by fol H3 H1' EuclidPropositionI_18;\n      seg O C === seg O A     [] by fol H1' SEGMENT - C2Symmetric;\n      fol H1' - IsoscelesCongBaseAngles AngleSymmetry;\n    qed;\n    angle O C B <_ang angle B A O  \\/  angle O C B === angle B A O     [] by fol - equal_rays Angle_DEF;\n    angle B C O <_ang angle O A B  \\/  angle B C O === angle O A B     [BCOlessOAB] by fol - AngleSymmetry;\n    ~Collinear O A B /\\  ~Collinear B C O /\\  ~Collinear O C B     [OABncol] by fol H1 CollinearSymmetry H2 B1' NoncollinearityExtendsToLine;\n    angle O A B <_ang angle O B C     [] by fol - H2 ExteriorAngle;\n    angle B C O <_ang angle O B C     [] by fol BCOlessOAB - AngleOrderTransitivity OABncol ANGLE - AngleTrichotomy3;\n    fol OABncol - AngleSymmetry EuclidPropositionI_19;\n ";
|miz});;

let InteriorCircleConvex = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:2794:4:InteriorCircleConvex:0" {miz|!(O:point) (R:point) (A:point) (B:point) (C:point).
    ~((O:point) = (R:point))
    ==> (B:point) IN
        (Open:point#point->point->bool) ((A:point),(C:point))
    ==> (A:point) IN
        (int_circle:point->point->point->bool) (O:point) (R:point) /\
        (C:point) IN
        (int_circle:point->point->point->bool) (O:point) (R:point)
    ==> (B:point) IN
        (int_circle:point->point->point->bool) (O:point) (R:point) [1] by StringToTactic "\n    intro_TAC !O R A B C, H1, H2, H3;\n    ~(A = B) /\\  ~(A = C) /\\  ~(B = C) /\\  B IN Open (C, A)     [H2'] by fol H2 B1';\n    (A = O  \\/  seg O A <__ seg O R)  /\\   (C = O  \\/  seg O C <__ seg O R)     [ACintOR] by fol H3 H1 IN_InteriorCircle;\n    case_split OAC | OnotAC     by fol -;\n    suppose O = A \\/ O = C;\n      B IN Open (O, C)  \\/  B IN Open (O, A)     [] by fol - H2 B1';\n      seg O B <__ seg O A /\\  ~(O = A)  \\/  seg O B <__ seg O C /\\  ~(O = C)     [] by fol - B1' SEGMENT C2Reflexive  SegmentOrdering_DEF;\n      seg O B <__ seg O R     [] by fol - ACintOR SegmentOrderTransitivity;\n      fol - H1 IN_InteriorCircle;\n    end;\n    suppose ~(O = A) /\\  ~(O = C);\n      case_split AOCncol | AOCcol     by fol -;\n      suppose ~Collinear A O C;\n        seg O A <__ seg O C  \\/  seg O A === seg O C  \\/  seg O C <__ seg O A     [] by fol OnotAC SEGMENT  SegmentTrichotomy;\n        seg O B <__ seg O C  \\/  seg O B <__ seg O A     [] by fol AOCncol H2 - InteriorCircleConvexHelp CollinearSymmetry B1';\n        fol OnotAC ACintOR - SegmentOrderTransitivity H1 IN_InteriorCircle;\n      end;\n      suppose Collinear A O C;\n        consider l such that\n        Line l /\\  A IN l /\\  C IN l     [l_line] by fol H2' I1;\n        Collinear B A O /\\  Collinear B C O     [OABCcol] by fol - H2 BetweenLinear H2' AOCcol CollinearLinear Collinear_DEF;\n        B NOTIN Open (O, A) /\\  B NOTIN Open (O, C)  ==>  B = O     []\n        proof\n          intro_TAC Assumption;\n          O IN ray B A INTER ray B C     [] by fol H2' OABCcol - IN_Ray IN_INTER;\n          fol - H2 OppositeRaysIntersect1point IN_SING;\n        qed;\n        B IN Open (O, A)  \\/  B IN Open (O, C)  \\/  B = O     [] by fol - NOTIN;\n        seg O B <__ seg O A  \\/  seg O B <__ seg O C  \\/  B = O     [] by fol - B1' SEGMENT C2Reflexive  SegmentOrdering_DEF;\n        seg O B <__ seg O R  \\/  B = O     [] by fol - ACintOR OnotAC SegmentOrderTransitivity;\n        fol - H1 IN_InteriorCircle;\n      end;\n    end;\n ";
|miz});;

let SegmentTrichotomy3 = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:2836:4:SegmentTrichotomy3:0" {miz|!(s:point->bool) (t:point->bool) (u:point->bool).
    (s:point->bool) <__ (t:point->bool) /\
    (Segment:(point->bool)->bool) (u:point->bool) /\
    (u:point->bool) === (s:point->bool)
    ==> (u:point->bool) <__ (t:point->bool) [1] by StringToTactic "\n    intro_TAC !s t u, H1;\n    consider C D X such that\n    Segment s /\\  t = seg C D /\\  X IN Open (C, D) /\\  s === seg C X /\\  ~(C = X)     [H1'] by fol H1 SegmentOrdering_DEF B1';\n    u === seg C X     [] by fol H1 - SEGMENT C2Transitive;\n    fol H1 H1' - SegmentOrdering_DEF;\n ";
|miz});;

let EuclidPropositionI_24Help = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:2848:4:EuclidPropositionI_24Help:0" {miz|!(O:point) (A:point) (C:point) (O':point) (D:point) (M:point).
    ~(Collinear:point->point->point->bool) (A:point) (O:point)
     (C:point) /\
    ~(Collinear:point->point->point->bool) (D:point) (O':point)
     (M:point)
    ==> (seg:point->point->point->bool) (O':point) (D:point) ===
        (seg:point->point->point->bool) (O:point) (A:point) /\
        (seg:point->point->point->bool) (O':point) (M:point) ===
        (seg:point->point->point->bool) (O:point) (C:point)
    ==> (angle:point->point->point->point->bool) (D:point) (O':point)
        (M:point) <_ang
        (angle:point->point->point->point->bool) (A:point) (O:point)
        (C:point)
    ==> (seg:point->point->point->bool) (O:point) (A:point) <__
        (seg:point->point->point->bool) (O:point) (C:point) \/
        (seg:point->point->point->bool) (O:point) (A:point) ===
        (seg:point->point->point->bool) (O:point) (C:point)
    ==> (seg:point->point->point->bool) (D:point) (M:point) <__
        (seg:point->point->point->bool) (A:point) (C:point) [1] by StringToTactic "\n    intro_TAC !O A C O' D M, H1, H2, H3, H4;\n    consider K such that\n    K IN int_angle A O C /\\  angle D O' M === angle A O K     [KintAOC] by fol H1 ANGLE H3 AngleOrderingUse;\n    ~(O = C) /\\  ~(D = M) /\\  ~(O' = M) /\\  ~(O = K)     [Distinct] by fol H1 NonCollinearImpliesDistinct - InteriorEZHelp;\n    consider B such that\n    B IN ray O K DIFF {O}  /\\   seg O B === seg O C     [BrOK] by fol Distinct SEGMENT - C1;\n    ray O B = ray O K     [] by fol Distinct - RayWellDefined;\n    angle D O' M === angle A O B     [DO'MeqAOB] by fol KintAOC - Angle_DEF;\n    B IN int_angle A O C     [BintAOC] by fol KintAOC BrOK WholeRayInterior;\n    ~(B = O) /\\  ~Collinear A O B     [AOBncol] by fol - InteriorEZHelp;\n    seg O C === seg O B     [OCeqOB] by fol Distinct - SEGMENT BrOK C2Symmetric;\n    seg O' M === seg O B     [] by fol Distinct SEGMENT AOBncol H2 - C2Transitive;\n    D,O',M cong A,O,B     [] by fol H1 AOBncol H2 - DO'MeqAOB SAS;\n    seg D M === seg A B     [DMeqAB] by fol - TriangleCong_DEF;\n    consider G such that\n    G IN Open (A, C)  /\\   G IN ray O B DIFF {O}  /\\   ~(G = O)     [AGC] by fol BintAOC Crossbar_THM B1' IN_DIFF IN_SING;\n    Segment (seg O G) /\\  ~(O = B)     [notOB] by fol - SEGMENT BrOK IN_DIFF IN_SING;\n    seg O G <__ seg O C     [] by fol H1 AGC H4 InteriorCircleConvexHelp;\n    seg O G <__ seg O B     [] by fol - OCeqOB BrOK SEGMENT SegmentTrichotomy2 IN_DIFF IN_SING;\n    consider G' such that\n    G' IN Open (O, B)  /\\   seg O G === seg O G'     [OG'B] by fol notOB - SegmentOrderingUse;\n    ~(G' = O)  /\\   seg O G' === seg O G'  /\\   Segment (seg O G')     [notG'O] by fol - B1' SEGMENT C2Reflexive SEGMENT;\n    G' IN ray O B DIFF {O}     [] by fol OG'B IntervalRayEZ;\n    G' = G  /\\   G IN Open (B, O)     [] by fol notG'O notOB - AGC OG'B C1 B1';\n    ConvexQuadrilateral B A O C     [] by fol H1 - AGC DiagonalsIntersectImpliesConvexQuad;\n    A IN int_angle O C B  /\\   O IN int_angle C B A  /\\   Quadrilateral B A O C     [OintCBA] by fol - ConvexQuad_DEF;\n    A IN int_angle B C O     [AintBCO] by fol - InteriorAngleSymmetry;\n    Tetralateral B A O C     [] by fol OintCBA Quadrilateral_DEF;\n    ~Collinear C B A  /\\  ~Collinear B C O /\\  ~Collinear C O B /\\  ~Collinear C B O     [BCOncol] by fol - Tetralateral_DEF CollinearSymmetry;\n    angle B C O === angle C B O     [BCOeqCBO] by fol - OCeqOB IsoscelesCongBaseAngles;\n    ~Collinear B C A /\\  ~Collinear A C B     [ACBncol] by fol AintBCO InteriorEZHelp CollinearSymmetry;\n    angle B C A === angle B C A  /\\   Angle (angle B C A)  /\\   angle C B O === angle C B O     [CBOref] by fol - ANGLE BCOncol C5Reflexive;\n    angle B C A <_ang angle B C O     [] by fol - BCOncol ANGLE AintBCO AngleOrdering_DEF;\n    angle B C A <_ang angle C B O     [BCAlessCBO] by fol - BCOncol ANGLE BCOeqCBO AngleTrichotomy2;\n    angle C B O <_ang angle C B A     [] by fol BCOncol ANGLE OintCBA CBOref AngleOrdering_DEF;\n    angle A C B <_ang angle C B A     [] by fol BCAlessCBO - AngleOrderTransitivity AngleSymmetry;\n    seg A B <__ seg A C     [] by fol ACBncol - EuclidPropositionI_19;\n    fol - Distinct SEGMENT DMeqAB SegmentTrichotomy3;\n";
|miz});;

let EuclidPropositionI_24 = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:2896:4:EuclidPropositionI_24:0" {miz|!(O:point) (A:point) (C:point) (O':point) (D:point) (M:point).
    ~(Collinear:point->point->point->bool) (A:point) (O:point)
     (C:point) /\
    ~(Collinear:point->point->point->bool) (D:point) (O':point)
     (M:point)
    ==> (seg:point->point->point->bool) (O':point) (D:point) ===
        (seg:point->point->point->bool) (O:point) (A:point) /\
        (seg:point->point->point->bool) (O':point) (M:point) ===
        (seg:point->point->point->bool) (O:point) (C:point)
    ==> (angle:point->point->point->point->bool) (D:point) (O':point)
        (M:point) <_ang
        (angle:point->point->point->point->bool) (A:point) (O:point)
        (C:point)
    ==> (seg:point->point->point->bool) (D:point) (M:point) <__
        (seg:point->point->point->bool) (A:point) (C:point) [1] by StringToTactic "\n    intro_TAC !O A C O' D M, H1, H2, H3;\n    ~(O = A) /\\  ~(O = C) /\\  ~Collinear C O A /\\  ~Collinear M O' D     [Distinct] by fol H1 NonCollinearImpliesDistinct CollinearSymmetry;\n    seg O A === seg O C  \\/  seg O A <__ seg O C  \\/  seg O C <__ seg O A     [3pos] by fol  - SEGMENT SegmentTrichotomy;\n    assume seg O C <__ seg O A [H4] by fol 3pos H1 H2 H3 EuclidPropositionI_24Help;\n    angle M O' D <_ang angle C O A     [] by fol H3 AngleSymmetry;\n    fol Distinct H3 AngleSymmetry H2 H4 EuclidPropositionI_24Help SegmentSymmetry;\n ";
|miz});;

let EuclidPropositionI_25 = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:2911:4:EuclidPropositionI_25:0" {miz|!(O:point) (A:point) (C:point) (O':point) (D:point) (M:point).
    ~(Collinear:point->point->point->bool) (A:point) (O:point)
     (C:point) /\
    ~(Collinear:point->point->point->bool) (D:point) (O':point)
     (M:point)
    ==> (seg:point->point->point->bool) (O':point) (D:point) ===
        (seg:point->point->point->bool) (O:point) (A:point) /\
        (seg:point->point->point->bool) (O':point) (M:point) ===
        (seg:point->point->point->bool) (O:point) (C:point)
    ==> (seg:point->point->point->bool) (D:point) (M:point) <__
        (seg:point->point->point->bool) (A:point) (C:point)
    ==> (angle:point->point->point->point->bool) (D:point) (O':point)
        (M:point) <_ang
        (angle:point->point->point->point->bool) (A:point) (O:point)
        (C:point) [1] by StringToTactic "\n    intro_TAC !O A C O' D M, H1, H2, H3;\n    ~(O = A) /\\  ~(O = C) /\\  ~(A = C) /\\  ~(D = M) /\\  ~(O' = D) /\\  ~(O' = M)     [Distinct] by fol H1 NonCollinearImpliesDistinct;\n    assume ~(angle D O' M <_ang angle A O C)     [Contradiction] by fol;\n    angle D O' M === angle A O C  \\/  angle A O C <_ang angle D O' M     [] by fol H1 ANGLE - AngleTrichotomy;\n    case_split Cong | Con     by fol -;\n    suppose angle D O' M === angle A O C;\n      D,O',M cong A,O,C     [] by fol H1 H2 - SAS;\n      seg D M === seg A C     [] by fol - TriangleCong_DEF;\n      fol Distinct SEGMENT - H3 SegmentTrichotomy;\n    end;\n    suppose angle A O C <_ang angle D O' M;\n      seg O A === seg O' D  /\\   seg O C  === seg O' M     [H2'] by fol Distinct SEGMENT H2 C2Symmetric;\n      seg A C <__ seg D M     [] by fol H1 - Con EuclidPropositionI_24;\n      fol Distinct SEGMENT - H3 SegmentTrichotomy;\n    end;\n ";
|miz});;

let AAS = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:2935:4:AAS:0" {miz|!(A:point) (B:point) (C:point) (A':point) (B':point) (C':point).
    ~(Collinear:point->point->point->bool) (A:point) (B:point)
     (C:point) /\
    ~(Collinear:point->point->point->bool) (A':point) (B':point)
     (C':point)
    ==> (angle:point->point->point->point->bool) (A:point) (B:point)
        (C:point) ===
        (angle:point->point->point->point->bool) (A':point) (B':point)
        (C':point) /\
        (angle:point->point->point->point->bool) (B:point) (C:point)
        (A:point) ===
        (angle:point->point->point->point->bool) (B':point) (C':point)
        (A':point)
    ==> (seg:point->point->point->bool) (A:point) (B:point) ===
        (seg:point->point->point->bool) (A':point) (B':point)
    ==> (A:point),(B:point),(C:point) cong
        (A':point),(B':point),(C':point) [1] by StringToTactic "\n    intro_TAC !A B C A' B' C', H1, H2, H3;\n    ~(A = B) /\\  ~(B = C) /\\  ~(B' = C')     [Distinct] by fol H1 NonCollinearImpliesDistinct;\n    consider G such that\n    G IN ray B C DIFF {B} /\\  seg B G === seg B' C'     [Gexists] by fol Distinct SEGMENT C1;\n    ~(G = B)  /\\   B NOTIN Open (G, C)  /\\  Collinear G B C     [notGBC] by fol - IN_Ray CollinearSymmetry IN_DIFF IN_SING;\n    ~Collinear A B G /\\  ~Collinear B G A     [ABGncol] by fol H1 notGBC CollinearSymmetry NoncollinearityExtendsToLine;\n    ray B G = ray B C     [] by fol Distinct Gexists RayWellDefined;\n    angle A B G = angle A B C     [] by fol Distinct - Angle_DEF;\n    A,B,G cong A',B',C'     [ABGcongA'B'C'] by fol H1 ABGncol H3 SegmentSymmetry H2 - Gexists SAS;\n    angle B G A === angle B' C' A'     [BGAeqB'C'A'] by fol - TriangleCong_DEF;\n    ~Collinear B C A  /\\  ~Collinear B' C' A'     [BCAncol] by fol H1 CollinearSymmetry;\n    angle B' C' A' === angle B C A  /\\   angle B C A === angle B C A     [BCArefl] by fol - ANGLE H2 C5Symmetric C5Reflexive;\n    angle B G A === angle B C A     [BGAeqBCA] by fol ABGncol BCAncol ANGLE BGAeqB'C'A' - C5Transitive;\n    assume ~(G = C)     [notGC] by fol BGAeqBCA ABGcongA'B'C';\n    ~Collinear A C G /\\  ~Collinear A G C     [ACGncol] by fol H1 notGBC - CollinearSymmetry NoncollinearityExtendsToLine;\n    C IN Open (B, G) \\/ G IN Open (C, B)     [] by fol notGBC notGC Distinct B3' NOTIN;\n    case_split BCG |  CGB by fol -;\n    suppose C IN Open (B, G) ;\n      C IN Open (G, B)  /\\  ray G C = ray G B     [rGCrBG] by fol - B1' IntervalRay;\n      angle A G C <_ang angle A C B     [] by fol ACGncol - ExteriorAngle;\n      angle B G A <_ang angle B C A     [] by fol - rGCrBG Angle_DEF AngleSymmetry AngleSymmetry;\n      fol ABGncol BCAncol ANGLE - AngleSymmetry BGAeqBCA AngleTrichotomy;\n    end;\n    suppose G IN Open (C, B);\n      ray C G = ray C B  /\\   angle A C G <_ang angle A G B     [] by fol - IntervalRay ACGncol ExteriorAngle;\n      angle A C B <_ang angle B G A     [] by fol - Angle_DEF AngleSymmetry;\n      angle B C A <_ang angle B C A     [] by fol - BCAncol ANGLE BGAeqBCA AngleTrichotomy2 AngleSymmetry;\n      fol - BCArefl AngleTrichotomy1;\n    end;\n ";
|miz});;

let ParallelSymmetry = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:2973:4:ParallelSymmetry:0" {miz|!(l:point->bool) (k:point->bool).
    (l:point->bool) parallel (k:point->bool)
    ==> (k:point->bool) parallel (l:point->bool) [1] by StepToTactic " fol PARALLEL INTER_COMM";
|miz});;

let AlternateInteriorAngles = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:2977:4:AlternateInteriorAngles:0" {miz|!(A:point) (B:point) (C:point) (E:point) (l:point->bool) (m:point->bool) 
    (t:point->bool).
    (Line:(point->bool)->bool) (l:point->bool) /\
    (A:point) IN (l:point->bool) /\
    (E:point) IN (l:point->bool)
    ==> (Line:(point->bool)->bool) (m:point->bool) /\
        (B:point) IN (m:point->bool) /\
        (C:point) IN (m:point->bool)
    ==> (Line:(point->bool)->bool) (t:point->bool) /\
        (A:point) IN (t:point->bool) /\
        (B:point) IN (t:point->bool)
    ==> ~((A:point) = (E:point)) /\
        ~((B:point) = (C:point)) /\
        ~((A:point) = (B:point)) /\
        (E:point) NOTIN (t:point->bool) /\
        (C:point) NOTIN (t:point->bool)
    ==> ~((C:point),(E:point) same_side (t:point->bool))
    ==> (angle:point->point->point->point->bool) (E:point) (A:point)
        (B:point) ===
        (angle:point->point->point->point->bool) (C:point) (B:point)
        (A:point)
    ==> (l:point->bool) parallel (m:point->bool) [1] by StringToTactic "\n    intro_TAC !A B C E l m t, l_line, m_line, t_line, Distinct, Cnsim_tE, AltIntAngCong;\n    ~Collinear E A B /\\  ~Collinear C B A     [EABncol] by fol t_line Distinct NonCollinearRaa CollinearSymmetry;\n    B NOTIN l /\\  A NOTIN m     [notAmBl] by fol l_line m_line Collinear_DEF - NOTIN;\n    assume ~(l parallel m)     [Con] by fol;\n    ~(l INTER m = {})     [] by fol - l_line m_line PARALLEL;\n    consider G such that\n    G IN l /\\  G IN m     [Glm] by fol - MEMBER_NOT_EMPTY IN_INTER;\n    ~(G = A) /\\  ~(G = B) /\\  Collinear B G C /\\  Collinear B C G /\\  Collinear A E G /\\  Collinear A G E     [GnotAB] by fol - notAmBl NOTIN m_line l_line Collinear_DEF;\n    ~Collinear A G B /\\  ~Collinear B G A /\\  G NOTIN t      [AGBncol]  by fol EABncol CollinearSymmetry - NoncollinearityExtendsToLine t_line Collinear_DEF NOTIN;\n    ~(E,C same_side t)     [Ensim_tC] by fol t_line - Distinct Cnsim_tE SameSideSymmetric;\n    E IN l DIFF {A}  /\\   G IN l DIFF {A}     [] by fol l_line Glm Distinct GnotAB IN_DIFF IN_SING;\n    ~(G,E same_side t)     []\n    proof\n      assume G,E same_side t     [Gsim_tE] by fol;\n      A NOTIN Open (G, E)     [notGAE] by fol t_line - SameSide_DEF NOTIN;\n      G IN ray A E DIFF {A}     [] by fol Distinct GnotAB notGAE IN_Ray GnotAB IN_DIFF IN_SING;\n      ray A G = ray A E     [rAGrAE] by fol Distinct - RayWellDefined;\n      ~(C,G same_side t)     [Cnsim_tG] by fol t_line AGBncol Distinct Gsim_tE Cnsim_tE SameSideTransitive;\n      C NOTIN ray B G     [notCrBG] by fol - IN_Ray Distinct t_line AGBncol RaySameSide Cnsim_tG IN_DIFF IN_SING NOTIN;\n      B IN Open (C, G)     [] by fol - GnotAB NOTIN IN_Ray;\n      angle G A B <_ang angle C B A     [] by fol AGBncol notCrBG - B1' EuclidPropositionI_16;\n      angle E A B <_ang angle C B A     [] by fol - rAGrAE Angle_DEF;\n      fol EABncol ANGLE AltIntAngCong - AngleTrichotomy1;\n    qed;\n    G,C same_side t     [Gsim_tC] by fol t_line AGBncol Distinct - Cnsim_tE AtMost2Sides;\n    B NOTIN Open (G, C)     [notGBC] by fol t_line - SameSide_DEF NOTIN;\n    G IN ray B C DIFF {B}     [] by fol Distinct GnotAB notGBC IN_Ray GnotAB IN_DIFF IN_SING;\n    ray B G = ray B C     [rBGrBC] by fol Distinct - RayWellDefined;\n    angle C B A === angle E A B     [flipAltIntAngCong] by fol EABncol ANGLE AltIntAngCong C5Symmetric;\n    ~(E,G same_side t)     [Ensim_tG] by fol t_line AGBncol Distinct Gsim_tC Ensim_tC SameSideTransitive;\n    E NOTIN ray A G     [notErAG] by fol - IN_Ray Distinct t_line AGBncol RaySameSide Ensim_tG IN_DIFF IN_SING NOTIN;\n    A IN Open (E, G)     [] by fol - GnotAB NOTIN IN_Ray;\n    angle G B A <_ang angle E A B     [] by fol AGBncol notErAG - B1' EuclidPropositionI_16;\n    angle C B A <_ang angle E A B     [] by fol - rBGrBC Angle_DEF;\n    fol EABncol ANGLE flipAltIntAngCong - AngleTrichotomy1;\n ";
|miz});;

let EuclidPropositionI_28 = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:3023:4:EuclidPropositionI_28:0" {miz|!A B C D E F G H l m t.
    Line l /\ A IN l /\ B IN l /\ G IN l
    ==> Line m /\ C IN m /\ D IN m /\ H IN m
    ==> Line t /\ G IN t /\ H IN t
    ==> G NOTIN m /\ H NOTIN l
    ==> G IN Open (A,B) /\ H IN Open (C,D)
    ==> G IN Open (E,H) /\ H IN Open (F,G)
    ==> ~(D,A same_side t)
    ==> angle E G B === angle G H D \/ angle B G H suppl angle G H D
    ==> l parallel m [1] by StringToTactic "\n    intro_TAC !A B C D E F G H l m t, l_line, m_line, t_line, notGmHl, H1, H2, H3, H4;\n    ~(A = G) /\\  ~(G = B) /\\  ~(H = D) /\\  ~(E = G) /\\  ~(G = H) /\\  Collinear A G B /\\  Collinear E G H     [Distinct] by fol H1 H2 B1';\n    ~Collinear H G A /\\  ~Collinear G H D /\\  A NOTIN t /\\  D NOTIN t     [HGAncol] by fol Distinct l_line m_line notGmHl NonCollinearRaa CollinearSymmetry Collinear_DEF t_line NOTIN;\n    ~Collinear B G H /\\  ~Collinear A G E /\\  ~Collinear E G B     [BGHncol] by fol - Distinct CollinearSymmetry NoncollinearityExtendsToLine;\n    angle A G H === angle D H G     []\n    proof\n      case_split EGBeqGHD | BGHeqGHD     by fol H4;\n      suppose angle E G B === angle G H D;\n        angle E G B === angle H G A  /\\ \n        Angle (angle E G B)  /\\   Angle (angle H G A)  /\\   Angle (angle G H D)      [boo] by fol BGHncol H1 H2 VerticalAnglesCong HGAncol ANGLE;\n        angle H G A === angle E G B     [] by fol - C5Symmetric;\n        angle H G A === angle G H D     [] by fol boo - EGBeqGHD C5Transitive;\n        fol - AngleSymmetry;\n      end;\n      suppose angle B G H suppl angle G H D;\n        angle B G H suppl angle H G A     [] by fol BGHncol H1 B1' SupplementaryAngles_DEF;\n        fol - BGHeqGHD AngleSymmetry SupplementUnique AngleSymmetry;\n      end;\n    qed;\n    fol l_line m_line t_line Distinct HGAncol H3 -  AlternateInteriorAngles;\n ";
|miz});;

let OppositeSidesCongImpliesParallelogram = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:3058:4:OppositeSidesCongImpliesParallelogram:0" {miz|!(A:point) (B:point) (C:point) (D:point).
    (Quadrilateral:point->point->point->point->bool) (A:point)
    (B:point)
    (C:point)
    (D:point)
    ==> (seg:point->point->point->bool) (A:point) (B:point) ===
        (seg:point->point->point->bool) (C:point) (D:point) /\
        (seg:point->point->point->bool) (B:point) (C:point) ===
        (seg:point->point->point->bool) (D:point) (A:point)
    ==> (Parallelogram:point->point->point->point->bool) (A:point)
        (B:point)
        (C:point)
        (D:point) [1] by StringToTactic "\n    intro_TAC !A B C D, H1, H2;\n    ~(A = B) /\\  ~(A = C) /\\  ~(A = D) /\\  ~(B = C) /\\  ~(B = D) /\\  ~(C = D) /\\ \n    ~Collinear A B C /\\  ~Collinear B C D /\\  ~Collinear C D A /\\  ~Collinear D A B     [TetraABCD] by fol H1 Quadrilateral_DEF Tetralateral_DEF;\n    consider a c such that\n    Line a /\\  A IN a /\\  B IN a   /\\ \n    Line c /\\  C IN c /\\  D IN c     [ac_line] by fol TetraABCD I1;\n    consider b d such that\n    Line b /\\  B IN b /\\  C IN b   /\\ \n    Line d /\\  D IN d /\\  A IN d     [bd_line] by fol TetraABCD I1;\n    consider l such that\n    Line l /\\  A IN l /\\  C IN l     [l_line] by fol TetraABCD I1;\n    consider m such that\n    Line m /\\  B IN m /\\  D IN m     [m_line] by fol TetraABCD I1;\n    B NOTIN l /\\  D NOTIN l /\\  A NOTIN m  /\\  C NOTIN m     [notBDlACm] by fol l_line m_line TetraABCD Collinear_DEF NOTIN;\n    seg A C === seg C A  /\\   seg B D === seg D B     [seg_refl] by fol TetraABCD SEGMENT C2Reflexive SegmentSymmetry;\n    A,B,C cong C,D,A     [] by fol TetraABCD H2 - SSS;\n    angle B C A === angle D A C  /\\   angle C A B === angle A C D     [BCAeqDAC] by fol - TriangleCong_DEF;\n    seg C D === seg A B     [CDeqAB] by fol TetraABCD SEGMENT H2 C2Symmetric;\n    B,C,D cong D,A,B     [] by fol TetraABCD H2 - seg_refl SSS;\n    angle C D B === angle A B D  /\\   angle D B C === angle B D A  /\\   angle C B D === angle A D B     [CDBeqABD] by fol - TriangleCong_DEF AngleSymmetry;\n    ~(B,D same_side l)  \\/  ~(A,C same_side m)     [] by fol H1 l_line m_line FiveChoicesQuadrilateral;\n    case_split Case1 | Ansim_mC     by fol -;\n    suppose ~(B,D same_side l);\n      ~(D,B same_side l)     [] by fol l_line notBDlACm - SameSideSymmetric;\n      a parallel c  /\\   b parallel d     [] by fol ac_line l_line TetraABCD notBDlACm - BCAeqDAC AngleSymmetry AlternateInteriorAngles bd_line BCAeqDAC;\n      fol H1 ac_line bd_line - Parallelogram_DEF;\n    end;\n    suppose ~(A,C same_side m);\n      b parallel d     [bparalleld] by fol bd_line m_line TetraABCD notBDlACm - CDBeqABD  AlternateInteriorAngles;\n      c parallel a     [] by fol ac_line m_line TetraABCD notBDlACm Ansim_mC CDBeqABD AlternateInteriorAngles;\n      fol H1 ac_line bd_line bparalleld - ParallelSymmetry Parallelogram_DEF;\n    end;\n ";
|miz});;

let OppositeAnglesCongImpliesParallelogramHelp = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:3099:4:OppositeAnglesCongImpliesParallelogramHelp:0" {miz|!(A:point) (B:point) (C:point) (D:point) (a:point->bool) (c:point->bool).
    (Quadrilateral:point->point->point->point->bool) (A:point)
    (B:point)
    (C:point)
    (D:point)
    ==> (angle:point->point->point->point->bool) (A:point) (B:point)
        (C:point) ===
        (angle:point->point->point->point->bool) (C:point) (D:point)
        (A:point) /\
        (angle:point->point->point->point->bool) (D:point) (A:point)
        (B:point) ===
        (angle:point->point->point->point->bool) (B:point) (C:point)
        (D:point)
    ==> (Line:(point->bool)->bool) (a:point->bool) /\
        (A:point) IN (a:point->bool) /\
        (B:point) IN (a:point->bool)
    ==> (Line:(point->bool)->bool) (c:point->bool) /\
        (C:point) IN (c:point->bool) /\
        (D:point) IN (c:point->bool)
    ==> (a:point->bool) parallel (c:point->bool) [1] by StringToTactic "\n    intro_TAC !A B C D a c, H1, H2, a_line, c_line;\n    ~(A = B) /\\  ~(A = C) /\\  ~(A = D) /\\  ~(B = C) /\\  ~(B = D) /\\  ~(C = D) /\\ \n    ~Collinear A B C /\\  ~Collinear B C D /\\  ~Collinear C D A /\\  ~Collinear D A B     [TetraABCD] by fol H1 Quadrilateral_DEF Tetralateral_DEF;\n    angle C D A === angle A B C  /\\   angle B C D === angle D A B     [H2'] by fol TetraABCD ANGLE H2 C5Symmetric;\n    consider l m such that\n    Line l /\\  A IN l /\\  C IN l  /\\ \n    Line m /\\  B IN m /\\  D IN m     [lm_line] by fol TetraABCD I1;\n    consider b d such that\n    Line b /\\  B IN b /\\  C IN b   /\\   Line d /\\  D IN d /\\  A IN d     [bd_line] by fol TetraABCD I1;\n    A NOTIN c /\\  B NOTIN c /\\  A NOTIN b /\\  D NOTIN b /\\  B NOTIN d /\\  C NOTIN d     [point_off_line] by fol c_line bd_line Collinear_DEF TetraABCD NOTIN;\n    ~(A IN int_triangle B C D  \\/  B IN int_triangle C D A  \\/\n    C IN int_triangle D A B  \\/  D IN int_triangle A B C)     []\n    proof\n      assume A IN int_triangle B C D  \\/  B IN int_triangle C D A  \\/\n      C IN int_triangle D A B  \\/  D IN int_triangle A B C     [Con] by fol;\n      angle B C D <_ang angle D A B  \\/  angle C D A <_ang angle A B C  \\/\n      angle D A B <_ang angle B C D  \\/  angle A B C <_ang angle C D A     [] by fol TetraABCD - EuclidPropositionI_21;\n      fol - H2' H2 AngleTrichotomy1;\n    qed;\n    ConvexQuadrilateral A B C D     [] by fol H1 lm_line - FiveChoicesQuadrilateral;\n    A IN int_angle B C D  /\\   B IN int_angle C D A  /\\ \n    C IN int_angle D A B  /\\   D IN int_angle A B C     [AintBCD] by fol - ConvexQuad_DEF;\n    B,A same_side c  /\\   B,C same_side d     [Bsim_cA] by fol c_line bd_line - InteriorUse;\n    A,D same_side b     [Asim_bD] by fol bd_line c_line AintBCD InteriorUse;\n    assume ~(a parallel c)     [Con] by fol;\n    consider G such that\n    G IN a /\\  G IN c     [Gac] by fol - a_line c_line PARALLEL MEMBER_NOT_EMPTY IN_INTER;\n    Collinear A B G /\\  Collinear D G C /\\  Collinear C G D     [ABGcol] by fol a_line - Collinear_DEF c_line;\n    ~(G = A) /\\  ~(G = B) /\\  ~(G = C) /\\  ~(G = D)     [GnotABCD] by fol Gac ABGcol TetraABCD CollinearSymmetry Collinear_DEF;\n    ~Collinear B G C /\\  ~Collinear A D G     [BGCncol] by fol c_line Gac GnotABCD point_off_line NonCollinearRaa CollinearSymmetry;\n    ~Collinear B C G /\\  ~Collinear G B C /\\  ~Collinear G A D /\\  ~Collinear A G D     [BCGncol] by fol - CollinearSymmetry;\n    G NOTIN b /\\  G NOTIN d     [notGb] by fol bd_line Collinear_DEF BGCncol NOTIN;\n    G NOTIN Open (B, A)     [notBGA] by fol Bsim_cA Gac SameSide_DEF NOTIN;\n    B NOTIN Open (A, G)     [notABG]\n    proof\n      assume ~(B NOTIN Open (A, G))     [Con] by fol;\n      B IN Open (A, G)     [ABG] by fol - NOTIN;\n      ray A B = ray A G     [rABrAG] by fol - IntervalRay;\n      ~(A,G same_side b)     [] by fol bd_line ABG SameSide_DEF;\n      ~(D,G same_side b)     [] by fol bd_line point_off_line notGb Asim_bD - SameSideTransitive;\n      D NOTIN ray C G     [] by fol bd_line notGb - RaySameSide TetraABCD IN_DIFF IN_SING NOTIN;\n      C IN Open (D, G)     [DCG] by fol GnotABCD ABGcol - IN_Ray NOTIN;\n      consider M such that\n      D IN Open (C, M)     [CDM] by fol TetraABCD B2';\n      D IN Open (G, M)     [GDM] by fol - B1' DCG TransitivityBetweennessHelp;\n      angle C D A suppl angle A D M  /\\   angle A B C suppl angle C B G     [] by fol TetraABCD CDM ABG SupplementaryAngles_DEF;\n      angle M D A === angle G B C     [MDAeqGBC] by fol - H2' SupplementsCongAnglesCong AngleSymmetry;\n      angle G A D <_ang angle M D A  /\\   angle G B C <_ang angle D C B     [] by fol BCGncol BGCncol GDM DCG B1' EuclidPropositionI_16;\n      angle G A D <_ang angle D C B     [] by fol  - BCGncol ANGLE MDAeqGBC AngleTrichotomy2 AngleOrderTransitivity;\n      angle D A B <_ang angle B C D     [] by fol - rABrAG Angle_DEF AngleSymmetry;\n      fol - H2 AngleTrichotomy1;\n    qed;\n    A NOTIN Open (G, B)     []\n    proof\n      assume ~(A NOTIN Open (G, B))     [Con] by fol;\n      A IN Open (B, G)     [BAG] by fol - B1' NOTIN;\n      ray B A = ray B G     [rBArBG] by fol - IntervalRay;\n      ~(B,G same_side d)     [] by fol bd_line BAG SameSide_DEF;\n      ~(C,G same_side d)     [] by fol bd_line point_off_line notGb Bsim_cA -  SameSideTransitive;\n      C NOTIN ray D G     [] by fol bd_line notGb - RaySameSide TetraABCD IN_DIFF IN_SING NOTIN;\n      D IN Open (C, G)     [CDG] by fol GnotABCD ABGcol - IN_Ray NOTIN;\n      consider M such that\n      C IN Open (D, M)     [DCM] by fol B2' TetraABCD;\n      C IN Open (G, M)     [GCM] by fol - B1' CDG TransitivityBetweennessHelp;\n      angle B C D suppl angle M C B  /\\   angle D A B suppl angle G A D     [] by fol TetraABCD CollinearSymmetry DCM BAG SupplementaryAngles_DEF AngleSymmetry;\n      angle M C B === angle G A D     [GADeqMCB] by fol - H2' SupplementsCongAnglesCong;\n      angle G B C <_ang angle M C B  /\\   angle G A D <_ang angle C D A     [] by fol BGCncol GCM BCGncol CDG B1' EuclidPropositionI_16;\n      angle G B C <_ang angle C D A     [] by fol - BCGncol ANGLE GADeqMCB AngleTrichotomy2 AngleOrderTransitivity;\n      angle A B C <_ang angle C D A     [] by fol - rBArBG Angle_DEF;\n      fol - H2 AngleTrichotomy1;\n    qed;\n    fol TetraABCD GnotABCD ABGcol notABG notBGA - B3' NOTIN;\n ";
|miz});;

let OppositeAnglesCongImpliesParallelogram = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:3181:4:OppositeAnglesCongImpliesParallelogram:0" {miz|!(A:point) (B:point) (C:point) (D:point).
    (Quadrilateral:point->point->point->point->bool) (A:point)
    (B:point)
    (C:point)
    (D:point)
    ==> (angle:point->point->point->point->bool) (A:point) (B:point)
        (C:point) ===
        (angle:point->point->point->point->bool) (C:point) (D:point)
        (A:point) /\
        (angle:point->point->point->point->bool) (D:point) (A:point)
        (B:point) ===
        (angle:point->point->point->point->bool) (B:point) (C:point)
        (D:point)
    ==> (Parallelogram:point->point->point->point->bool) (A:point)
        (B:point)
        (C:point)
        (D:point) [1] by StringToTactic "\n    intro_TAC !A B C D, H1, H2;\n    Quadrilateral B C D A     [QuadBCDA] by fol H1 QuadrilateralSymmetry;\n    ~(A = B) /\\  ~(B = C) /\\  ~(C = D) /\\  ~(D = A) /\\  ~Collinear B C D /\\  ~Collinear D A B     [TetraABCD] by fol H1 Quadrilateral_DEF Tetralateral_DEF;\n    angle B C D === angle D A B     [H2'] by fol TetraABCD ANGLE H2 C5Symmetric;\n    consider a such that\n    Line a /\\  A IN a /\\  B IN a     [a_line] by fol TetraABCD I1;\n    consider b such that\n    Line b /\\  B IN b /\\  C IN b     [b_line] by fol TetraABCD I1;\n    consider c such that\n    Line c  /\\  C IN c /\\  D IN c     [c_line] by fol TetraABCD I1;\n    consider d such that\n    Line d /\\  D IN d /\\  A IN d     [d_line] by fol TetraABCD I1;\n    fol H1 QuadBCDA H2 H2' a_line b_line c_line d_line OppositeAnglesCongImpliesParallelogramHelp Parallelogram_DEF;\n ";
|miz});;

let P = NewAxiom
  `;∀P l. Line l ∧ P ∉ l  ⇒ ∃! m. Line m ∧ P ∈ m ∧ m ∥ l`;;

NewConstant("μ",`:(point->bool)->real`);;

let AMa = NewAxiom
 `;∀α. Angle α  ⇒  &0 < μ α ∧ μ α < &180`;;

let AMb = NewAxiom
 `;∀α. Right α  ⇒  μ α  = &90`;;

let AMc = NewAxiom
 `;∀α β. Angle α ∧ Angle β ∧ α ≡ β  ⇒  μ α = μ β`;;

let AMd = NewAxiom
 `;∀A O B P. P ∈ int_angle A O B  ⇒  μ (∡ A O B) = μ (∡ A O P) + μ (∡ P O B)`;;

let ConverseAlternateInteriorAngles = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:3220:4:ConverseAlternateInteriorAngles:0" {miz|parameter t be point->bool;
!(A:point) (B:point) (C:point) (E:point) (l:point->bool) (m:point->bool).
    (Line:(point->bool)->bool) (l:point->bool) /\
    (A:point) IN (l:point->bool) /\
    (E:point) IN (l:point->bool)
    ==> (Line:(point->bool)->bool) (m:point->bool) /\
        (B:point) IN (m:point->bool) /\
        (C:point) IN (m:point->bool)
    ==> (Line:(point->bool)->bool) (t:point->bool) /\
        (A:point) IN (t:point->bool) /\
        (B:point) IN (t:point->bool)
    ==> ~((A:point) = (E:point)) /\
        ~((B:point) = (C:point)) /\
        ~((A:point) = (B:point)) /\
        (E:point) NOTIN (t:point->bool) /\
        (C:point) NOTIN (t:point->bool)
    ==> ~((C:point),(E:point) same_side (t:point->bool))
    ==> (l:point->bool) parallel (m:point->bool)
    ==> (angle:point->point->point->point->bool) (E:point) (A:point)
        (B:point) ===
        (angle:point->point->point->point->bool) (C:point) (B:point)
        (A:point) [1] by StringToTactic "\n    intro_TAC !A B C E l m, l_line, m_line, t_line, Distinct, Cnsim_tE, para_lm;\n    ~Collinear C B A     [] by fol Distinct t_line NonCollinearRaa CollinearSymmetry;\n    A NOTIN m /\\  Angle (angle C B A)     [notAm] by fol m_line - Collinear_DEF NOTIN ANGLE;\n    consider D such that\n    ~(A = D) /\\  D NOTIN t /\\  ~(C,D same_side t) /\\  seg A D === seg A E  /\\   angle B A D === angle C B A     [Dexists] by simplify C4OppositeSide -  Distinct t_line;\n    consider k such that\n    Line k /\\  A IN k /\\  D IN k     [k_line] by fol Distinct I1;\n    k parallel m     [] by fol - m_line t_line Dexists Distinct AngleSymmetry AlternateInteriorAngles;\n    k = l     [] by fol m_line notAm l_line k_line - para_lm P;\n    D,E same_side t  /\\   A NOTIN Open (D, E)  /\\   Collinear A E D     [] by fol t_line Distinct Dexists Cnsim_tE AtMost2Sides SameSide_DEF NOTIN - k_line l_line Collinear_DEF;\n    ray A D = ray A E     [] by fol Distinct - IN_Ray Dexists RayWellDefined IN_DIFF IN_SING;\n    fol - Dexists AngleSymmetry Angle_DEF;\n ";
|miz});;

let HilbertTriangleSum = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:3243:4:HilbertTriangleSum:0" {miz|!A B C.
    ~Collinear A B C
    ==> (?E F.
             B IN Open (E,F) /\
             C IN int_angle A B F /\
             angle E B A === angle C A B /\
             angle C B F === angle B C A) [1] by StringToTactic "\n    intro_TAC !A B C, ABCncol;\n    ~(A = B) /\\  ~(A = C) /\\  ~(B = C) /\\  ~Collinear C A B     [Distinct] by fol ABCncol NonCollinearImpliesDistinct CollinearSymmetry;\n    consider l such that\n    Line l /\\  A IN l /\\  C IN l     [l_line] by fol Distinct I1;\n    consider x such that\n    Line x /\\  A IN x /\\  B IN x     [x_line] by fol Distinct I1;\n    consider y such that\n    Line y /\\  B IN y /\\  C IN y     [y_line] by fol Distinct I1;\n    C NOTIN x     [notCx] by fol x_line ABCncol Collinear_DEF NOTIN;\n    Angle (angle C A B)     [] by fol ABCncol CollinearSymmetry ANGLE;\n    consider E such that\n    ~(B = E) /\\  E NOTIN x /\\  ~(C,E same_side x) /\\  seg B E === seg A B /\\  angle A B E === angle C A B     [Eexists] by simplify C4OppositeSide - Distinct x_line notCx;\n    consider m such that\n    Line m /\\  B IN m /\\  E IN m     [m_line] by fol - I1;\n    angle E B A === angle C A B     [EBAeqCAB] by fol Eexists AngleSymmetry;\n    m parallel l     [para_lm] by fol m_line l_line x_line Eexists Distinct notCx - AlternateInteriorAngles;\n    m INTER l = {}     [ml0] by fol - PARALLEL;\n    C NOTIN m /\\  A NOTIN m     [notACm] by fol - l_line INTER_COMM DisjointOneNotOther;\n    consider F such that\n    B IN Open (E, F)     [EBF] by fol Eexists B2';\n    ~(B = F) /\\  F IN m     [EBF'] by fol - B1' m_line BetweenLinear;\n    ~Collinear A B F /\\  F NOTIN x      [ABFncol] by fol EBF' m_line notACm NonCollinearRaa CollinearSymmetry Collinear_DEF x_line NOTIN;\n    ~(E,F same_side x) /\\  ~(E,F same_side y)     [Ensim_yF] by fol EBF x_line y_line SameSide_DEF;\n    C,F same_side x     [Csim_xF] by fol x_line notCx Eexists ABFncol Eexists - AtMost2Sides;\n    C,A same_side m     [] by fol m_line l_line ml0 DisjointLinesImplySameSide;\n    C IN int_angle A B F     [CintABF] by fol ABFncol x_line m_line EBF' notCx notACm Csim_xF - IN_InteriorAngle;\n    A IN int_angle C B E     [] by fol EBF B1' - InteriorAngleSymmetry InteriorReflectionInterior;\n    A NOTIN y  /\\   A,E same_side y     [Asim_yE] by fol y_line m_line - InteriorUse;\n    E NOTIN y /\\  F NOTIN y     [notEFy] by fol y_line m_line EBF' Eexists EBF' I1 Collinear_DEF notACm NOTIN;\n    E,A same_side y     [] by fol y_line - Asim_yE SameSideSymmetric;\n    ~(A,F same_side y)     [Ansim_yF] by fol y_line notEFy Asim_yE - Ensim_yF SameSideTransitive;\n    angle F B C === angle A C B     [] by fol m_line EBF' l_line y_line EBF' Distinct notEFy Asim_yE Ansim_yF para_lm ConverseAlternateInteriorAngles;\n    fol EBF CintABF EBAeqCAB - AngleSymmetry;\n ";
|miz});;

let EuclidPropositionI_13 = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:3285:4:EuclidPropositionI_13:0" {miz|!(A:point) (O:point) (B:point) (A':point).
    ~(Collinear:point->point->point->bool) (A:point) (O:point)
     (B:point) /\
    (O:point) IN (Open:point#point->point->bool) ((A:point),(A':point))
    ==> (real_add:real->real->real)
        ((mu:(point->bool)->real)
        ((angle:point->point->point->point->bool) (A:point) (O:point)
        (B:point)))
        ((mu:(point->bool)->real)
        ((angle:point->point->point->point->bool) (B:point) (O:point)
        (A':point))) =
        (real_of_num:num->real)180 [1] by StringToTactic "\n    intro_TAC !A O B A', H1 H2;\n    case_split RightAOB | notRightAOB     by fol -;\n    suppose Right (angle A O B);\n      Right (angle B O A')  /\\   mu (angle A O B) = &90  /\\   mu (angle B O A') = &90     [] by fol H1 H2 - RightImpliesSupplRight AMb;\n      real_arithmetic -;\n    end;\n    suppose ~Right (angle A O B);\n      ~(A = O) /\\  ~(O = B)     [Distinct] by fol H1 NonCollinearImpliesDistinct;\n      consider l such that\n      Line l /\\  O IN l /\\  A IN l /\\  A' IN l     [l_line] by fol - I1 H2 BetweenLinear;\n      B NOTIN l     [notBl] by fol - Distinct I1 Collinear_DEF H1 NOTIN;\n      consider F such that\n      Right (angle O A F)  /\\   Angle (angle O A F)     [RightOAF] by fol Distinct EuclidPropositionI_11 RightImpliesAngle;\n      ?! r. Ray r /\\  ?E. ~(O = E) /\\  r = ray O E /\\  E NOTIN l /\\  E,B same_side l /\\  angle A O E === angle O A F     [] by simplify C4 - Distinct l_line notBl;\n      consider E such that\n      ~(O = E)  /\\   E NOTIN l  /\\   E,B same_side l  /\\   angle A O E === angle O A F     [Eexists] by fol -;\n      ~Collinear A O E     [AOEncol] by fol Distinct l_line - NonCollinearRaa CollinearSymmetry;\n      Right (angle A O E)     [RightAOE] by fol - ANGLE RightOAF Eexists CongRightImpliesRight;\n      Right (angle E O A')  /\\   mu (angle A O E) = &90  /\\   mu (angle E O A') = &90     [RightEOA'] by fol AOEncol H2 -  RightImpliesSupplRight AMb;\n      ~(angle A O B === angle A O E)     [] by fol notRightAOB H1 ANGLE RightAOE CongRightImpliesRight;\n      ~(angle A O B = angle A O E)     [] by fol H1 AOEncol ANGLE - C5Reflexive;\n      ~(ray O B = ray O E)     [] by fol - Angle_DEF;\n      B NOTIN ray O E  /\\   O NOTIN Open (B, E)     [] by fol Distinct - Eexists RayWellDefined IN_DIFF IN_SING NOTIN l_line B1' SameSide_DEF;\n      ~Collinear O E B     [] by fol - Eexists IN_Ray NOTIN;\n      E IN int_angle A O B  \\/  B IN int_angle A O E     [] by fol Distinct l_line Eexists notBl AngleOrdering - CollinearSymmetry InteriorAngleSymmetry;\n      case_split EintAOB | BintAOE     by fol -;\n      suppose E IN int_angle A O B;\n        B IN int_angle E O A'     [] by fol H2 - InteriorReflectionInterior;\n        mu (angle A O B) = mu (angle A O E) + mu (angle E O B)  /\\ \n        mu (angle E O A') = mu (angle E O B) + mu (angle B O A')     [] by fol EintAOB - AMd;\n        real_arithmetic - RightEOA';\n      end;\n      suppose B IN int_angle A O E;\n        E IN int_angle B O A'     [] by fol H2 - InteriorReflectionInterior;\n        mu (angle A O E) = mu (angle A O B) + mu (angle B O E)  /\\ \n        mu (angle B O A') = mu (angle B O E) + mu (angle E O A')     [] by fol BintAOE - AMd;\n        real_arithmetic - RightEOA';\n      end;\n    end;\n ";
|miz});;

let TriangleSum = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:3332:4:TriangleSum:0" {miz|!(A:point) (B:point) (C:point).
    ~(Collinear:point->point->point->bool) (A:point) (B:point)
     (C:point)
    ==> (real_add:real->real->real)
        ((mu:(point->bool)->real)
        ((angle:point->point->point->point->bool) (A:point) (B:point)
        (C:point)))
        ((real_add:real->real->real)
         ((mu:(point->bool)->real)
         ((angle:point->point->point->point->bool) (B:point) (C:point)
         (A:point)))
        ((mu:(point->bool)->real)
        ((angle:point->point->point->point->bool) (C:point) (A:point)
        (B:point)))) =
        (real_of_num:num->real)180 [1] by StringToTactic "\n    intro_TAC !A B C, ABCncol;\n    ~Collinear C A B  /\\   ~Collinear B C A     [CABncol] by fol ABCncol CollinearSymmetry;\n    consider E F such that\n    B IN Open (E, F)  /\\   C IN int_angle A B F  /\\   angle E B A === angle C A B  /\\   angle C B F === angle B C A     [EBF] by fol ABCncol HilbertTriangleSum;\n    ~Collinear C B F  /\\   ~Collinear A B F  /\\   Collinear E B F  /\\   ~(B = E)     [CBFncol] by fol - InteriorAngleSymmetry InteriorEZHelp IN_InteriorAngle B1' CollinearSymmetry;\n    ~Collinear E B A     [EBAncol] by fol CollinearSymmetry - NoncollinearityExtendsToLine;\n    mu (angle A B F) = mu (angle A B C) + mu (angle C B F)     [muCintABF] by fol EBF AMd;\n    mu (angle E B A) + mu (angle A B F) = &180     [suppl180] by fol EBAncol EBF EuclidPropositionI_13;\n    mu (angle C A B) = mu (angle E B A)  /\\   mu (angle B C A) = mu (angle C B F)     [] by fol CABncol EBAncol CBFncol ANGLE EBF AMc;\n    real_arithmetic suppl180 muCintABF -;\n ";
|miz});;

let CircleConvex2_THM = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/HilbertAxiom_read.ml:3350:4:CircleConvex2_THM:0" {miz|!(O:point) (A:point) (B:point) (C:point).
    ~(Collinear:point->point->point->bool) (A:point) (O:point)
     (B:point)
    ==> (B:point) IN
        (Open:point#point->point->bool) ((A:point),(C:point))
    ==> (seg:point->point->point->bool) (O:point) (A:point) <__
        (seg:point->point->point->bool) (O:point) (B:point) \/
        (seg:point->point->point->bool) (O:point) (A:point) ===
        (seg:point->point->point->bool) (O:point) (B:point)
    ==> (seg:point->point->point->bool) (O:point) (B:point) <__
        (seg:point->point->point->bool) (O:point) (C:point) [1] by StringToTactic "\n    intro_TAC !O A B C, H1, H2, H3;\n    ~Collinear O B A /\\  ~Collinear B O A /\\  ~Collinear O A B /\\  ~(O = A) /\\  ~(O = B)     [H1'] by fol H1 CollinearSymmetry NonCollinearImpliesDistinct;\n    B IN Open (C, A) /\\  ~(C = A) /\\  ~(C = B) /\\  Collinear A B C /\\  Collinear B A C     [H2'] by fol H2 B1' CollinearSymmetry;\n    ~Collinear O B C /\\  ~Collinear O C B     [OBCncol] by fol H1' - NoncollinearityExtendsToLine CollinearSymmetry;\n    ~Collinear O A C     [OABncol] by fol H1' H2' NoncollinearityExtendsToLine;\n    angle O C B <_ang angle O B A     [OCBlessOBA] by fol OBCncol H2' ExteriorAngle;\n    angle O A B <_ang angle O B C     [OABlessOBC] by fol H1' H2 ExteriorAngle;\n    angle O B A <_ang angle B A O  \\/  angle O B A === angle B A O     []\n    proof\n      assume seg O A === seg O B [Cong]     by fol H3 H1' EuclidPropositionI_18;\n      seg O B === seg O A     [] by fol H1' SEGMENT - C2Symmetric;\n      fol H1' - IsoscelesCongBaseAngles AngleSymmetry;\n    qed;\n    angle O B A <_ang angle O A B  \\/  angle O B A === angle O A B     [OBAlessOAB] by fol - AngleSymmetry;\n    angle O C B <_ang angle O B C     [] by fol OCBlessOBA - OABlessOBC OBCncol H1' OABncol OBCncol ANGLE - AngleOrderTransitivity AngleTrichotomy2;\n    fol OBCncol - AngleSymmetry EuclidPropositionI_19;\n ";
|miz});;

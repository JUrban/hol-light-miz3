(* ========================================================================= *)
(* HOL Light Tarski plane geometry axiomatic proofs up to Gupta's theorem.   *)
(* ========================================================================= *)
(*                                                                           *)
(* This is a port of MML Mizar code published with Adam Grabowski and Jesse  *)
(* Alama, which was a readable version of Julien Narboux's Coq pseudo-code   *)
(* http://dpt-info.u-strasbg.fr/~narboux/tarski.html.  We partially prove a  *)
(* theorem in Schwabhäuser's Ishi Press book Metamathematische Methoden in   *)
(* der Geometrie, that Tarski's plane geometry axioms imply Hilbert's.  We   *)
(* get about as far Gupta's amazing proof which implies Hilbert's axiom I1  *)
(* that two points determine a line.                                         *)
(*                                                                           *)
(* Thanks to Freek Wiedijk, who wrote the HOL Light Mizar interface miz3, in *)
(* which this code was originally written, and John Harrison, who came up    *)
(* with the axiomatic framework here, and recommended writing it in miz3.    *)

needs "RichterHilbertAxiomGeometry/readable.ml";;

new_type("TarskiPlane",0);;

NewConstant("≃",`:TarskiPlane#TarskiPlane->TarskiPlane#TarskiPlane->bool`);;
NewConstant("ℬ", `:TarskiPlane->TarskiPlane->TarskiPlane->bool`);;

ParseAsInfix("≃",(12, "right"));;
ParseAsInfix("≊",(12, "right"));;
ParseAsInfix("on_line",(12, "right"));;
ParseAsInfix("equal_line",(12, "right"));;

let cong_DEF = NewDefinition
 `;a,b,c ≊ x,y,z ⇔
   a,b ≃ x,y ∧ a,c ≃ x,z ∧ b,c ≃ y,z`;;

let is_ordered_DEF = NewDefinition
 `;is_ordered (a,b,c,d) ⇔
  ℬ a b c ∧ ℬ a b d ∧ ℬ a c d ∧ ℬ b c d`;;

let Line_DEF = NewDefinition `;
  x on_line a,b ⇔
  ¬(a = b) ∧ (ℬ a b x ∨ ℬ a x b ∨ ℬ x a b)`;;

let  LineEq_DEF = NewDefinition `;
  a,b equal_line x,y ⇔
  ¬(a = b) ∧ ¬(x = y) ∧ ∀ c .  c on_line a,b  ⇔  c on_line x,y`;;

(* ------------------------------------------------------------------------- *)
(* The axioms.                                                               *)
(* ------------------------------------------------------------------------- *)

let A1 = NewAxiom `;
  ∀a b. a,b ≃ b,a`;;

let A2 = NewAxiom `;
  ∀a b p q r s. a,b ≃ p,q ∧ a,b ≃ r,s ⇒ p,q ≃ r,s`;;

let A3 = NewAxiom `;
  ∀a b c. a,b ≃ c,c ⇒ a = b`;;

let A4 = NewAxiom `;
  ∀a q b c. ∃x. ℬ q a x ∧ a,x ≃ b,c`;;

let A5 = NewAxiom `;
  ∀a b c x a' b' c' x'.
        ¬(a = b) ∧ a,b,c ≊ a',b',c' ∧
        ℬ a b x ∧ ℬ a' b' x' ∧ b,x ≃ b',x'
        ⇒ c,x ≃ c',x'`;;

let A6 = NewAxiom `;
  ∀a b. ℬ a b a ⇒ a = b`;;

let A7 = NewAxiom `;
  ∀a b p q z.  ℬ a p z ∧ ℬ b q z
    ⇒ ∃x. ℬ p x b ∧ ℬ q x a`;;

(* A4 is the Segment Construction axiom, A5 is the SAS axiom and A7 is
   the Inner Pasch axiom.  There are 4 more axioms we're not using yet:
   there exist 3 non-collinear points;
   3 points equidistant from 2 distinct points are collinear;
   Euclid's ∥ postulate;
   a first order version of Hilbert's Dedekind Cuts axiom.

   We shall say we apply SAS to a+cbx and a'+c'b'x'.  Normally one
   applies SAS by showing cb = c'b' bx = b'x' (which we assume) and
   ∡ cbx ≊ ∡ c'b'x'.  One might prove the ∡ congruence
   by showing that the triangles abc ∧ a'b'c' were congruent by SSS
   (which we also assume) and then apply the theorem that complements
   of congruent angles are congruent.  Hence Tarski's axiom. *)

let EquivReflexive = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/TarskiAxiomGeometry_read.ml:88:4:EquivReflexive:0" {miz|!(a:TarskiPlane) (b:TarskiPlane).
    (a:TarskiPlane),(b:TarskiPlane) TarskiCong
    (a:TarskiPlane),(b:TarskiPlane) [1] by StepToTactic " fol A1 A2";
|miz});;

let EquivSymmetric = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/TarskiAxiomGeometry_read.ml:92:4:EquivSymmetric:0" {miz|!(a:TarskiPlane) (b:TarskiPlane) (c:TarskiPlane) (d:TarskiPlane).
    (a:TarskiPlane),(b:TarskiPlane) TarskiCong
    (c:TarskiPlane),(d:TarskiPlane)
    ==> (c:TarskiPlane),(d:TarskiPlane) TarskiCong
        (a:TarskiPlane),(b:TarskiPlane) [1] by StepToTactic " fol EquivReflexive A2";
|miz});;

let EquivTransitive = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/TarskiAxiomGeometry_read.ml:96:4:EquivTransitive:0" {miz|!(a:TarskiPlane) (b:TarskiPlane) (p:TarskiPlane) (q:TarskiPlane) (r:TarskiPlane) 
    (s:TarskiPlane).
    (a:TarskiPlane),(b:TarskiPlane) TarskiCong
    (p:TarskiPlane),(q:TarskiPlane) /\
    (p:TarskiPlane),(q:TarskiPlane) TarskiCong
    (r:TarskiPlane),(s:TarskiPlane)
    ==> (a:TarskiPlane),(b:TarskiPlane) TarskiCong
        (r:TarskiPlane),(s:TarskiPlane) [1] by StepToTactic " fol EquivSymmetric A2";
|miz});;

let Baaa_THM = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/TarskiAxiomGeometry_read.ml:100:4:Baaa_THM:0" {miz|!(a:TarskiPlane) (b:TarskiPlane).
    (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
    (a:TarskiPlane)
    (a:TarskiPlane)
    (a:TarskiPlane) /\
    (a:TarskiPlane),(a:TarskiPlane) TarskiCong
    (b:TarskiPlane),(b:TarskiPlane) [1] by StepToTactic " fol A4 A3";
|miz});;

let Bqaa_THM = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/TarskiAxiomGeometry_read.ml:104:4:Bqaa_THM:0" {miz|!(a:TarskiPlane) (q:TarskiPlane).
    (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
    (q:TarskiPlane)
    (a:TarskiPlane)
    (a:TarskiPlane) [1] by StepToTactic " fol A4 A3";
|miz});;

let C1_THM = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/TarskiAxiomGeometry_read.ml:108:4:C1_THM:0" {miz|!(a:TarskiPlane) (b:TarskiPlane) (x:TarskiPlane) (y:TarskiPlane).
    ~((a:TarskiPlane) = (b:TarskiPlane)) /\
    (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
    (a:TarskiPlane)
    (b:TarskiPlane)
    (x:TarskiPlane) /\
    (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
    (a:TarskiPlane)
    (b:TarskiPlane)
    (y:TarskiPlane) /\
    (b:TarskiPlane),(x:TarskiPlane) TarskiCong
    (b:TarskiPlane),(y:TarskiPlane)
    ==> (y:TarskiPlane) = (x:TarskiPlane) [1] by StringToTactic "\n    intro_TAC !a b x y, H1 H2 H3 H4;\n    a,b,y TarskiTriangleCong a,b,y     [] by fol EquivReflexive cong_DEF;\n    y,x TarskiCong y,y     [] by fol - H1 H2 H3 H4 A5;\n    fol - A3;\n   ";
|miz});;

let Bsymmetry_THM = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/TarskiAxiomGeometry_read.ml:120:4:Bsymmetry_THM:0" {miz|!(a:TarskiPlane) (p:TarskiPlane) (z:TarskiPlane).
    (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
    (a:TarskiPlane)
    (p:TarskiPlane)
    (z:TarskiPlane)
    ==> (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
        (z:TarskiPlane)
        (p:TarskiPlane)
        (a:TarskiPlane) [1] by StringToTactic "\n    intro_TAC !a p z, H1;\n    TarskiBetween p z z     [] by fol Bqaa_THM;\n    consider x such that\n    TarskiBetween p x p /\\  TarskiBetween z x a     [xExists] by fol - H1 A7;\n    fol - A6;\n ";
|miz});;

let Baaq_THM = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/TarskiAxiomGeometry_read.ml:132:4:Baaq_THM:0" {miz|!(a:TarskiPlane) (q:TarskiPlane).
    (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
    (a:TarskiPlane)
    (a:TarskiPlane)
    (q:TarskiPlane) [1] by StepToTactic " fol Bqaa_THM Bsymmetry_THM";
|miz});;

let BEquality_THM = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/TarskiAxiomGeometry_read.ml:136:4:BEquality_THM:0" {miz|!(a:TarskiPlane) (b:TarskiPlane) (c:TarskiPlane).
    (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
    (a:TarskiPlane)
    (b:TarskiPlane)
    (c:TarskiPlane) /\
    (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
    (b:TarskiPlane)
    (a:TarskiPlane)
    (c:TarskiPlane)
    ==> (a:TarskiPlane) = (b:TarskiPlane) [1] by StringToTactic "\n    intro_TAC !a b c, H1 H2;\n    consider x such that\n    TarskiBetween b x b /\\  TarskiBetween a x a     [A7implies] by fol H2 H1 A7;\n    fol - A6;\n ";
|miz});;

let B124and234then123_THM = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/TarskiAxiomGeometry_read.ml:147:4:B124and234then123_THM:0" {miz|!(a:TarskiPlane) (b:TarskiPlane) (c:TarskiPlane) (d:TarskiPlane).
    (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
    (a:TarskiPlane)
    (b:TarskiPlane)
    (d:TarskiPlane) /\
    (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
    (b:TarskiPlane)
    (c:TarskiPlane)
    (d:TarskiPlane)
    ==> (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
        (a:TarskiPlane)
        (b:TarskiPlane)
        (c:TarskiPlane) [1] by StringToTactic "\n    intro_TAC !a b c d, H1 H2;\n    consider x such that\n    TarskiBetween b x b /\\  TarskiBetween c x a     [A7implies] by fol H1 H2 A7;\n    fol - A6 Bsymmetry_THM;\n ";
|miz});;

let BTransitivity_THM = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/TarskiAxiomGeometry_read.ml:158:4:BTransitivity_THM:0" {miz|!(a:TarskiPlane) (b:TarskiPlane) (c:TarskiPlane) (d:TarskiPlane).
    ~((b:TarskiPlane) = (c:TarskiPlane)) /\
    (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
    (a:TarskiPlane)
    (b:TarskiPlane)
    (c:TarskiPlane) /\
    (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
    (b:TarskiPlane)
    (c:TarskiPlane)
    (d:TarskiPlane)
    ==> (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
        (a:TarskiPlane)
        (c:TarskiPlane)
        (d:TarskiPlane) [1] by StringToTactic "\n    intro_TAC !a b c d, H1 H2 H3;\n    consider x such that\n    TarskiBetween a c x /\\  c,x TarskiCong c,d     [X1] by fol A4;\n    TarskiBetween x c b     [] by fol H2 Bsymmetry_THM - B124and234then123_THM;\n    x = d     [] by fol - Bsymmetry_THM H1 H3 X1 C1_THM;\n    fol - X1;\n ";
|miz});;

let BTransitivityOrdered_THM = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/TarskiAxiomGeometry_read.ml:172:4:BTransitivityOrdered_THM:0" {miz|!(a:TarskiPlane) (b:TarskiPlane) (c:TarskiPlane) (d:TarskiPlane).
    ~((b:TarskiPlane) = (c:TarskiPlane)) /\
    (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
    (a:TarskiPlane)
    (b:TarskiPlane)
    (c:TarskiPlane) /\
    (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
    (b:TarskiPlane)
    (c:TarskiPlane)
    (d:TarskiPlane)
    ==> (is_ordered:TarskiPlane#TarskiPlane#TarskiPlane#TarskiPlane->bool)
        ((a:TarskiPlane),
         (b:TarskiPlane),
         (c:TarskiPlane),
         (d:TarskiPlane)) [1] by StringToTactic "\n    intro_TAC !a b c d, H1 H2 H3;\n    TarskiBetween a c d     [X1] by fol H1 H2 H3 BTransitivity_THM;\n    TarskiBetween d b a     [] by fol H2 Bsymmetry_THM H1 H3 BTransitivity_THM;\n    fol H2 - Bsymmetry_THM X1 H3 is_ordered_DEF;\n ";
|miz});;

let B124and234Ordered_THM = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/TarskiAxiomGeometry_read.ml:184:4:B124and234Ordered_THM:0" {miz|!(a:TarskiPlane) (b:TarskiPlane) (c:TarskiPlane) (d:TarskiPlane).
    (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
    (a:TarskiPlane)
    (b:TarskiPlane)
    (d:TarskiPlane) /\
    (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
    (b:TarskiPlane)
    (c:TarskiPlane)
    (d:TarskiPlane)
    ==> (is_ordered:TarskiPlane#TarskiPlane#TarskiPlane#TarskiPlane->bool)
        ((a:TarskiPlane),
         (b:TarskiPlane),
         (c:TarskiPlane),
         (d:TarskiPlane)) [1] by StringToTactic "\n    intro_TAC !a b c d, H1 H2;\n    TarskiBetween a b c     [Babc] by fol H1 H2 B124and234then123_THM;\n    assume ~(b = c)     [] by fol - Bqaa_THM H1 H2 is_ordered_DEF;\n    fol Babc - H2 BTransitivityOrdered_THM;\n  ";
|miz});;

let SegmentAddition_THM = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/TarskiAxiomGeometry_read.ml:195:4:SegmentAddition_THM:0" {miz|!(a:TarskiPlane) (b:TarskiPlane) (c:TarskiPlane) (a':TarskiPlane) (b':TarskiPlane) 
    (c':TarskiPlane).
    (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
    (a:TarskiPlane)
    (b:TarskiPlane)
    (c:TarskiPlane) /\
    (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
    (a':TarskiPlane)
    (b':TarskiPlane)
    (c':TarskiPlane) /\
    (a:TarskiPlane),(b:TarskiPlane) TarskiCong
    (a':TarskiPlane),(b':TarskiPlane) /\
    (b:TarskiPlane),(c:TarskiPlane) TarskiCong
    (b':TarskiPlane),(c':TarskiPlane)
    ==> (a:TarskiPlane),(c:TarskiPlane) TarskiCong
        (a':TarskiPlane),(c':TarskiPlane) [1] by StringToTactic "\n    intro_TAC !a b c a' b' c', H1 H2 H3 H4;\n    assume ~(a = b)     [aNOTb] by fol H3 EquivSymmetric A3 H4;\n    a,b,a TarskiTriangleCong a',b',a'     [] by fol Baaa_THM H3 A1 EquivTransitive cong_DEF;\n    fol - aNOTb H1 H2 H4 A5;\n ";
|miz});;

let CongruenceDoubleSymmetry_THM = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/TarskiAxiomGeometry_read.ml:208:4:CongruenceDoubleSymmetry_THM:0" {miz|!(a:TarskiPlane) (b:TarskiPlane) (c:TarskiPlane) (d:TarskiPlane).
    (a:TarskiPlane),(b:TarskiPlane) TarskiCong
    (c:TarskiPlane),(d:TarskiPlane)
    ==> (b:TarskiPlane),(a:TarskiPlane) TarskiCong
        (d:TarskiPlane),(c:TarskiPlane) [1] by StepToTactic " fol A1 EquivTransitive";
|miz});;

let C1prime_THM = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/TarskiAxiomGeometry_read.ml:212:4:C1prime_THM:0" {miz|!(a:TarskiPlane) (b:TarskiPlane) (x:TarskiPlane) (y:TarskiPlane).
    ~((a:TarskiPlane) = (b:TarskiPlane)) /\
    (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
    (a:TarskiPlane)
    (b:TarskiPlane)
    (x:TarskiPlane) /\
    (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
    (a:TarskiPlane)
    (b:TarskiPlane)
    (y:TarskiPlane) /\
    (a:TarskiPlane),(x:TarskiPlane) TarskiCong
    (a:TarskiPlane),(y:TarskiPlane)
    ==> (x:TarskiPlane) = (y:TarskiPlane) [1] by StringToTactic "\n    intro_TAC !a b x y, H1 H2 H3 H4;\n    consider m such that\n    TarskiBetween b a m /\\  a,m TarskiCong a,b     [X1] by fol A4;\n    TarskiBetween m a b     [X2] by fol X1 Bsymmetry_THM;\n    ~(m = a)     [X3] by fol X1 EquivSymmetric A3 H1;\n    is_ordered (m,a,b,x)     [] by fol H1 X2 H2 BTransitivityOrdered_THM;\n    TarskiBetween m a x     [X4] by fol - is_ordered_DEF;\n    is_ordered (m,a,b,y)     [] by fol H1 X2 H3 BTransitivityOrdered_THM;\n    TarskiBetween m a y     [] by fol - is_ordered_DEF;\n    fol - X3 X4 H4 C1_THM;\n   ";
|miz});;

let SegmentSubtraction_THM = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/TarskiAxiomGeometry_read.ml:230:4:SegmentSubtraction_THM:0" {miz|!(a:TarskiPlane) (b:TarskiPlane) (c:TarskiPlane) (a':TarskiPlane) (b':TarskiPlane) 
    (c':TarskiPlane).
    (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
    (a:TarskiPlane)
    (b:TarskiPlane)
    (c:TarskiPlane) /\
    (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
    (a':TarskiPlane)
    (b':TarskiPlane)
    (c':TarskiPlane) /\
    (a:TarskiPlane),(b:TarskiPlane) TarskiCong
    (a':TarskiPlane),(b':TarskiPlane) /\
    (a:TarskiPlane),(c:TarskiPlane) TarskiCong
    (a':TarskiPlane),(c':TarskiPlane)
    ==> (b:TarskiPlane),(c:TarskiPlane) TarskiCong
        (b':TarskiPlane),(c':TarskiPlane) [1] by StringToTactic "\n    intro_TAC !a b c a' b' c', H1 H2 H3 H4;\n    assume ~(a = b)     [Z1] by fol - H3 EquivSymmetric A3 H4;\n    consider x such that\n    TarskiBetween a b x /\\  b,x TarskiCong b',c'     [Z2] by fol A4;\n    a,x TarskiCong a',c'     [] by fol - H2 H3 SegmentAddition_THM;\n    a,x TarskiCong a,c     [] by fol H4 EquivSymmetric - EquivTransitive;\n    x = c     [] by fol - Z1 Z2 H1 C1prime_THM;\n    fol - Z2;\n ";
|miz});;

let EasyAngleTransport_THM = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/TarskiAxiomGeometry_read.ml:246:4:EasyAngleTransport_THM:0" {miz|!(a:TarskiPlane) (O:TarskiPlane) (b:TarskiPlane).
    ~((O:TarskiPlane) = (a:TarskiPlane))
    ==> (?(x:TarskiPlane) (y:TarskiPlane).
             (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
             (b:TarskiPlane)
             (O:TarskiPlane)
             (x:TarskiPlane) /\
             (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
             (a:TarskiPlane)
             (O:TarskiPlane)
             (y:TarskiPlane) /\
             (x:TarskiPlane),(y:TarskiPlane),(O:TarskiPlane) TarskiTriangleCong
             (a:TarskiPlane),(b:TarskiPlane),(O:TarskiPlane)) [1] by StringToTactic "\n    intro_TAC !a O b, H1;\n    consider x y such that\n    TarskiBetween b O x /\\  O,x TarskiCong O,a  /\\ \n    TarskiBetween a O y /\\  O,y TarskiCong O,b     [X2] by fol A4;\n    x,O TarskiCong a,O     [X3] by fol - CongruenceDoubleSymmetry_THM;\n    a,O,x TarskiTriangleCong x,O,a     [X5] by fol - EquivSymmetric A1 X2 cong_DEF;\n    x,y TarskiCong a,b     [] by fol H1 X5 X2 Bsymmetry_THM A5;\n    x,y,O TarskiTriangleCong a,b,O     [] by fol - X3 X2 CongruenceDoubleSymmetry_THM cong_DEF;\n    fol X2 -;\n ";
|miz});;

let B123and134Ordered_THM = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/TarskiAxiomGeometry_read.ml:263:4:B123and134Ordered_THM:0" {miz|!(a:TarskiPlane) (b:TarskiPlane) (c:TarskiPlane) (d:TarskiPlane).
    (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
    (a:TarskiPlane)
    (b:TarskiPlane)
    (c:TarskiPlane) /\
    (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
    (a:TarskiPlane)
    (c:TarskiPlane)
    (d:TarskiPlane)
    ==> (is_ordered:TarskiPlane#TarskiPlane#TarskiPlane#TarskiPlane->bool)
        ((a:TarskiPlane),
         (b:TarskiPlane),
         (c:TarskiPlane),
         (d:TarskiPlane)) [1] by StringToTactic "\n    intro_TAC !a b c d, H1 H2;\n    is_ordered (d,c,b,a)     [] by fol H2 H1 Bsymmetry_THM B124and234Ordered_THM;\n    TarskiBetween d b a /\\  TarskiBetween d c b     [] by fol - is_ordered_DEF;\n    fol - Bsymmetry_THM H1 H2 is_ordered_DEF;\n ";
|miz});;

let BextendToLine_THM = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/TarskiAxiomGeometry_read.ml:277:4:BextendToLine_THM:0" {miz|!(a:TarskiPlane) (b:TarskiPlane) (c:TarskiPlane) (d:TarskiPlane).
    ~((a:TarskiPlane) = (b:TarskiPlane)) /\
    (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
    (a:TarskiPlane)
    (b:TarskiPlane)
    (c:TarskiPlane) /\
    (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
    (a:TarskiPlane)
    (b:TarskiPlane)
    (d:TarskiPlane)
    ==> (?(x:TarskiPlane).
             (is_ordered:TarskiPlane#TarskiPlane#TarskiPlane#TarskiPlane->bool)
             ((a:TarskiPlane),
              (b:TarskiPlane),
              (c:TarskiPlane),
              (x:TarskiPlane)) /\
             (is_ordered:TarskiPlane#TarskiPlane#TarskiPlane#TarskiPlane->bool)
             ((a:TarskiPlane),
              (b:TarskiPlane),
              (d:TarskiPlane),
              (x:TarskiPlane))) [1] by StringToTactic "\n    intro_TAC !a b c d, H1 H2 H3;\n    consider u such that\n    TarskiBetween a c u /\\  c,u TarskiCong b,d     [X1] by fol A4;\n    is_ordered (a,b,c,u)     [X2] by fol H2 X1 B123and134Ordered_THM;\n    TarskiBetween u c b     [X3] by fol X2 is_ordered_DEF Bsymmetry_THM;\n    u,c TarskiCong b,d     [X4] by fol A1 X1 EquivTransitive;\n    TarskiBetween a b u     [X5] by fol X2 is_ordered_DEF;\n    consider x such that\n    TarskiBetween a d x /\\  d,x TarskiCong b,c     [Y1] by fol A4;\n    is_ordered (a,b,d,x)     [Y2] by fol H3 Y1 B123and134Ordered_THM;\n    c,b TarskiCong d,x     [Y5] by fol A1 Y1 EquivSymmetric EquivTransitive;\n    TarskiBetween a b x     [Y6] by fol Y2 is_ordered_DEF;\n    u,b TarskiCong b,x     [] by fol X3 Y2 is_ordered_DEF X4 Y5 SegmentAddition_THM;\n    u = x     [] by fol A1 - EquivTransitive H1 X5 Y6 C1_THM;\n    fol - X2 Y2;\n ";
|miz});;

let GuptaEasy_THM = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/TarskiAxiomGeometry_read.ml:300:4:GuptaEasy_THM:0" {miz|!(a:TarskiPlane) (b:TarskiPlane) (c:TarskiPlane) (d:TarskiPlane).
    ~((a:TarskiPlane) = (b:TarskiPlane)) /\
    (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
    (a:TarskiPlane)
    (b:TarskiPlane)
    (c:TarskiPlane) /\
    (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
    (a:TarskiPlane)
    (b:TarskiPlane)
    (d:TarskiPlane) /\
    ~((b:TarskiPlane) = (c:TarskiPlane)) /\
    ~((b:TarskiPlane) = (d:TarskiPlane))
    ==> ~(TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
         (c:TarskiPlane)
         (b:TarskiPlane)
         (d:TarskiPlane) [1] by StringToTactic "\n    intro_TAC !a b c d, H1 H2 H3 H4 H5;\n    assume TarskiBetween c b d     [H6] by fol;\n    consider x such that\n    is_ordered (a,b,c,x) /\\  is_ordered (a,b,d,x)     [X1] by fol H1 H2 H3 BextendToLine_THM;\n    TarskiBetween b d x     [] by fol X1 is_ordered_DEF;\n    is_ordered (c,b,d,x)     [] by fol - H5 H6 BTransitivityOrdered_THM;\n    TarskiBetween b c x /\\  TarskiBetween c b x     [] by fol - X1 is_ordered_DEF;\n    fol - BEquality_THM H4;\n ";
|miz});;

(* The next result is like SAS: there are 5 pairs of segments 4 equivalent.  *)
(* We apply Inner5Segments to abc-x and a'b'c'-x'.                           *)

let Inner5Segments_THM = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/TarskiAxiomGeometry_read.ml:319:4:Inner5Segments_THM:0" {miz|!(a:TarskiPlane) (b:TarskiPlane) (c:TarskiPlane) (x:TarskiPlane) (a':TarskiPlane) 
    (b':TarskiPlane) (c':TarskiPlane) (x':TarskiPlane).
    (a:TarskiPlane),(b:TarskiPlane),(c:TarskiPlane) TarskiTriangleCong
    (a':TarskiPlane),(b':TarskiPlane),(c':TarskiPlane) /\
    (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
    (a:TarskiPlane)
    (x:TarskiPlane)
    (c:TarskiPlane) /\
    (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
    (a':TarskiPlane)
    (x':TarskiPlane)
    (c':TarskiPlane) /\
    (c:TarskiPlane),(x:TarskiPlane) TarskiCong
    (c':TarskiPlane),(x':TarskiPlane)
    ==> (b:TarskiPlane),(x:TarskiPlane) TarskiCong
        (b':TarskiPlane),(x':TarskiPlane) [1] by StringToTactic "\n    intro_TAC !a b c x a' b' c' x', H1 H2 H3 H4;\n    a,b TarskiCong a',b' /\\  a,c TarskiCong a',c' /\\  b,c TarskiCong b',c'     [X1] by fol H1 cong_DEF;\n    assume ~(x = c)     [Case2] by fol H4 EquivSymmetric - A3 X1;\n    ~(a = c)     [X2] by fol H2 A6 -;\n    consider y such that\n    TarskiBetween a c y /\\  c,y TarskiCong a,c     [X3] by fol A4;\n    consider y' such that\n    TarskiBetween a' c' y' /\\  c',y' TarskiCong a,c     [X4] by fol A4;\n    c,y TarskiCong c',y'     [X5] by fol - X3 EquivSymmetric EquivTransitive;\n    c,b TarskiCong c',b'     [X6] by fol X1 CongruenceDoubleSymmetry_THM;\n    a,c,b TarskiTriangleCong a',c',b'     [] by fol cong_DEF X1 -;\n    b,y TarskiCong b',y'     [X7] by fol - X2 X3 X4 X5 A5;\n    ~(y = c)     [X8] by fol X3 EquivSymmetric A3 X2;\n    TarskiBetween y c x     [X9] by fol X3 H2 Bsymmetry_THM B124and234then123_THM;\n    TarskiBetween y' c' a' /\\  TarskiBetween c' x' a'     [] by fol - X4 H3 Bsymmetry_THM;\n    TarskiBetween y' c' x'     [X10] by fol - B124and234then123_THM;\n    y,c,b TarskiTriangleCong y',c',b'     [] by fol X5 X7 CongruenceDoubleSymmetry_THM cong_DEF X6;\n    fol - X8 X9 X10 H4 A5;\n ";
|miz});;

let RhombusDiagBisect_THM = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/TarskiAxiomGeometry_read.ml:345:4:RhombusDiagBisect_THM:0" {miz|!(b:TarskiPlane) (c:TarskiPlane) (d:TarskiPlane) (c':TarskiPlane) (d':TarskiPlane).
    (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
    (b:TarskiPlane)
    (c:TarskiPlane)
    (d':TarskiPlane) /\
    (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
    (b:TarskiPlane)
    (d:TarskiPlane)
    (c':TarskiPlane) /\
    (c:TarskiPlane),(d':TarskiPlane) TarskiCong
    (c:TarskiPlane),(d:TarskiPlane) /\
    (d:TarskiPlane),(c':TarskiPlane) TarskiCong
    (c:TarskiPlane),(d:TarskiPlane) /\
    (d':TarskiPlane),(c':TarskiPlane) TarskiCong
    (c:TarskiPlane),(d:TarskiPlane)
    ==> (?(e:TarskiPlane).
             (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
             (c:TarskiPlane)
             (e:TarskiPlane)
             (c':TarskiPlane) /\
             (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
             (d:TarskiPlane)
             (e:TarskiPlane)
             (d':TarskiPlane) /\
             (c:TarskiPlane),(e:TarskiPlane) TarskiCong
             (c':TarskiPlane),(e:TarskiPlane) /\
             (d:TarskiPlane),(e:TarskiPlane) TarskiCong
             (d':TarskiPlane),(e:TarskiPlane)) [1] by StringToTactic "\n    intro_TAC !b c d c' d', H1 H2 H3 H4 H5;\n    TarskiBetween d' c b /\\  TarskiBetween c' d b     [X1] by fol H1 H2 Bsymmetry_THM;\n    consider e such that\n    TarskiBetween c e c' /\\  TarskiBetween d e d'     [X2] by fol X1 A7;\n    c,d TarskiCong c,d'     [X3] by fol H3 EquivSymmetric;\n    c,c' TarskiCong c,c'     [X4] by fol EquivReflexive;\n    c,d,c' TarskiTriangleCong c,d',c'     [] by fol H5 EquivSymmetric H4 EquivTransitive X3 X4 cong_DEF;\n    d,e TarskiCong d',e     [X5] by fol - X2 EquivReflexive Inner5Segments_THM;\n    d,c TarskiCong d,c'     [X7] by fol H4 EquivSymmetric A1 EquivTransitive;\n    d,d' TarskiCong d,d'      [X8] by fol EquivReflexive;\n    c,d' TarskiCong c',d'     [] by fol A1 H5 EquivSymmetric  H3 EquivTransitive;\n    d,c,d' TarskiTriangleCong d,c',d'     [] by fol EquivReflexive X7 X8 - cong_DEF;\n    c,e TarskiCong c',e     [] by fol - X2 EquivReflexive Inner5Segments_THM;\n    fol - X2 X5;\n ";
|miz});;

let FlatNormal_THM = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/TarskiAxiomGeometry_read.ml:368:4:FlatNormal_THM:0" {miz|!(a:?145800) (b:?145804) (c:TarskiPlane) (d:TarskiPlane) (d':TarskiPlane) 
    (e:TarskiPlane).
    (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
    (d:TarskiPlane)
    (e:TarskiPlane)
    (d':TarskiPlane) /\
    (c:TarskiPlane),(d':TarskiPlane) TarskiCong
    (c:TarskiPlane),(d:TarskiPlane) /\
    (d:TarskiPlane),(e:TarskiPlane) TarskiCong
    (d':TarskiPlane),(e:TarskiPlane) /\
    ~((c:TarskiPlane) = (d:TarskiPlane)) /\
    ~((e:TarskiPlane) = (d:TarskiPlane))
    ==> (?(p:TarskiPlane) (r:TarskiPlane) (q:TarskiPlane).
             (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
             (p:TarskiPlane)
             (r:TarskiPlane)
             (q:TarskiPlane) /\
             (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
             (r:TarskiPlane)
             (c:TarskiPlane)
             (d':TarskiPlane) /\
             (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
             (e:TarskiPlane)
             (c:TarskiPlane)
             (p:TarskiPlane) /\
             (r:TarskiPlane),(c:TarskiPlane),(p:TarskiPlane) TarskiTriangleCong
             (r:TarskiPlane),(c:TarskiPlane),(q:TarskiPlane) /\
             (r:TarskiPlane),(c:TarskiPlane) TarskiCong
             (e:TarskiPlane),(c:TarskiPlane) /\
             (p:TarskiPlane),(r:TarskiPlane) TarskiCong
             (d:TarskiPlane),(e:TarskiPlane)) [1] by StringToTactic "\n    intro_TAC !a b c d d' e, H1 H2 H3 H4 H5;\n    ~(c = d')     [] by fol H4 H2 EquivSymmetric A3;\n    consider p r such that\n    TarskiBetween e c p /\\  TarskiBetween d' c r /\\  p,r,c TarskiTriangleCong d',e,c     [X1] by fol\n    - EasyAngleTransport_THM;\n    p,r TarskiCong d',e /\\  p,c TarskiCong d',c /\\  r,c TarskiCong e,c     [X2] by fol - X1 cong_DEF;\n    p,r TarskiCong d,e     [X3] by fol H3 EquivSymmetric X2 EquivTransitive;\n    ~(p = r)     [X4] by fol - EquivSymmetric H5 A3;\n    consider q such that\n    TarskiBetween p r q /\\  r,q TarskiCong e,d     [X5] by fol A4;\n    c,p TarskiCong c,d     [X7] by fol - X2 CongruenceDoubleSymmetry_THM H2 EquivTransitive;\n::  Apply SAS to p+crq /\\ d'+ced\n    c,q TarskiCong c,d     [] by fol X4 X1 X5 H1 Bsymmetry_THM A5;\n    r,c,p TarskiTriangleCong r,c,q     [] by fol - EquivSymmetric X7 EquivTransitive X5 X3 CongruenceDoubleSymmetry_THM EquivReflexive cong_DEF;\n    fol X1 Bsymmetry_THM X5 - X2 X1 X3;\n ";
|miz});;

let EqDist2PointsBetween_THM = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/TarskiAxiomGeometry_read.ml:393:4:EqDist2PointsBetween_THM:0" {miz|!(a:TarskiPlane) (b:TarskiPlane) (c:TarskiPlane) (p:TarskiPlane) (q:TarskiPlane).
    ~((a:TarskiPlane) = (b:TarskiPlane)) /\
    (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
    (a:TarskiPlane)
    (b:TarskiPlane)
    (c:TarskiPlane) /\
    (a:TarskiPlane),(p:TarskiPlane) TarskiCong
    (a:TarskiPlane),(q:TarskiPlane) /\
    (b:TarskiPlane),(p:TarskiPlane) TarskiCong
    (b:TarskiPlane),(q:TarskiPlane)
    ==> (c:TarskiPlane),(p:TarskiPlane) TarskiCong
        (c:TarskiPlane),(q:TarskiPlane) [1] by StringToTactic "\n    :: a & b are equidistant from p & q.  Apply SAS to a+pbc /\\ a+qbc.\n    intro_TAC !a b c p q, H1 H2 H3 H4;\n    a,b,p TarskiTriangleCong a,b,q     [] by fol EquivReflexive H3 H4 cong_DEF;\n    p,c TarskiCong q,c     [] by fol H1 - H2 EquivReflexive A5;\n    fol - CongruenceDoubleSymmetry_THM;\n ";
|miz});;

let EqDist2PointsInnerBetween_THM = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/TarskiAxiomGeometry_read.ml:406:4:EqDist2PointsInnerBetween_THM:0" {miz|!(a:TarskiPlane) (x:TarskiPlane) (c:TarskiPlane) (p:TarskiPlane) (q:TarskiPlane).
    (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
    (a:TarskiPlane)
    (x:TarskiPlane)
    (c:TarskiPlane) /\
    (a:TarskiPlane),(p:TarskiPlane) TarskiCong
    (a:TarskiPlane),(q:TarskiPlane) /\
    (c:TarskiPlane),(p:TarskiPlane) TarskiCong
    (c:TarskiPlane),(q:TarskiPlane)
    ==> (x:TarskiPlane),(p:TarskiPlane) TarskiCong
        (x:TarskiPlane),(q:TarskiPlane) [1] by StringToTactic "\n    :: a and c are equidistant from p and q.  Apply Inner5Segments to\n    :: apb-x /\\ aqb-x.\n    intro_TAC !a x c p q, H1 H2 H3;\n    a,p,c TarskiTriangleCong a,q,c     [] by fol H2 H3 CongruenceDoubleSymmetry_THM EquivReflexive cong_DEF;\n    p,x TarskiCong q,x     [] by fol - H1 EquivReflexive Inner5Segments_THM;\n    fol - CongruenceDoubleSymmetry_THM;\n ";
|miz});;

let Gupta_THM = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/TarskiAxiomGeometry_read.ml:420:4:Gupta_THM:0" {miz|!(a:TarskiPlane) (b:TarskiPlane) (c:TarskiPlane) (d:TarskiPlane).
    ~((a:TarskiPlane) = (b:TarskiPlane)) /\
    (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
    (a:TarskiPlane)
    (b:TarskiPlane)
    (c:TarskiPlane) /\
    (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
    (a:TarskiPlane)
    (b:TarskiPlane)
    (d:TarskiPlane)
    ==> (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
        (b:TarskiPlane)
        (d:TarskiPlane)
        (c:TarskiPlane) \/
        (TarskiBetween:TarskiPlane->TarskiPlane->TarskiPlane->bool)
        (b:TarskiPlane)
        (c:TarskiPlane)
        (d:TarskiPlane) [1] by StringToTactic "\n    intro_TAC !a b c d, H1 H2 H3;\n    assume ~(b = c) /\\  ~(b = d) /\\  ~(c = d)     [H4] by fol - Baaq_THM Bqaa_THM;\n    assume ~TarskiBetween b d c     [H5] by fol;\n    consider d' such that\n    TarskiBetween a c d' /\\  c,d' TarskiCong c,d     [X1] by fol A4;\n    consider c' such that\n    TarskiBetween a d c' /\\  d,c' TarskiCong c,d     [X2] by fol A4;\n    is_ordered (a,b,c,d')     [] by fol H2 X1 B123and134Ordered_THM;\n    TarskiBetween a b d' /\\  TarskiBetween b c d'     [X3] by fol - is_ordered_DEF;\n    is_ordered (a,b,d,c')     [] by fol H3 X2 B123and134Ordered_THM;\n    TarskiBetween a b c' /\\  TarskiBetween b d c'     [X4] by fol - is_ordered_DEF;\n    ~(c = d')     [X5] by fol X1 H4 A3 EquivSymmetric;\n    ~(d = c')     [X6] by fol X2 H4 A3 EquivSymmetric;\n    ~(b = d')     [X7] by fol X3 H4 A6;\n    ~(b = c')     [X8] by fol X4 H4 A6;\n\n::  In the proof below, we prove a stronger result than\n::  BextendToLine_THM with much the same proof.  We find u /\\  b'\n::  with essentially a,b,c,d',u and a b,d,c',b' ordered 5-tuples\n::  with d'u TarskiCong db /\\  cb' TarskiCong bc.\n    consider u such that\n    TarskiBetween c d' u /\\  d',u TarskiCong b,d     [Y1] by fol A4;\n    is_ordered (b,c,d',u)     [] by fol X5 X3 Y1 BTransitivityOrdered_THM;\n    TarskiBetween b c u /\\   TarskiBetween b d' u     [Y2] by fol - is_ordered_DEF;\n    consider b' such that\n    TarskiBetween d c' b' /\\  c',b' TarskiCong b,c     [Y3] by fol A4;\n    is_ordered (b,d,c',b')     [] by fol X6 X4 Y3 BTransitivityOrdered_THM;\n    TarskiBetween b d b' /\\  TarskiBetween b c' b'     [Y4] by fol - is_ordered_DEF;\n    c,d' TarskiCong c',d     [Y7] by fol X2 EquivSymmetric X1 A1 EquivTransitive;\n    c,u TarskiCong c',b     [Y8] by fol Y1 A1 EquivTransitive X4 Bsymmetry_THM Y7 SegmentAddition_THM;\n    b,c TarskiCong b',c'     [Y10] by fol Y3 EquivSymmetric A1 EquivTransitive;\n    b,u TarskiCong b,b'     [Y11] by fol Y4 Bsymmetry_THM Y2 Y10 Y8 SegmentAddition_THM A1 EquivTransitive;\n    is_ordered (a,b,d',u)     [Y12] by fol X7 X3 Y2 BTransitivityOrdered_THM;\n    is_ordered (a,b,c',b')     [] by fol X8 X4 Y4 BTransitivityOrdered_THM;\n    TarskiBetween a b u /\\  TarskiBetween a b b'     [] by fol - Y12 is_ordered_DEF;\n    u = b'     [Y13] by fol - H1 Y11 C1_THM;\n::  Show c'd' TarskiCong cd by applying SAS to b+c'cd /\\  b'+cc'd.\n    b,c,c' TarskiTriangleCong b',c',c     [Z2] by fol A1 Y10 Y13 Y8 EquivSymmetric CongruenceDoubleSymmetry_THM cong_DEF;\n    d',c' TarskiCong c,d     [] by fol Y3 Bsymmetry_THM H4 Z2 X3 Y7 A5 A1 EquivTransitive;\n::  c,d',c',d is a \"flat\" rhombus.  The diagonals bisect each other.\n    consider e such that\n    TarskiBetween c e c' /\\  TarskiBetween d e d' /\\  c,e TarskiCong c',e /\\  d,e TarskiCong d',e     [Z4] by fol - X3 X4 X1 X2 RhombusDiagBisect_THM;\n    ~(e = c)     [U1]\n    proof\n      assume e = c     [U2] by fol;\n      c' = c     [] by fol U2 Z4 EquivSymmetric A3;\n      TarskiBetween b d c     [U3] by fol - X4;\n      fol - U3 H5;\n    qed;\n    e = d     [V1]\n    proof\n      assume ~(e = d)     [V2] by fol;\n      consider p r q such that\n      TarskiBetween p r q /\\  TarskiBetween r c d' /\\  TarskiBetween e c p /\\ \n      r,c,p TarskiTriangleCong r,c,q /\\  r,c TarskiCong e,c /\\  p,r TarskiCong d,e     [W1]\n        proof\n          MP_TAC ISPECL [a; b; c; d; d'; e] FlatNormal_THM;\n          fol Z4 X1 H4 V2;\n        qed;\n      r,p TarskiCong r,q /\\  c,p TarskiCong c,q     [W2] by fol W1 cong_DEF;\n::    r and c are equidistant from p and q, r <> c, TarskiBetween r,c,d', thus also d'\n      ~(c = r)     [] by fol W1 U1 EquivSymmetric A3;\n      d',p TarskiCong d',q     [W3] by fol - W1 W2 EqDist2PointsBetween_THM;\n::    c and d' are equidistant from p and q, c <> d',\n::    TarskiBetween c,d',b', thus also b'.\n      b',p TarskiCong b',q     [W4] by fol Y1 Y13 X5 W2 W3 EqDist2PointsBetween_THM;\n::    d' and c are equidistant from p and q, d' <> c, TarskiBetween d',c,b, thus also b.\n      b,p TarskiCong b,q     [] by fol X3 Bsymmetry_THM X5 W3 W2 EqDist2PointsBetween_THM;\n::    b and b' are equidistant from p and q, TarskiBetween b,c',b, thus also c'.\n      c',p TarskiCong c',q     [W7] by fol Y4 W4 - EqDist2PointsInnerBetween_THM;\n::    c' and c are equidistant from p and q, c' <> c, TarskiBetween c',c,p, thus also p.\n      is_ordered (c',e,c,p)     [] by fol Z4 Bsymmetry_THM U1 W1 BTransitivityOrdered_THM;\n      TarskiBetween c' c p     [W8] by fol - is_ordered_DEF;\n      ~(c' = c)     [] by fol Z4 U1 A6;\n      p,p TarskiCong p,q     [] by fol - W8 W7 W2 EqDist2PointsBetween_THM;\n::    Now we deduce a contradiction from p = q.\n      fol - W1 A6 EquivSymmetric A3 V2;\n    qed;\n    fol V1 Z4 EquivSymmetric A3 X3;\n ";
|miz});;

(* Using Gupta's theorem, we prove Hilbert's axiom I3; a line is determined  *)
(* by fol two points.                                                        *)

let I1part1_THM = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/TarskiAxiomGeometry_read.ml:510:4:I1part1_THM:0" {miz|!(a:TarskiPlane) (b:TarskiPlane) (x:TarskiPlane).
    ~((a:TarskiPlane) = (b:TarskiPlane)) /\
    ~((a:TarskiPlane) = (x:TarskiPlane)) /\
    (x:TarskiPlane) on_line (a:TarskiPlane),(b:TarskiPlane)
    ==> (!(c:TarskiPlane).
             (c:TarskiPlane) on_line (a:TarskiPlane),(b:TarskiPlane)
             ==> (c:TarskiPlane) on_line
                 (a:TarskiPlane),(x:TarskiPlane)) [1] by StringToTactic "\n    intro_TAC !a b x, H1 H2 H3, !c, H4;\n    TarskiBetween a b x \\/ TarskiBetween a x b \\/ TarskiBetween x a b     [X1] by fol H3 Line_DEF;\n    TarskiBetween a b c \\/ TarskiBetween a c b \\/ TarskiBetween c a b     [X2] by fol H4 Line_DEF;\n    assume ~(x = b) /\\  ~(b = c)     [Case2] by fol - H4 X1 Bsymmetry_THM H2 Line_DEF;\n    TarskiBetween a x c \\/ TarskiBetween a c x \\/ TarskiBetween x a c     []\n    proof\n      case_split Y1 | Y2 | Y3     by fol X1;\n      suppose TarskiBetween a b x;\n        case_split Y11 | Bacb | Bcab     by fol X2;\n        suppose TarskiBetween a b c;\n          TarskiBetween b x c \\/ TarskiBetween b c x     [] by fol - Y1 H1 Gupta_THM;\n          is_ordered (a,b,x,c) \\/ is_ordered (a,b,c,x)     [] by fol Case2 Y1 Y11 - BTransitivityOrdered_THM;\n          fol - is_ordered_DEF;\n        end;\n        suppose TarskiBetween a c b;\n          is_ordered (a,c,b,x)     [] by fol - Y1 B123and134Ordered_THM;\n            fol - is_ordered_DEF;\n        end;\n        suppose TarskiBetween c a b;\n          is_ordered (c,a,b,x)     [] by fol H1 - Y1 BTransitivityOrdered_THM;\n            fol - is_ordered_DEF Bsymmetry_THM;\n          end;\n      end;\n      suppose TarskiBetween a x b;\n        case_split Babc | Y22 | Bcab     by fol X2;\n        suppose TarskiBetween a b c;\n          is_ordered (a,x,b,c)     [] by fol - Y2 B123and134Ordered_THM;\n            fol - is_ordered_DEF;\n        end;\n        suppose TarskiBetween a c b;\n          consider m such that\n          TarskiBetween b a m /\\  a,m TarskiCong a,b     [X5] by fol - A4;\n          ~(a = m)     [X6] by fol H1 X5 EquivSymmetric A3;\n          TarskiBetween m a b     [] by fol X5 Bsymmetry_THM;   :: m,a,c,b  & m,a,x,b\n          TarskiBetween m a c /\\  TarskiBetween m a x     [] by fol - Y22 Y2 B124and234then123_THM;\n          fol - X6 Gupta_THM;\n        end;\n        suppose TarskiBetween c a b;\n          TarskiBetween c a x     [] by fol - Y2 B124and234then123_THM;   :: c,a,x,b\n            fol - Bsymmetry_THM;\n        end;\n      end;\n      suppose TarskiBetween x a b;\n        case_split Babc | Bacb | Bcab     by fol X2;\n        suppose TarskiBetween a b c;\n          is_ordered (x,a,b,c)     [] by fol H1 - Y3 BTransitivityOrdered_THM;\n            fol - is_ordered_DEF;\n          end;\n        suppose TarskiBetween a c b;\n            fol Y3 - B124and234then123_THM;\n        end;  :: x,a,c,b\n        suppose TarskiBetween c a b;\n          TarskiBetween b a x /\\  TarskiBetween b a c     [] by fol Y3 - Bsymmetry_THM;\n          fol - H1 Gupta_THM;\n        end;\n      end;\n    qed;\n    fol - Bsymmetry_THM H2 Line_DEF;\n ";
|miz});;

let I1part2_THM = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/TarskiAxiomGeometry_read.ml:576:4:I1part2_THM:0" {miz|!(a:TarskiPlane) (b:TarskiPlane) (x:TarskiPlane).
    ~((a:TarskiPlane) = (b:TarskiPlane)) /\
    ~((a:TarskiPlane) = (x:TarskiPlane)) /\
    (x:TarskiPlane) on_line (a:TarskiPlane),(b:TarskiPlane)
    ==> (a:TarskiPlane),(b:TarskiPlane) equal_line
        (a:TarskiPlane),(x:TarskiPlane) [1] by StringToTactic "\n    intro_TAC !a b x, H1 H2 H3;\n    !c. c on_line a,b <=> c on_line a,x      []\n    proof\n      intro_TAC !c;\n      eq_tac     [Left] by fol H1 H2 H3 I1part1_THM;\n      b on_line a,x     [] by fol H3 Line_DEF Bsymmetry_THM H2 Line_DEF;\n      fol - H1 H2 I1part1_THM;\n    qed;\n    fol H1 H2 - LineEq_DEF;\n ";
|miz});;

let LineEqRefl_THM = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/TarskiAxiomGeometry_read.ml:592:4:LineEqRefl_THM:0" {miz|!(a:TarskiPlane) (b:TarskiPlane).
    ~((a:TarskiPlane) = (b:TarskiPlane))
    ==> (a:TarskiPlane),(b:TarskiPlane) equal_line
        (a:TarskiPlane),(b:TarskiPlane) [1] by StepToTactic " fol LineEq_DEF";
|miz});;

let LineEqA1_THM = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/TarskiAxiomGeometry_read.ml:596:4:LineEqA1_THM:0" {miz|!(a:TarskiPlane) (b:TarskiPlane).
    ~((a:TarskiPlane) = (b:TarskiPlane))
    ==> (a:TarskiPlane),(b:TarskiPlane) equal_line
        (b:TarskiPlane),(a:TarskiPlane) [1] by StringToTactic "\n    intro_TAC !a b, H1;\n    !c. c on_line a,b  <=>  c on_line b,a     [] by fol Line_DEF Bsymmetry_THM H1;\n    fol H1 - LineEq_DEF;\n ";
|miz});;

let LineEqSymmetric_THM = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/TarskiAxiomGeometry_read.ml:606:4:LineEqSymmetric_THM:0" {miz|!(a:TarskiPlane) (b:TarskiPlane) (c:TarskiPlane) (d:TarskiPlane).
    ~((a:TarskiPlane) = (b:TarskiPlane)) /\
    ~((c:TarskiPlane) = (d:TarskiPlane))
    ==> (a:TarskiPlane),(b:TarskiPlane) equal_line
        (c:TarskiPlane),(d:TarskiPlane)
    ==> (c:TarskiPlane),(d:TarskiPlane) equal_line
        (a:TarskiPlane),(b:TarskiPlane) [1] by StepToTactic " fol LineEq_DEF";
|miz});;

let LineEqTrans_THM = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/TarskiAxiomGeometry_read.ml:611:4:LineEqTrans_THM:0" {miz|!(a:TarskiPlane) (b:TarskiPlane) (c:TarskiPlane) (d:TarskiPlane) (e:TarskiPlane) 
    (f:TarskiPlane).
    ~((a:TarskiPlane) = (b:TarskiPlane)) /\
    ~((c:TarskiPlane) = (d:TarskiPlane)) /\
    ~((e:TarskiPlane) = (f:TarskiPlane))
    ==> (a:TarskiPlane),(b:TarskiPlane) equal_line
        (c:TarskiPlane),(d:TarskiPlane)
    ==> (c:TarskiPlane),(d:TarskiPlane) equal_line
        (e:TarskiPlane),(f:TarskiPlane)
    ==> (a:TarskiPlane),(b:TarskiPlane) equal_line
        (e:TarskiPlane),(f:TarskiPlane) [1] by StringToTactic "\n    intro_TAC !a b c d e f, H1, H2, H3;\n    !y. y on_line a,b  <=>  y on_line e,f     [] by fol H2 H3 LineEq_DEF;\n    fol - H1 LineEq_DEF;\n ";
|miz});;

let onlineEq_THM = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/TarskiAxiomGeometry_read.ml:622:4:onlineEq_THM:0" {miz|!(a:TarskiPlane) (b:TarskiPlane) (c:TarskiPlane) (d:TarskiPlane) (x:TarskiPlane).
    (x:TarskiPlane) on_line (a:TarskiPlane),(b:TarskiPlane)
    ==> (a:TarskiPlane),(b:TarskiPlane) equal_line
        (c:TarskiPlane),(d:TarskiPlane)
    ==> (x:TarskiPlane) on_line (c:TarskiPlane),(d:TarskiPlane) [1] by StepToTactic " fol LineEq_DEF";
|miz});;

let I1part2Reverse_THM = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/TarskiAxiomGeometry_read.ml:627:4:I1part2Reverse_THM:0" {miz|!(a:TarskiPlane) (b:TarskiPlane) (y:TarskiPlane).
    ~((a:TarskiPlane) = (b:TarskiPlane)) /\
    ~((b:TarskiPlane) = (y:TarskiPlane))
    ==> (y:TarskiPlane) on_line (a:TarskiPlane),(b:TarskiPlane)
    ==> (a:TarskiPlane),(b:TarskiPlane) equal_line
        (y:TarskiPlane),(b:TarskiPlane) [1] by StringToTactic "\n    intro_TAC !a b y, H1, H3;\n    a,b equal_line b,a /\\  b,y equal_line y,b     [Y1] by fol H1 LineEqA1_THM;\n    y on_line b,a     [] by fol H3 Y1 onlineEq_THM;\n    a,b equal_line b,y     [] by fol - H1 Y1 I1part2_THM LineEqTrans_THM;\n    fol - H1 Y1 LineEqTrans_THM;\n ";
|miz});;

let I1_THM = (Miz3_inline.theorem "@binding:RichterHilbertAxiomGeometry/TarskiAxiomGeometry_read.ml:640:4:I1_THM:0" {miz|!(a:TarskiPlane) (b:TarskiPlane) (x:TarskiPlane) (y:TarskiPlane).
    ~((a:TarskiPlane) = (b:TarskiPlane)) /\
    ~((x:TarskiPlane) = (y:TarskiPlane)) /\
    (a:TarskiPlane) on_line (x:TarskiPlane),(y:TarskiPlane) /\
    (b:TarskiPlane) on_line (x:TarskiPlane),(y:TarskiPlane)
    ==> (x:TarskiPlane),(y:TarskiPlane) equal_line
        (a:TarskiPlane),(b:TarskiPlane) [1] by StringToTactic "\n    intro_TAC !a b x y, H1 H2 H3 H4;\n    case_split H5 | H6     by fol;\n    suppose (x = b);\n      b,a equal_line a,b  /\\   x,y equal_line b,y     [] by fol H1 LineEqA1_THM H2 H5 LineEqRefl_THM;\n      fol H3 H5 H2 I1part2_THM H1 H2 - LineEqTrans_THM;\n    end;\n    suppose\n      ~(x = b);\n      x,y equal_line x,b     [P4] by fol - H2 H6 H4 I1part2_THM;\n      a on_line x,b     [] by fol - H2 H6 H3 onlineEq_THM;\n      x,b equal_line a,b     [] by fol - H6 H1 I1part2Reverse_THM;\n      fol H1 H2 H6 P4 - LineEqTrans_THM;\n    end;\n ";
|miz});;
